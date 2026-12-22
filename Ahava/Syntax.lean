import Lean
import Ahava.Claim
import Ahava.Source.Basic
/-
  תחביר לכתיבת הלכות.

      halacha ks 1 9
        /-- מצותה משעת יציאת הכוכבים עד חצי הלילה -/
        | [2] must «קריאת שמע של ערבית» if «מצאת הכוכבים עד חצות»

  הפקודה `halacha` משווה את הציטוטים, אות באות, למקור שבתיקייה `Ahava/Source`.
  אם חסרה מילה אחת, או נוספה אחת, הקובץ לא יתקמפל.
-/
open Lean Elab Command Term Meta

namespace Ahava

/-! ## אוצר המילים -/

/-- מונה את השמות שהוגדרו עד כה, כדי לתת לכל אחד מספר משלו. -/
initialize atomExt : SimplePersistentEnvExtension Name Nat ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun n _ => n + 1
    addImportedFn := fun ess => ess.foldl (fun n es => n + es.size) 0
  }

/-- כל ההלכות שנרשמו, לפי הסדר. -/
initialize halachaExt : SimplePersistentEnvExtension (Nat × Name) (Array (Nat × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

def nameStr (id : Ident) : String := id.getId.toString (escape := false)

private def freshVar (n : Name) : CommandElabM Nat := do
  let k := atomExt.getState (← getEnv) + 1
  modifyEnv (atomExt.addEntry · n)
  return k

/-- `vocab «א», «ב»` מגדיר שמות חדשים. שימוש בשם שלא הוגדר הוא שגיאת קומפילציה. -/
elab "vocab " ids:ident,+ : command => do
  for id in ids.getElems do
    let k ← freshVar id.getId
    elabCommand (← `(def $id : Atom := ⟨$(quote k), [1], $(quote (nameStr id))⟩))

/-- `enum «זמן» := «א» ∨ «ב»`: ערכים שמוציאים זה את זה. -/
elab "enum " nm:ident " := " ids:sepBy1(ident, " ∨ ") : command => do
  let k ← freshVar nm.getId
  let mut i := 1
  for id in ids.getElems do
    elabCommand (← `(def $id : Atom := ⟨$(quote k), [$(quote i)], $(quote (nameStr id))⟩))
    i := i + 1

/-- `union «לילה» := «א» ∨ «ב»`: שם אחד לכמה ערכים. -/
elab "union " nm:ident " := " ids:sepBy1(ident, " ∨ ") : command => do
  let ts : Array (TSyntax `term) := ids.getElems.map fun i => ⟨i.raw⟩
  let t0 := ts[0]!
  elabCommand (← `(def $nm : Atom :=
    ⟨($t0 : Atom).var, List.flatMap Atom.vals [$ts,*], $(quote (nameStr nm))⟩))

/-! ## הלכות -/

declare_syntax_cat ahAtom
syntax ident : ahAtom
syntax ident " @ " ident : ahAtom

declare_syntax_cat ahCond
syntax ahAtom : ahCond
syntax "¬" ahAtom : ahCond
syntax "(" ahAtom (" ∨ " ahAtom)+ ")" : ahCond
syntax ahAtom " = " num : ahCond
syntax ahAtom " ≥ " num : ahCond
syntax ahAtom " ≤ " num : ahCond

declare_syntax_cat ahRel
syntax " = " num : ahRel
syntax " = " num " .. " num : ahRel
syntax " ≥ " num : ahRel
syntax " ≤ " num : ahRel
syntax " := " ahAtom,+ : ahRel

declare_syntax_cat ahRef
syntax "#" noWs num : ahRef
syntax ident ppSpace num ppSpace num ppSpace num : ahRef

syntax ahIf := " if " sepBy1(ahCond, " ∧ ")
syntax ahSince := &" since " ahAtom,+
syntax ahExcept := &" except " ahRef,+
syntax ahDespite := ppLine &" despite " ahRef ppSpace str
syntax ahClaim := ppLine "| " ("[" num "] ")? ident ppSpace ahAtom (ahRel)? (ahIf)? (ahSince)? (ahExcept)? (ahDespite)*
syntax ahPassage := ppLine atomic(docComment lookahead("| ")) (ahClaim)+

syntax (name := halachaCmd) "halacha " ident ppSpace num ppSpace num (ahPassage)+ : command

private def atomTerm (s : TSyntax `ahAtom) : CommandElabM (TSyntax `term) := do
  match s with
  | `(ahAtom| $a:ident) => `(($a : Atom))
  | `(ahAtom| $a:ident @ $b:ident) => `(Atom.app $a $b)
  | _ => throwUnsupportedSyntax

private def condTerm (s : TSyntax `ahCond) : CommandElabM (TSyntax `term) := do
  match s with
  | `(ahCond| $a:ahAtom) => `(Cond.is $(← atomTerm a))
  | `(ahCond| ¬$a:ahAtom) => `(Cond.no $(← atomTerm a))
  | `(ahCond| ($a:ahAtom $[∨ $bs:ahAtom]*)) => do
    let ts ← (#[a] ++ bs).mapM atomTerm
    `(Cond.among [$ts,*])
  | `(ahCond| $a:ahAtom = $n:num) => `(Cond.eq $(← atomTerm a) $n)
  | `(ahCond| $a:ahAtom ≥ $n:num) => `(Cond.ge $(← atomTerm a) $n)
  | `(ahCond| $a:ahAtom ≤ $n:num) => `(Cond.le $(← atomTerm a) $n)
  | _ => throwUnsupportedSyntax

def partOfName : Name → Option Part
  | `ks => some .ks | `tefila => some .tefila | `tefillin => some .tefillin
  | `tzitzit => some .tzitzit | `brachot => some .brachot | `mila => some .mila
  | `seder => some .seder | _ => none

private def refTerm (here : Nat) (s : TSyntax `ahRef) : CommandElabM (TSyntax `term) := do
  match s with
  | `(ahRef| #$n:num) => return quote (here + n.getNat)
  | `(ahRef| $p:ident $c:num $h:num $i:num) =>
    let some p' := partOfName p.getId | throwErrorAt p "אין חלק כזה בספר אהבה"
    return quote (refBase p'.idx c.getNat h.getNat + i.getNat)
  | _ => throwUnsupportedSyntax

private def statusOf : Name → Option Name
  | `must => some ``Status.must | `should => some ``Status.should | `may => some ``Status.may
  | `optional => some ``Status.optional | `exempt => some ``Status.exempt
  | `avoid => some ``Status.avoid | `forbid => some ``Status.forbid
  | `valid => some ``Status.valid | `invalid => some ``Status.invalid
  | `fact => some ``Status.fact | `nofact => some ``Status.nofact
  | _ => none

private def conclTerm (kind : Ident) (a : TSyntax `ahAtom) (rel : Option (TSyntax `ahRel)) :
    CommandElabM (TSyntax `term) := do
  let at' ← atomTerm a
  match kind.getId, rel with
  | `num, some r =>
    match r with
    | `(ahRel| = $n:num) => `(Concl.num $at' $n (some $n))
    | `(ahRel| = $n:num .. $m:num) => `(Concl.num $at' $n (some $m))
    | `(ahRel| ≥ $n:num) => `(Concl.num $at' $n none)
    | `(ahRel| ≤ $n:num) => `(Concl.num $at' 0 (some $n))
    | _ => throwErrorAt r "אחרי num צריך לבוא מספר"
  | `define, some r =>
    match r with
    | `(ahRel| := $b:ahAtom) => `(Concl.defn $at' $(← atomTerm b))
    | _ => throwErrorAt r "אחרי define צריך לבוא := ושם"
  | `items, some r =>
    match r with
    | `(ahRel| := $bs:ahAtom,*) => do
      let ts ← bs.getElems.mapM atomTerm
      `(Concl.items $at' [$ts,*])
    | _ => throwErrorAt r "אחרי items צריכה לבוא := ורשימה"
  | k, none =>
    let some st := statusOf k | throwErrorAt kind "מעמד לא מוכר: {k}"
    `(Concl.st $(mkIdent st) $at')
  | _, _ => throwErrorAt kind "צירוף לא חוקי"

unsafe def evalSourceUnsafe (n : Name) : CommandElabM SourceText :=
  liftTermElabM <| evalConstCheck SourceText ``SourceText n

@[implemented_by evalSourceUnsafe]
opaque evalSource (n : Name) : CommandElabM SourceText

/-- בודק שהקבוע הוא משפט מוכח, בלי `sorry` ובלי אקסיומות זרות. -/
def checkTheorem (id : Ident) : CommandElabM Unit := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some (.thmInfo _) := (← getEnv).find? n | throwErrorAt id "{n} אינו משפט"
  let axs ← collectAxioms n
  for a in axs do
    unless a ∈ [``propext, ``Quot.sound, ``Classical.choice] do
      throwErrorAt id "המשפט {n} נשען על {a}"

@[command_elab halachaCmd]
def elabHalacha : CommandElab := fun stx => do
  let `(halacha $p:ident $c:num $h:num $ps:ahPassage*) := stx | throwUnsupportedSyntax
  let some part := partOfName p.getId | throwErrorAt p "אין חלק כזה בספר אהבה"
  let base := refBase part.idx c.getNat h.getNat
  -- כיסוי: הציטוטים ברצף הם בדיוק לשון ההלכה במקור
  let src ← evalSource (`Ahava.Source ++ p.getId)
  let some chap := src[c.getNat - 1]? | throwErrorAt c "אין פרק כזה במקור"
  let some want := chap[h.getNat - 1]? | throwErrorAt h "אין הלכה כזאת במקור"
  let mut quotes : Array String := #[]
  let mut passages : Array (TSyntax `term) := #[]
  let mut idx := 0
  for pg in ps do
    let d : TSyntax ``Lean.Parser.Command.docComment := ⟨pg.raw[0]⟩
    let cs : Array (TSyntax ``ahClaim) := pg.raw[1].getArgs.map (⟨·⟩)
    let q := (← getDocStringText d).trimAscii.toString
    quotes := quotes.push q
    let mut claims : Array (TSyntax `term) := #[]
    let mut texts : Array (TSyntax `term) := #[]
    let mut thms : Array (TSyntax `term) := #[]
    for cl in cs do
      let `(ahClaim| | $[[$lab:num]]? $kind:ident $a:ahAtom $[$rel:ahRel]? $[$cond:ahIf]? $[$since:ahSince]? $[$exc:ahExcept]? $[$desp:ahDespite]*) := cl
        | throwUnsupportedSyntax
      match kind.getId with
      | `text => texts := texts.push (← atomTerm a)
      | `thm =>
        let `(ahAtom| $t:ident) := a | throwErrorAt a "כאן צריך לבוא שם של משפט"
        checkTheorem t
        thms := thms.push (quote (t.getId.toString (escape := false)))
      | _ =>
        idx := idx + 1
        match lab with
        | some l => unless l.getNat == idx do throwErrorAt l "מספר הטענה צריך להיות {idx}"
        | none => throwErrorAt kind "חסר מספר טענה"
        let conds ← match cond with
          | some s => match s with
            | `(ahIf| if $xs:ahCond ∧*) => xs.getElems.mapM condTerm
            | _ => throwUnsupportedSyntax
          | none => pure #[]
        let sinces ← match since with
          | some s => match s with
            | `(ahSince| since $xs:ahAtom,*) => xs.getElems.mapM atomTerm
            | _ => throwUnsupportedSyntax
          | none => pure #[]
        let excs ← match exc with
          | some s => match s with
            | `(ahExcept| except $xs:ahRef,*) => xs.getElems.mapM (refTerm base)
            | _ => throwUnsupportedSyntax
          | none => pure #[]
        let desps ← desp.mapM fun s => match s with
            | `(ahDespite| despite $r:ahRef $why:str) => do `(($(← refTerm base r), $why))
            | _ => throwUnsupportedSyntax
        let i : TSyntax `term := quote idx
        let k ← conclTerm kind a rel
        claims := claims.push (←
          `(Claim.mk $i $k [$conds,*] [$sinces,*] [$excs,*] [$desps,*]))
    let qt : TSyntax `term := quote q
    passages := passages.push (← `(Passage.mk $qt [$claims,*] [$texts,*] [$thms,*]))
  let got := " ".intercalate quotes.toList
  unless got == want do
    throwErrorAt p "הציטוטים אינם זהים למקור.\nכאן:   {got}\nבמקור: {want}"
  let nm := mkIdentFrom p (Name.mkSimple s!"{p.getId}_{c.getNat}_{h.getNat}")
  let pt := mkIdent (`Ahava.Part ++ p.getId)
  elabCommand (← `(def $nm : Halacha := Halacha.mk $pt $c $h [$passages,*]))
  let full := (← getCurrNamespace) ++ nm.getId
  modifyEnv (halachaExt.addEntry · (base, full))

/-- כל ההלכות שקומפלו עד כה, לפי סדר הספר. -/
elab "book%" : term => do
  let hs := (halachaExt.getState (← getEnv)).qsort fun a b => a.1 < b.1
  let ts : Array (TSyntax `term) := hs.map fun (_, n) => mkCIdent n
  elabTerm (← `(([$ts,*] : List Halacha))) none

end Ahava
