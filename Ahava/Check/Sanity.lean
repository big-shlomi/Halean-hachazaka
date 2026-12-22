import Ahava.Check.Clashes
import Std.Data.HashMap
/-
  בדיקות שלמות: שכל ההלכות נמצאות, שאין שני שמות שונים שקיבלו אותו מספר, ושאין טענה "מתה", כלומר טענה שהחריגים
  בלעו אותה לגמרי ולכן אינה אומרת דבר.
-/
namespace Ahava
open Lean Elab Command Meta

/-! ## כל ההלכות נמצאות -/

/-- מראי המקום של כל ההלכות שבקובצי המקור: חלק, פרק, הלכה. -/
def sourceIndex : List (Nat × Nat × Nat) :=
  let part (p : Nat) (t : SourceText) : List (Nat × Nat × Nat) :=
    (t.toList.zipIdx 1).flatMap fun (ch, c) => (List.range ch.size).map fun h => (p, c, h + 1)
  part 1 Source.ks ++ part 2 Source.tefila ++ part 3 Source.tefillin ++ part 4 Source.tzitzit ++
    part 5 Source.brachot ++ part 6 Source.mila ++ part 7 Source.seder

/-- **אף הלכה לא נשמטה**: ההלכות שבספר הפורמלי הן בדיוק ההלכות שבמקור, לפי הסדר.
(שהציטוטים שבכל הלכה מכסים את כל לשונה, אות באות, בודקת הפקודה `halacha` עצמה.) -/
theorem all_halachot_present :
    book.map (fun h => (h.part.idx, h.ch, h.hal)) = sourceIndex ∧ book.length = 765 := by
  constructor <;> decide +kernel

/-! ## שמות -/

private unsafe def evalAtomUnsafe (n : Name) : MetaM Atom := evalConst Atom n

@[implemented_by evalAtomUnsafe] private opaque evalAtom (n : Name) : MetaM Atom

private def atomNames (env : Environment) : List Name :=
  env.constants.fold (init := []) fun acc n c =>
    if (`Ahava).isPrefixOf n && c.type == mkConst ``Atom && !n.isInternal && c matches .defnInfo _ then n :: acc else acc

/-! ## אין טענות מתות -/

abbrev Cands := List (Nat × List Nat)

/-- הערכים שיש טעם לנסות למשתנה. למשתנה של `enum` אלו הערכים שהוגדרו בו, למשתנה של כן ולא 0 ו־1,
ולמשתנה מספרי הגבולות שמוזכרים בכללים ושכניהם. -/
def candidates (enums : Std.HashMap Nat Nat) (k : Nat) (ds : List Dom) : List Nat :=
  if k % 8 == 3 then
    let nums := ds.flatMap fun
      | .iv a b => [a, b]
      | .ge a => [a]
      | .oneOf l | .noneOf l => l
    (nums ++ nums.map (· + 1) ++ nums.map (· - 1) ++ [0, 999]).eraseDups
  else match enums[k / 8]? with
    | some n => if n ≤ 1 then [1, 0] else (List.range n).map (· + 1)
    | none => [1, 0]

/-- האם אפשר להימנע מכל הכללים שב־`ds` בבת אחת. -/
partial def avoidAll (c : Cands) : List Rule → Option Cands
  | [] => some c
  | d :: ds =>
    let vals (l : Lit) : List Nat := (c.lookup l.key).getD []
    if d.cond.any fun l => (vals l).all fun v => !l.dom.mem v then avoidAll c ds
    else d.cond.findSome? fun l =>
      let rest := (vals l).filter fun v => !l.dom.mem v
      if rest.isEmpty then none
      else avoidAll (c.map fun (k, vs) => if k == l.key then (k, rest) else (k, vs)) ds

/-- מצב שבו הכלל `r` חל ואין מי שדוחה אותו. -/
def alive (enums : Std.HashMap Nat Nat) (r : Rule) (ds : List Rule) : Option Cands :=
  let lits := r.cond ++ ds.flatMap (·.cond)
  let keys := (lits.map (·.key)).eraseDups
  let c : Cands := keys.map fun k =>
    (k, (candidates enums k ((lits.filter (·.key == k)).map (·.dom))).filter fun v =>
      r.cond.all fun l => l.key != k || l.dom.mem v)
  if c.any (·.2.isEmpty) then none
  else avoidAll c (ds.mergeSort fun a b => a.cond.length ≤ b.cond.length)

private def group (f : Rule → List Nat) (l : List Rule) : Std.HashMap Nat (List Rule) :=
  l.foldl (fun m r => (f r).foldl (fun m k => m.insert k (r :: m.getD k [])) m) {}

elab "check_book" : command => liftTermElabM do
  let atoms : List Atom ← (atomNames (← getEnv)).mapM fun n => (evalAtom n : MetaM Atom)
  -- לכל זוג (משתנה, ערך) שם אחד
  let mut seen : Std.HashMap (Nat × Nat) String := {}
  let mut enums : Std.HashMap Nat Nat := {}
  for a in atoms do
    if let [v] := a.vals then
      if let some n := seen[(a.var, v)]? then throwError "«{n}» ו־«{a.name}» קיבלו אותו מספר"
      seen := seen.insert (a.var, v) a.name
      enums := enums.insert a.var (max v (enums.getD a.var 0))
  -- לכל כלל יש מצב שבו הוא חל
  let literal := bookDespites.map fun d => (d.1, d.2.1)
  let byKey := group (fun r => [r.key]) bookRules
  let mut dead := #[]
  for r in bookRules do
    -- סתירות לפי הפשט (`despite`) נבדקות לחוד, ב־`Clashes`; כאן נבדקים החריגים האחרים
    let ds := (byKey.getD r.key []).filter fun d => defeats d r && !literal.contains (d.ref, r.ref)
    if (alive enums r ds).isNone then dead := dead.push r.ref
  unless dead.isEmpty do throwError "טענות מתות: {dead}"
  logInfo m!"שמות: {atoms.length}, כללים: {bookRules.length}, טענות מתות: 0"

check_book

end Ahava
