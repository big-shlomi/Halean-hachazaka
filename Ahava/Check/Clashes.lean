import Ahava.Check.Rules
/-
  **הסתירות לפי פשט הלשון.**

  בכל מקום שבו שתי טענות בהלכות אינן יכולות להתקיים יחד לפי פשוטן, כתוב ליד אחת מהן `despite`, עם הסבר.
  כאן מוכיחים שבכל אחד מן המקומות האלה הסתירה אמיתית: יש מצב ששתי הטענות מדברות עליו, ואין שום פסק שמקיים את שתיהן.
  משפט העקביות (`Ahava/Check/Consistent.lean`) נכון רק אחרי שמכריעים בהן, והיישוב המוצע אינו של Lean אלא פרשנות.
-/
namespace Ahava
open Lean Elab Command Meta

/-- כל ה־`despite` שבספר: הטענה, הטענה שהיא סותרת, וההסבר. -/
def Halacha.despites (h : Halacha) : List (Nat × Nat × String) :=
  h.claims.flatMap fun c => c.despite.map fun (r, why) => (refBase h.part.idx h.ch h.hal + c.idx, r, why)

def bookDespites : List (Nat × Nat × String) := book.flatMap Halacha.despites

/-- רק הסתירות שבתוך ההלכות עצמן, בלי סדר התפילות. -/
def halachotDespites : List (Nat × Nat × String) :=
  bookDespites.filter fun d => Nat.blt d.1 (refBase 7 0 0) && Nat.blt d.2.1 (refBase 7 0 0)

/-- ערך למשתנה שמקיים את כל התנאים עליו, אם יש. -/
def pickValue (ds : List Dom) : Option Nat :=
  let nums := ds.flatMap fun
    | .iv a b => [a, b]
    | .ge a => [a]
    | .oneOf l => l
    | .noneOf l => l
  ((nums ++ nums.map (· + 1) ++ [0, 999]).filter fun v => ds.all (·.mem v)).head?

/-- מצב שבו שתי רשימות התנאים מתקיימות יחד. -/
def commonSituation (a b : List Lit) : Option (List (Nat × Nat)) :=
  let ls := a ++ b
  (ls.map (·.key)).eraseDups.mapM fun k => do
    return (k, ← pickValue ((ls.filter (·.key == k)).map (·.dom)))

/-- סתירה: שני הכללים, ומצב ששניהם חלים בו. -/
structure Clash where
  a : Rule
  b : Rule
  s : List (Nat × Nat)
deriving Repr

deriving instance ToExpr for Clash

private def findClashes : Except String (List Clash) :=
  halachotDespites.mapM fun (x, y, _) => do
    let some a := bookRules.find? (·.ref == x) | throw s!"{x}"
    let some b := bookRules.find? (·.ref == y) | throw s!"{y}"
    let some s := commonSituation a.cond b.cond | throw s!"{x} / {y}: אין מצב משותף"
    return ⟨a, b, s⟩

elab "compile_clashes" : command => liftTermElabM do
  match findClashes with
  | .error e => throwError e
  | .ok l =>
    addDecl <| .defnDecl
      { name := `Ahava.clashes, levelParams := [], type := toTypeExpr (List Clash), value := toExpr l,
        hints := .abbrev, safety := .safe }

compile_clashes

set_option maxRecDepth 1000000

/-- הטבלה מכסה את כל ה־`despite` שבהלכות, לפי הסדר. -/
theorem clashes_complete :
    clashes.map (fun c => (c.a.ref, c.b.ref)) = halachotDespites.map (fun d => (d.1, d.2.1)) := by decide +kernel

/-- שני הכללים בכל שורה הם כללים של הספר. -/
theorem clashes_in_book : ∀ c ∈ clashes, c.a ∈ bookRules ∧ c.b ∈ bookRules := by
  have h : (clashes.all fun c =>
      allRules.any (fun r => Nat.beq r.ref c.a.ref && decide (r = c.a)) &&
      allRules.any (fun r => Nat.beq r.ref c.b.ref && decide (r = c.b))) = true := by decide +kernel
  intro c hc
  rw [bookRules_eq]
  simp only [List.all_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨r, hr, _, rfl⟩, ⟨r', hr', _, h'⟩⟩ := h c hc
  exact ⟨hr, h' ▸ hr'⟩

/-- **כל אחת מהן היא סתירה אמיתית**: יש מצב ששתי הטענות חלות בו לפי לשונן, ואין פסק שמקיים את שתיהן. -/
theorem clashes_real : ∀ c ∈ clashes, LiteralClash c.a c.b := by
  have h : (clashes.all fun c => clashIn (sit c.s) c.a c.b) = true := by decide +kernel
  intro c hc
  exact clash_sound (List.all_eq_true.mp h c hc)

#print axioms clashes_real

end Ahava
