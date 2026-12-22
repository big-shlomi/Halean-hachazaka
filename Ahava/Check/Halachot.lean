import Ahava.Check.Consistent
import Ahava.Check.Clashes
import Ahava.Check.Sanity
import Std.Data.HashMap
/-
  **ההלכות עצמן, בלי סדר התפילות: האם יש טענה שסותרת טענה אחרת?**

  הקוד עובר על כל זוג טענות בשש ההלכות (קריאת שמע, תפילה, תפילין, ציצית, ברכות, מילה), אחרי שהסימון `despite` הוסר
  מכולן, ומדווח בזמן הקומפילציה (`warning`) על שני סוגים:

  * **סתירה**: שתי טענות על אותו דבר, באותו מצב, שאינן יכולות להתקיים יחד;
  * **ביטול**: טענה שטענות אחרות מבטלות אותה בכל מצב שבו היא אמורה לחול, כך שלא נשאר ממנה דבר.

  שני סוגי התנגשות אינם מדווחים, ומספרם מופיע בסיכום: זוג שסומן בקידוד ככלל וחריג (`except`), וזוג שבו טענה אחת
  מחייבת או מתירה וחברתה פוטרת או אוסרת בתנאים אחרים. בזוג כזה הקוד מניח שהפטור או האיסור גוברים (`yields`).
-/
namespace Ahava
open Lean Elab Command Meta

/-- ההלכות עצמן. -/
def halachot : List Halacha := book.filter fun h => h.part != .seder

def halachotRules : List Rule := halachot.flatMap Halacha.rules

theorem halachotRules_sub {r : Rule} (h : r ∈ halachotRules) : r ∈ bookRules := by
  simp only [halachotRules, halachot, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨x, ⟨hx, _⟩, hr⟩ := h
  exact List.mem_flatMap.mpr ⟨x, hx, hr⟩

/-- ההלכות עקביות, אחרי שמכריעים בסתירות המסומנות `despite`. -/
theorem halachot_consistent : Consistent halachotRules :=
  consistent_of_pairs fun r₁ h₁ r₂ h₂ => book_pairs r₁ (halachotRules_sub h₁) r₂ (halachotRules_sub h₂)

/-! ## חיפוש הסתירות -/

inductive Kind | exception | yields | contradiction
deriving Repr, DecidableEq

/-- כל הטענות של ההלכות, כשהסימון `despite` מוסר מהן. מה שנשאר סותר הוא סתירה שהקוד מוצא מעצמו. -/
def rawRules : List Rule := halachot.flatMap fun h =>
  h.claims.flatMap fun c => ({ c with despite := [] } : Claim).rules (refBase h.part.idx h.ch h.hal)

/-- האם שני הכללים דורשים דברים שאינם יכולים להתקיים יחד, במצב ששניהם מדברים עליו. -/
def collide (a b : Rule) : Bool :=
  a.key == b.key && !(leHi a.lo b.hi && leHi b.lo a.hi) && !condDisjoint a b

def classify (a b : Rule) : Kind :=
  if a.over.contains b.ref || b.over.contains a.ref then .exception
  else if defeats a b || defeats b a then .yields
  else .contradiction

/-- כל הזוגות המתנגשים, עם הקבוצה של כל אחד. -/
def collisions : List (Rule × Rule × Kind) :=
  let m : Std.HashMap Nat (List Rule) :=
    rawRules.foldl (fun m r => m.insert r.key (r :: m.getD r.key [])) {}
  (m.toList.flatMap fun (_, l) => go l.reverse).mergeSort fun x y =>
    x.1.ref < y.1.ref || (x.1.ref == y.1.ref && x.2.1.ref ≤ y.2.1.ref)
where
  go : List Rule → List (Rule × Rule × Kind)
    | [] => []
    | a :: l => (l.filter (collide a)).map (fun b => (a, b, classify a b)) ++ go l

def countKind (k : Kind) : Nat := (collisions.filter (·.2.2 == k)).length

/-- מראה מקום קריא: חלק, פרק, הלכה, טענה. -/
def showRef (r : Nat) : String :=
  let nm := match r / 1000000000 with
    | 1 => "קריאת שמע" | 2 => "תפילה" | 3 => "תפילין" | 4 => "ציצית" | 5 => "ברכות" | 6 => "מילה" | _ => "סדר התפילות"
  s!"{nm} {r / 1000000 % 1000}:{r / 1000 % 1000} (#{r % 1000})"

/-- הציטוט שהטענה עומדת תחתיו. -/
def quoteOf (r : Nat) : String :=
  match halachot.find? fun h => refBase h.part.idx h.ch h.hal == r / 1000 * 1000 with
  | none => ""
  | some h => ((h.passages.find? fun p => p.claims.any fun c => c.idx == r % 1000).map (·.quote)).getD ""

/-- הזוגות שהקוד מצא כסתירה. -/
def contradictionRefs : List (Nat × Nat) :=
  ((collisions.filter (·.2.2 == .contradiction)).map fun (a, b, _) => (a.ref, b.ref)).eraseDups

/-- לכל משתנה, הערך הגבוה ביותר שמוזכר בו. -/
def enumsOf (R : List Rule) : Std.HashMap Nat Nat :=
  R.foldl (fun m r => r.cond.foldl (fun m l =>
    let vs := match l.dom with
      | .oneOf l | .noneOf l => l
      | _ => []
    if l.key % 8 == 0 then m.insert (l.key / 8) (vs.foldl max (m.getD (l.key / 8) 1)) else m) m) {}

/-- הטענות שאחרות מבטלות אותן לגמרי, ולכל אחת מי מבטל אותה לבדו. -/
def cancelled : List (Nat × List Nat) :=
  let byKey : Std.HashMap Nat (List Rule) :=
    rawRules.foldl (fun m r => m.insert r.key (r :: m.getD r.key [])) {}
  let en := enumsOf rawRules
  rawRules.filterMap fun r =>
    let ds := (byKey.getD r.key []).filter fun d => defeats d r
    if (alive en r ds).isSome then none
    else some (r.ref, (ds.filter fun d => (alive en r [d]).isNone).map (·.ref))

elab "check_halachot" : command => do
  let bad := contradictionRefs
  let gone := cancelled
  for (a, b) in bad do
    logWarning m!"סתירה: {showRef a} ✗ {showRef b}\n  א: {quoteOf a}\n  ב: {quoteOf b}"
  for (r, by') in gone do
    logWarning m!"ביטול: {showRef r} מתבטלת מפני {", ".intercalate (by'.map showRef)}\n  א: {quoteOf r}\n  ב: {" / ".intercalate (by'.map quoteOf)}"
  logInfo m!"הלכות: {halachot.length}, טענות: {(halachot.map (·.claims.length)).sum}. \
    סתירות: {bad.length}, טענות שמתבטלות לגמרי: {gone.length}. \
    לא נספרו: {countKind .exception} זוגות של כלל וחריג, {countKind .yields} זוגות של חיוב מול פטור או איסור בתנאים אחרים."

check_halachot

end Ahava
