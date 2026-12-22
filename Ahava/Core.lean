/-
  הליבה הלוגית.

  כל טענה בספר מתורגמת לכלל מהצורה:
      אם מתקיימים תנאים כאלה וכאלה  ⟹  ערכו של משתנה פלוני נמצא בתחום פלוני.

  "חובה", "אסור", "מותר", "פטור" הם תחומים על סולם אחד של חמש מדרגות,
  "יצא / לא יצא" הם תחומים על סולם של שתי מדרגות, וכן הלאה.
  שתי טענות סותרות זו את זו כאשר יש מצב אחד שבו שתיהן חלות, והתחומים שלהן זרים.

  הקובץ הזה אינו תלוי בשום ספרייה חיצונית, ואין בו אקסיומות.
-/
namespace Ahava

/-! ## תחומים -/

/-- תחום של ערכים מותרים למשתנה. -/
inductive Dom where
  /-- בין `lo` ל־`hi`, כולל. -/
  | iv (lo hi : Nat)
  /-- לפחות `lo`. -/
  | ge (lo : Nat)
  /-- אחד מן הערכים שברשימה. -/
  | oneOf (l : List Nat)
  /-- שום ערך מן הרשימה. -/
  | noneOf (l : List Nat)
deriving Repr, Inhabited, DecidableEq

/-- שייכות לתחום. -/
def Dom.mem : Dom → Nat → Bool
  | .iv lo hi, v => Nat.ble lo v && Nat.ble v hi
  | .ge lo, v => Nat.ble lo v
  | .oneOf l, v => l.any (Nat.beq v)
  | .noneOf l, v => !(l.any (Nat.beq v))

/-- בדיקה שמאשרת ששני תחומים זרים. אם החזירה `true`, אין ערך השייך לשניהם. -/
def Dom.disjoint : Dom → Dom → Bool
  | .oneOf l, d => l.all fun v => !d.mem v
  | d, .oneOf l => l.all fun v => !d.mem v
  | .iv a b, .iv c d => Nat.blt b c || Nat.blt d a
  | .iv _ b, .ge c => Nat.blt b c
  | .ge c, .iv _ b => Nat.blt b c
  | .noneOf l, .iv a b => Nat.beq a b && l.any (Nat.beq a)
  | .iv a b, .noneOf l => Nat.beq a b && l.any (Nat.beq a)
  | _, _ => false

theorem all_not_mem {l : List Nat} {d : Dom} {v : Nat}
    (h : (l.all fun v => !d.mem v) = true) (hv : l.any (Nat.beq v) = true) :
    d.mem v = false := by
  rw [List.all_eq_true] at h
  rw [List.any_eq_true] at hv
  obtain ⟨x, hx, hxv⟩ := hv
  have : v = x := Nat.eq_of_beq_eq_true hxv
  subst this
  simpa using h v hx

theorem point_not_mem {l : List Nat} {a b v : Nat}
    (h : (Nat.beq a b && l.any (Nat.beq a)) = true)
    (h₁ : (!(l.any (Nat.beq v))) = true) (h₂ : (Nat.ble a v && Nat.ble v b) = true) : False := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h h₂
  have hab := Nat.eq_of_beq_eq_true h.1
  have hv : v = a := by omega
  subst hv
  rw [h.2] at h₁
  cases h₁

/-- נכונות בדיקת הזרות. -/
theorem Dom.disjoint_sound {d₁ d₂ : Dom} (h : d₁.disjoint d₂ = true) (v : Nat) :
    ¬ (d₁.mem v = true ∧ d₂.mem v = true) := by
  rintro ⟨h₁, h₂⟩
  match d₁, d₂ with
  | .oneOf l, d =>
    have := all_not_mem (d := d) (by simpa [Dom.disjoint] using h) (by simpa [Dom.mem] using h₁)
    rw [this] at h₂; cases h₂
  | .iv a b, .oneOf l | .ge a, .oneOf l | .noneOf m, .oneOf l =>
    have := all_not_mem (d := _) (by simpa only [Dom.disjoint] using h) (by simpa [Dom.mem] using h₂)
    rw [this] at h₁; cases h₁
  | .iv a b, .iv c d =>
    simp only [Dom.disjoint, Dom.mem, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h h₁ h₂
    omega
  | .iv a b, .ge c | .ge c, .iv a b =>
    simp only [Dom.disjoint, Dom.mem, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h h₁ h₂
    omega
  | .noneOf l, .iv a b => exact point_not_mem h h₁ h₂
  | .iv a b, .noneOf l => exact point_not_mem h h₂ h₁
  | .ge _, .ge _ | .ge _, .noneOf _ | .noneOf _, .ge _ | .noneOf _, .noneOf _ =>
    simp [Dom.disjoint] at h

/-! ## כללים -/

/-- תנאי על משתנה אחד. -/
structure Lit where
  key : Nat
  dom : Dom
deriving Repr, Inhabited, DecidableEq

/-- כלל: אם כל התנאים `cond` מתקיימים, ערכו של `key` הוא לפחות `lo`, ולכל היותר `hi` (אם יש `hi`).
`over` היא רשימת הכללים שהכלל הזה הוא חריג להם.

`yields` מבטא "כל השאר שווה". "מותר" ו"יצא" פירושם שהדבר הנזכר אינו מעכב, ולא שאין שום דבר אחר
שמעכב, ולכן הם נסוגים מפני איסור או פסול שבא מצד אחר. "חייב" נסוג באותו אופן מפני פטור או איסור
שבא מצד אחר (טמא חייב בקריאת שמע, ואשה טמאה פטורה; כהן חייב לשאת את כפיו, וכהן שיכור אסור). אם הכלל כולו נבלע בכלל הדוחה אותו, צריך חריג מפורש,
אחרת בדיקת "אין כלל מת" נכשלת. -/
structure Rule where
  ref  : Nat
  cond : List Lit
  key  : Nat
  lo   : Nat
  hi   : Option Nat
  over : List Nat
  yields : Option Nat := none
deriving Repr, Inhabited, DecidableEq

/-- מצב: ערך לכל משתנה נתון (שעה, אדם, מקום, מה כבר קרה). -/
abbrev Situation := Nat → Nat

/-- פסק: ערך לכל משתנה פסוק (חובה או איסור, יצא או לא יצא, מניין, הגדרה). -/
abbrev Verdict := Nat → Nat

/-- כל תנאי הכלל מתקיימים במצב `s`. -/
def Rule.sat (r : Rule) (s : Situation) : Prop :=
  ∀ l ∈ r.cond, l.dom.mem (s l.key) = true

/-- הפסק `v` מקיים את הכלל. -/
def Rule.holds (r : Rule) (v : Verdict) : Prop :=
  r.lo ≤ v r.key ∧ ∀ h, r.hi = some h → v r.key ≤ h

/-- הכלל `r` נסוג מפני כללים שתחומם מתחיל ב־0 ואינו עובר את `r.yields`. -/
def yieldsTo (r r' : Rule) : Bool :=
  match r.yields, r'.hi with
  | some a, some b => Nat.ble b a && Nat.beq r'.lo 0
  | _, _ => false

/-- `r'` דוחה את `r`: שניהם מדברים על אותו משתנה, ו־`r'` הוא חריג מפורש ל־`r`, או ש־`r` נסוג מפניו ואינו חריג מפורש לו. -/
def defeats (r' r : Rule) : Bool :=
  Nat.beq r'.key r.key &&
    (r'.over.any (Nat.beq r.ref) || (yieldsTo r r' && !(r.over.any (Nat.beq r'.ref))))

/-- הכלל חל במצב `s`: תנאיו מתקיימים, ושום כלל שדוחה אותו אינו חל שם. -/
def Active (R : List Rule) (s : Situation) (r : Rule) : Prop :=
  r.sat s ∧ ∀ r' ∈ R, defeats r' r = true → ¬ r'.sat s

/-- אוסף כללים עקבי: **בכל** מצב אפשרי יש פסק אחד שמקיים את כל הכללים החלים בו. -/
def Consistent (R : List Rule) : Prop :=
  ∀ s : Situation, ∃ v : Verdict, ∀ r ∈ R, Active R s r → r.holds v

/-! ## הבדיקה המכנית -/

/-- יש משתנה ששני הכללים דורשים ממנו ערכים זרים, ולכן אין מצב ששניהם חלים בו. -/
def condDisjoint (r₁ r₂ : Rule) : Bool :=
  r₁.cond.any fun l₁ => r₂.cond.any fun l₂ => Nat.beq l₁.key l₂.key && l₁.dom.disjoint l₂.dom

/-- הגבול התחתון `lo` אינו עובר את הגבול העליון `hi`. -/
def leHi (lo : Nat) : Option Nat → Bool
  | none => true
  | some h => Nat.ble lo h

/-- שני כללים מתיישבים: או שהמסקנות שלהם מתיישבות, או שאין מצב ששניהם חלים בו,
או שאחד מהם דוחה את השני. -/
def compat (r₁ r₂ : Rule) : Bool :=
  !(Nat.beq r₁.key r₂.key) || (leHi r₁.lo r₂.hi && leHi r₂.lo r₁.hi)
    || condDisjoint r₁ r₂ || defeats r₁ r₂ || defeats r₂ r₁

/-- כל כלל מתיישב עם כל הבאים אחריו ועם עצמו. -/
def pairsOk : List Rule → Bool
  | [] => true
  | r :: rs => leHi r.lo r.hi && rs.all (compat r) && pairsOk rs

theorem compat_comm (r₁ r₂ : Rule) (h : compat r₁ r₂ = true) : 
    r₁.key = r₂.key → leHi r₁.lo r₂.hi = true ∧ leHi r₂.lo r₁.hi = true ∨
      condDisjoint r₁ r₂ = true ∨ defeats r₁ r₂ = true ∨ defeats r₂ r₁ = true := by
  intro hk
  simp only [compat, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with (((h | h) | h) | h) | h
  · rw [hk] at h; simp at h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem condDisjoint_sound {r₁ r₂ : Rule} (h : condDisjoint r₁ r₂ = true) (s : Situation) :
    ¬ (r₁.sat s ∧ r₂.sat s) := by
  rintro ⟨h₁, h₂⟩
  simp only [condDisjoint, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨l₁, hl₁, l₂, hl₂, hk, hd⟩ := h
  have hk := Nat.eq_of_beq_eq_true hk
  exact Dom.disjoint_sound hd (s l₁.key) ⟨h₁ l₁ hl₁, hk ▸ h₂ l₂ hl₂⟩

/-- מה שמובטח לנו על כל זוג כללים בעלי אותו משתנה. -/
def PairOk (r₁ r₂ : Rule) : Prop :=
  r₁.key = r₂.key → leHi r₁.lo r₂.hi = true ∨
      condDisjoint r₁ r₂ = true ∨ condDisjoint r₂ r₁ = true ∨
      defeats r₁ r₂ = true ∨ defeats r₂ r₁ = true

theorem pairsOk_sound {R : List Rule} (h : pairsOk R = true) :
    ∀ r₁ ∈ R, ∀ r₂ ∈ R, PairOk r₁ r₂ := by
  induction R with
  | nil => intro r₁ h₁; cases h₁
  | cons r rs ih =>
    simp only [pairsOk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hself, hall⟩, hrs⟩ := h
    intro r₁ h₁ r₂ h₂ hk
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact .inl hself
      · rcases compat_comm _ _ (hall r₂ h₂') hk with h | h | h | h
        · exact .inl h.1
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rcases compat_comm _ _ (hall r₁ h₁') hk.symm with h | h | h | h
        · exact .inl h.2
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inr (.inr (.inl h)))
      · exact ih hrs r₁ h₁' r₂ h₂' hk

/-- רשימה של שישה כללים לכל היותר. -/
def small : List Rule → Bool
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] => true
  | _ => false

/-- אותה בדיקה, מהירה יותר: מפצלים את הרשימה שוב ושוב לפי הסיביות של המשתנה, ובודקים זוגות רק ברשימות קטנות.
שני כללים על אותו משתנה נופלים תמיד באותו צד, ולכן שום זוג שיכול לסתור אינו נשמט (`splitOk_sound`). -/
def splitOk : Nat → Nat → List Rule → Bool
  | 0, _, l => pairsOk l
  | d + 1, p, l =>
    match small l with
    | true => pairsOk l
    | false => splitOk d (p * 2) (l.filter fun r => Nat.beq (r.key / p % 2) 0) &&
               splitOk d (p * 2) (l.filter fun r => !(Nat.beq (r.key / p % 2) 0))

theorem splitOk_sound {d p : Nat} {R : List Rule} (h : splitOk d p R = true) :
    ∀ r₁ ∈ R, ∀ r₂ ∈ R, PairOk r₁ r₂ := by
  induction d generalizing p R with
  | zero => exact pairsOk_sound h
  | succ d ih =>
    unfold splitOk at h
    split at h
    · exact pairsOk_sound h
    · simp only [Bool.and_eq_true] at h
      intro r₁ h₁ r₂ h₂ hk
      cases hb : Nat.beq (r₁.key / p % 2) 0 with
      | true =>
        exact ih h.1 r₁ (by simp [List.mem_filter, h₁, hb]) r₂ (by simp [List.mem_filter, h₂, ← hk, hb]) hk
      | false =>
        exact ih h.2 r₁ (by simp [List.mem_filter, h₁, hb]) r₂ (by simp [List.mem_filter, h₂, ← hk, hb]) hk

/-- הכללים שמשתנם נופל במנה `b` מתוך `n`. כל מנה נבדקת במשפט נפרד, כדי לחסוך בזיכרון. -/
def chunk (n b : Nat) (R : List Rule) : List Rule :=
  R.filter fun r => Nat.beq (r.key / 8 % n) b

theorem chunks_sound {n d p : Nat} {R : List Rule} (hn : 0 < n)
    (h : ∀ b, b < n → splitOk d p (chunk n b R) = true) : ∀ r₁ ∈ R, ∀ r₂ ∈ R, PairOk r₁ r₂ := by
  intro r₁ h₁ r₂ h₂ hk
  have hb := h (r₁.key / 8 % n) (Nat.mod_lt _ hn)
  refine splitOk_sound hb r₁ ?_ r₂ ?_ hk
  · simp [chunk, List.mem_filter, h₁]
  · simp [chunk, List.mem_filter, h₂, hk]

/-! ## משפט העקביות -/

/-- הגבול התחתון הגבוה ביותר שדורשים הכללים החלים על המשתנה `k`. -/
noncomputable def maxLo (R : List Rule) (P : Rule → Prop) (k : Nat) : Nat :=
  open Classical in
  R.foldr (fun r m => if P r ∧ r.key = k then max r.lo m else m) 0

theorem le_maxLo {R : List Rule} {P : Rule → Prop} {r : Rule} (hr : r ∈ R) (hP : P r) :
    r.lo ≤ maxLo R P r.key := by
  induction R with
  | nil => cases hr
  | cons a as ih =>
    simp only [maxLo, List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | h
    · rw [if_pos ⟨hP, rfl⟩]; exact Nat.le_max_left _ _
    · have := ih h
      simp only [maxLo] at this
      split
      · exact Nat.le_trans this (Nat.le_max_right _ _)
      · exact this

theorem maxLo_le {R : List Rule} {P : Rule → Prop} {k b : Nat}
    (h : ∀ r ∈ R, P r → r.key = k → r.lo ≤ b) : maxLo R P k ≤ b := by
  induction R with
  | nil => simp [maxLo]
  | cons a as ih =>
    have ih := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [maxLo, List.foldr_cons] at ih ⊢
    split
    next hc => exact Nat.max_le.mpr ⟨h a List.mem_cons_self hc.1 hc.2, ih⟩
    next => exact ih

/-- **משפט**: אם כל זוג כללים מתיישב, אז בכל מצב יש פסק שמקיים את כל הכללים החלים. -/
theorem consistent_of_pairs {R : List Rule} (h : ∀ r₁ ∈ R, ∀ r₂ ∈ R, PairOk r₁ r₂) :
    Consistent R := by
  intro s
  refine ⟨maxLo R (Active R s), fun r hr ha => ⟨le_maxLo hr ha, fun b hb => ?_⟩⟩
  refine maxLo_le fun r' hr' ha' hk => ?_
  rcases h r' hr' r hr hk with h | h | h | h | h
  · rw [hb] at h; simpa [leHi] using h
  · exact absurd ⟨ha'.1, ha.1⟩ (condDisjoint_sound h s)
  · exact absurd ⟨ha.1, ha'.1⟩ (condDisjoint_sound h s)
  · exact absurd ha'.1 (ha.2 r' hr' h)
  · exact absurd ha.1 (ha'.2 r hr h)

/-- הבדיקה המכנית מוכיחה עקביות. -/
theorem consistent_of_check {d p : Nat} {R : List Rule} (h : splitOk d p R = true) : Consistent R :=
  consistent_of_pairs (splitOk_sound h)

/-- אותו דבר, כשכל מנה נבדקה לחוד. -/
theorem consistent_of_chunks {n d p : Nat} {R : List Rule} (hn : 0 < n)
    (h : ∀ b, b < n → splitOk d p (chunk n b R) = true) : Consistent R :=
  consistent_of_pairs (chunks_sound hn h)

/-! ## הכללים אינם ריקים -/

/-- מצב הנתון ברשימת זוגות (משתנה, ערך). כל שאר המשתנים מקבלים 0. -/
def sit : List (Nat × Nat) → Situation
  | [], _ => 0
  | (a, v) :: ls, k => if Nat.beq a k then v else sit ls k

def satB (r : Rule) (s : Situation) : Bool := r.cond.all fun l => l.dom.mem (s l.key)

theorem satB_iff {r : Rule} {s : Situation} : satB r s = true ↔ r.sat s := by
  simp [satB, Rule.sat, List.all_eq_true]

/-- יש מצב שבו הכלל חל בפועל, כלומר החריגים לא בלעו אותו לגמרי. -/
def aliveIn (R : List Rule) (r : Rule) (s : Situation) : Bool :=
  satB r s && R.all fun r' => !(defeats r' r) || !(satB r' s)

theorem active_of_aliveIn {R : List Rule} {r : Rule} {s : Situation} (h : aliveIn R r s = true) :
    Active R s r := by
  simp only [aliveIn, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨satB_iff.mp h.1, fun r' hr' ho hs => ?_⟩
  rcases h.2 r' hr' with h | h
  · rw [h] at ho; cases ho
  · rw [satB_iff.mpr hs] at h; cases h

/-! ## סתירה מילולית -/

/-- שני כללים סותרים לפי פשוטם: יש מצב ששניהם מדברים עליו, ואין פסק שמקיים את שניהם. -/
def LiteralClash (r₁ r₂ : Rule) : Prop :=
  ∃ s : Situation, r₁.sat s ∧ r₂.sat s ∧ ¬ ∃ v : Verdict, r₁.holds v ∧ r₂.holds v

/-- בדיקה מכנית לסתירה מילולית, במצב נתון. -/
def clashIn (s : Situation) (r₁ r₂ : Rule) : Bool :=
  Nat.beq r₁.key r₂.key && satB r₁ s && satB r₂ s
    && (!(leHi r₁.lo r₂.hi) || !(leHi r₂.lo r₁.hi))

theorem clash_sound {s : Situation} {r₁ r₂ : Rule} (h : clashIn s r₁ r₂ = true) :
    LiteralClash r₁ r₂ := by
  simp only [clashIn, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hk, h₁⟩, h₂⟩, h⟩ := h
  have hk := Nat.eq_of_beq_eq_true hk
  refine ⟨s, satB_iff.mp h₁, satB_iff.mp h₂, ?_⟩
  rintro ⟨v, hv₁, hv₂⟩
  rcases h with h | h
  · cases hh : r₂.hi with
    | none => simp [hh, leHi] at h
    | some b =>
      have := hv₂.2 b hh
      have h' : ¬ r₁.lo ≤ b := fun hle => by
        simp [hh, leHi, Nat.ble_eq_true_of_le hle] at h
      exact h' (Nat.le_trans hv₁.1 (hk ▸ this))
  · cases hh : r₁.hi with
    | none => simp [hh, leHi] at h
    | some b =>
      have := hv₁.2 b hh
      have h' : ¬ r₂.lo ≤ b := fun hle => by
        simp [hh, leHi, Nat.ble_eq_true_of_le hle] at h
      exact h' (Nat.le_trans hv₂.1 (hk ▸ this))

end Ahava
