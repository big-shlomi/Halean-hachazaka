import Ahava.Core
/-
  שכבת הטענות: שמות בעברית למעשים, למצבים ולעובדות, והמעמדות ההלכתיים.
  כל טענה (`Claim`) מתורגמת לכללים (`Rule`) של הליבה.
-/
namespace Ahava

/-- שם של מעשה, מצב, אדם, זמן או עובדה. שמות שמוציאים זה את זה (כמו שעות היום)
חולקים את אותו `var` ונבדלים ב־`vals`. -/
structure Atom where
  var  : Nat
  vals : List Nat
  name : String
deriving Repr, Inhabited, DecidableEq

def Atom.code (a : Atom) : Nat := a.var * 1000 + a.vals.headD 0

/-- `p @ x`: התכונה או המעשה `p` ביחס לדבר `x`. -/
def Atom.app (p x : Atom) : Atom :=
  { var := p.var * 2 ^ 40 + x.code, vals := [1], name := p.name ++ " ‹" ++ x.name ++ "›" }

/-- המעמדות. -/
inductive Status where
  /-- חובה, מצוה, צריך -/
  | must
  /-- ראוי, משובח, מצוה מן המובחר, מנהג טוב -/
  | should
  /-- מותר, רשאי -/
  | may
  /-- רשות: מותר, ואינו חובה -/
  | optional
  /-- פטור, אינו צריך -/
  | exempt
  /-- לא יעשה, מגונה, אין ראוי -/
  | avoid
  /-- אסור, אינו רשאי -/
  | forbid
  /-- יצא, כשר, עשה כלום -/
  | valid
  /-- לא יצא, פסול, לא עשה כלום -/
  | invalid
  /-- כך הוא -/
  | fact
  /-- אין הדבר כן -/
  | nofact
deriving Repr, Inhabited, DecidableEq

/-- על איזה ממד של האטום המעמד מדבר: 0 אמת, 1 מעשה, 2 תוקף. -/
def Status.dim : Status → Nat
  | .fact | .nofact => 0
  | .valid | .invalid => 2
  | _ => 1

/-- סולם המעשה: 0 אסור, 1 מגונה, 2 רשות, 3 ראוי, 4 חובה. סולם התוקף והאמת: 0 לא, 1 כן. -/
def Status.range : Status → Nat × Nat
  | .must => (4, 4)
  | .should => (3, 4)
  | .may => (1, 4)
  | .optional => (1, 3)
  | .exempt => (0, 3)
  | .avoid => (0, 1)
  | .forbid => (0, 0)
  | .valid => (1, 1)
  | .invalid => (0, 0)
  | .fact => (1, 1)
  | .nofact => (0, 0)

/-- תנאי בטענה. -/
inductive Cond where
  | is (a : Atom)
  | no (a : Atom)
  | among (as : List Atom)
  | eq (a : Atom) (n : Nat)
  | ge (a : Atom) (n : Nat)
  | le (a : Atom) (n : Nat)
deriving Repr, Inhabited

def Cond.lit : Cond → Lit
  | .is a => ⟨a.var * 8, .oneOf a.vals⟩
  | .no a => ⟨a.var * 8, .noneOf a.vals⟩
  | .among as => ⟨(as.headD default).var * 8, .oneOf (as.flatMap (·.vals))⟩
  | .eq a n => ⟨a.var * 8 + 3, .iv n n⟩
  | .ge a n => ⟨a.var * 8 + 3, .ge n⟩
  | .le a n => ⟨a.var * 8 + 3, .iv 0 n⟩

/-- מסקנה של טענה. -/
inductive Concl where
  /-- מעמד הלכתי או עובדה -/
  | st (s : Status) (a : Atom)
  /-- מניין או שיעור: בין `lo` ל־`hi` -/
  | num (a : Atom) (lo : Nat) (hi : Option Nat)
  /-- הגדרה או זהות: `a` הוא `b` -/
  | defn (a b : Atom)
  /-- רשימה: אלו הם פרטי `a`. מניין `a` נקבע לפי אורך הרשימה, ולכן אם הרמב"ם נקב במספר אחר, תימצא סתירה -/
  | items (a : Atom) (l : List Atom)
deriving Repr, Inhabited

/-- טענה אחת מתוך הלכה. -/
structure Claim where
  /-- מספר הטענה בתוך ההלכה -/
  idx     : Nat
  concl   : Concl
  cond    : List Cond := []
  /-- הטעם שהרמב"ם נותן -/
  since   : List Atom := []
  /-- טענות שהטענה הזאת היא חריג שלהן -/
  except  : List Nat := []
  /-- טענות שסותרות את הטענה הזאת לפי פשוטן, עם הסבר ליישוב -/
  despite : List (Nat × String) := []
deriving Repr, Inhabited

def Concl.rule : Concl → Nat × Nat × Option Nat
  | .st s a =>
    match s with
    | .fact => (a.var * 8, a.vals.headD 1, some (a.vals.headD 1))
    | _ => (a.var * 8 + s.dim, s.range.1, some s.range.2)
  | .num a lo hi => (a.var * 8 + 3, lo, hi)
  | .defn a b => (a.var * 8 + 4, b.code, some b.code)
  | .items a l => (a.var * 8 + 3, l.length, some l.length)

/-- הפרטים שברשימה: כל אחד מהם הוא בכלל `a`. -/
def Concl.members : Concl → List Atom
  | .items a l => l.map a.app
  | _ => []

/-- "מותר" ו"יצא" נסוגים מפני איסור ופסול שבאים מצד אחר, ו"חייב" מפני פטור או איסור שבאים מצד אחר. -/
def Concl.yields : Concl → Option Nat
  | .st .valid _ | .st .may _ | .st .optional _ => some 0
  | .st .must _ | .st .should _ => some 3
  | _ => none

/-- משמעות הטענה: כלל אחד למסקנה, וכלל עובדה לכל פרט ברשימה ולכל טעם. -/
def Claim.rules (base : Nat) (c : Claim) : List Rule :=
  let cond := c.cond.map Cond.lit
  let ref := base + c.idx
  let (key, lo, hi) := c.concl.rule
  { ref, cond, key, lo, hi, over := c.except ++ c.despite.map (·.1), yields := c.concl.yields }
    :: (c.concl.members ++ c.since).map fun a =>
      { ref, cond, key := a.var * 8, lo := a.vals.headD 1, hi := some (a.vals.headD 1), over := [] }

/-- חלקי ספר אהבה. -/
inductive Part where
  | ks | tefila | tefillin | tzitzit | brachot | mila | seder
deriving Repr, Inhabited, DecidableEq

def Part.idx : Part → Nat
  | .ks => 1 | .tefila => 2 | .tefillin => 3 | .tzitzit => 4 | .brachot => 5 | .mila => 6 | .seder => 7

def Part.heName : Part → String
  | .ks => "קריאת שמע"
  | .tefila => "תפילה וברכת כהנים"
  | .tefillin => "תפילין ומזוזה וספר תורה"
  | .tzitzit => "ציצית"
  | .brachot => "ברכות"
  | .mila => "מילה"
  | .seder => "סדר התפילות"

/-- מראה מקום של הלכה, כמספר אחד. מספר הטענה מתווסף אליו. -/
def refBase (p ch hal : Nat) : Nat := p * 1000000000 + ch * 1000000 + hal * 1000

/-- קטע מלשון הרמב"ם, ומה שנטען בו. -/
structure Passage where
  /-- הציטוט, אות באות -/
  quote  : String
  claims : List Claim := []
  /-- הקטע הוא נוסח של טקסט (ברכה, תפילה, פסוקים) -/
  texts  : List Atom := []
  /-- משפטי Lean שמוכיחים את האמור בקטע (חשבון, מניין, רשימות) -/
  thms   : List String := []
deriving Repr, Inhabited

/-- הלכה שלמה. -/
structure Halacha where
  part : Part
  ch   : Nat
  hal  : Nat
  passages : List Passage
deriving Repr, Inhabited

def Halacha.claims (h : Halacha) : List Claim := h.passages.flatMap (·.claims)

def Halacha.rules (h : Halacha) : List Rule :=
  h.claims.flatMap (·.rules (refBase h.part.idx h.ch h.hal))

end Ahava
