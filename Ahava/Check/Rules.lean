import Ahava.Seder.Ch05
/-
  כל הספר במקום אחד: `book` היא רשימת כל ההלכות, ו־`bookRules` כל הכללים שיוצאים מן הטענות שלהן.

  כדי שהליבה של Lean תוכל לבדוק אלפי כללים במהירות, הפקודה `compile_book` מחשבת את הכללים פעם אחת וכותבת אותם
  כטבלה של מספרים. הטבלה אינה מתקבלת על סמך החישוב הזה: המשפטים `ruleTable_eq` ו־`allRules_eq`, שהליבה בודקת,
  אומרים שהיא שווה בדיוק ל־`bookRules`.
-/
namespace Ahava
open Lean Elab Command Meta

deriving instance ToExpr for Dom
deriving instance ToExpr for Lit
deriving instance ToExpr for Rule

/-- ספר אהבה כולו, הלכה אחר הלכה. -/
def book : List Halacha := book%

/-- כל הכללים שיוצאים מכל הטענות בספר. -/
def bookRules : List Rule := book.flatMap Halacha.rules

private unsafe def evalTableUnsafe : MetaM (List (List Rule)) :=
  evalExpr (List (List Rule)) (toTypeExpr (List (List Rule)))
    (mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Halacha) (toTypeExpr (List Rule))
      (mkConst ``Halacha.rules) (mkConst ``book))

@[implemented_by evalTableUnsafe] private opaque evalTable : MetaM (List (List Rule))

/-- מוסיף הגדרה `nm := v`, ומשפט `nm_eq : lhs = nm` שמוכח בחישוב של הליבה. -/
private def addTable {α : Type} [ToExpr α] (nm : Name) (v : α) (lhs : Expr) : MetaM Unit := do
  let ty := toTypeExpr α
  addDecl <| .defnDecl
    { name := nm, levelParams := [], type := ty, value := toExpr v, hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl
    { name := nm.appendAfter "_eq", levelParams := [],
      type := mkApp3 (mkConst ``Eq [1]) ty lhs (mkConst nm),
      value := mkApp2 (mkConst ``Eq.refl [1]) ty (mkConst nm) }

elab "compile_book" : command => liftTermElabM do
  let t ← evalTable
  addTable `Ahava.ruleTable t <|
    mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Halacha) (toTypeExpr (List Rule))
      (mkConst ``Halacha.rules) (mkConst ``book)
  addTable `Ahava.allRules t.flatten <|
    mkApp2 (mkConst ``List.flatten [0]) (toTypeExpr Rule) (mkConst `Ahava.ruleTable)

set_option maxRecDepth 1000000 in
compile_book

/-- הטבלה המספרית היא בדיוק הכללים של הספר. -/
theorem bookRules_eq : bookRules = allRules := by
  rw [← allRules_eq, ← ruleTable_eq]
  simp [bookRules, List.flatMap]

end Ahava
