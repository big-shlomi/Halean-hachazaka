import Ahava.Check.Rules
/-
  **המשפט המרכזי**: כל הטענות של ספר אהבה עקביות יחד.

  לכל מצב אפשרי (שעה, אדם, מקום, מה כבר קרה) יש פסק אחד שמקיים בבת אחת את כל הטענות שחלות בו.
  טענה אינה חלה במקום שיש לה חריג מפורש. החריגים כתובים ליד הטענות במילה `except`, והמקומות שבהם הסתירה היא
  לפי פשט הלשון כתובים במילה `despite`, עם הסבר (ראו `Ahava/Check/Clashes.lean`).
-/
namespace Ahava

/- הבדיקה מחולקת ל־17 מנות לפי מספר המשתנה. כל מנה היא חישוב שהליבה של Lean מבצעת. -/
set_option maxRecDepth 1000000

theorem chunk0 : splitOk 60 8 (chunk 17 0 allRules) = true := by decide +kernel
theorem chunk1 : splitOk 60 8 (chunk 17 1 allRules) = true := by decide +kernel
theorem chunk2 : splitOk 60 8 (chunk 17 2 allRules) = true := by decide +kernel
theorem chunk3 : splitOk 60 8 (chunk 17 3 allRules) = true := by decide +kernel
theorem chunk4 : splitOk 60 8 (chunk 17 4 allRules) = true := by decide +kernel
theorem chunk5 : splitOk 60 8 (chunk 17 5 allRules) = true := by decide +kernel
theorem chunk6 : splitOk 60 8 (chunk 17 6 allRules) = true := by decide +kernel
theorem chunk7 : splitOk 60 8 (chunk 17 7 allRules) = true := by decide +kernel
theorem chunk8 : splitOk 60 8 (chunk 17 8 allRules) = true := by decide +kernel
theorem chunk9 : splitOk 60 8 (chunk 17 9 allRules) = true := by decide +kernel
theorem chunk10 : splitOk 60 8 (chunk 17 10 allRules) = true := by decide +kernel
theorem chunk11 : splitOk 60 8 (chunk 17 11 allRules) = true := by decide +kernel
theorem chunk12 : splitOk 60 8 (chunk 17 12 allRules) = true := by decide +kernel
theorem chunk13 : splitOk 60 8 (chunk 17 13 allRules) = true := by decide +kernel
theorem chunk14 : splitOk 60 8 (chunk 17 14 allRules) = true := by decide +kernel
theorem chunk15 : splitOk 60 8 (chunk 17 15 allRules) = true := by decide +kernel
theorem chunk16 : splitOk 60 8 (chunk 17 16 allRules) = true := by decide +kernel

theorem all_chunks : ∀ b, b < 17 → splitOk 60 8 (chunk 17 b allRules) = true
  | 0, _ => chunk0
  | 1, _ => chunk1
  | 2, _ => chunk2
  | 3, _ => chunk3
  | 4, _ => chunk4
  | 5, _ => chunk5
  | 6, _ => chunk6
  | 7, _ => chunk7
  | 8, _ => chunk8
  | 9, _ => chunk9
  | 10, _ => chunk10
  | 11, _ => chunk11
  | 12, _ => chunk12
  | 13, _ => chunk13
  | 14, _ => chunk14
  | 15, _ => chunk15
  | 16, _ => chunk16
  | n + 17, h => absurd h (by omega)

/-- כל זוג כללים בספר מתיישב. -/
theorem book_pairs : ∀ r₁ ∈ bookRules, ∀ r₂ ∈ bookRules, PairOk r₁ r₂ :=
  bookRules_eq ▸ chunks_sound (by decide) all_chunks

/-- **ספר אהבה עקבי.** -/
theorem sefer_ahava_consistent : Consistent bookRules := consistent_of_pairs book_pairs

#print axioms sefer_ahava_consistent

end Ahava
