import Transfer

/-!
Only the three explicit finite lemmas below use native_decide.
Every other step, including the passage to arbitrary lengths, uses proof terms.
-/

namespace Grid

theorem finite5 :
    T 5 26 = translate 6 (T 5 21) ∧
    answer 5 6  = some ( 8,13) ∧
    answer 5 11 = some (14, 8) ∧
    answer 5 16 = some (20, 8) ∧
    answer 5 21 = some (26, 8) := by native_decide

theorem finite6 :
    T 6 29 = translate 10 (T 6 22) ∧
    answer 6 8  = some (12,2) ∧
    answer 6 15 = some (22,2) ∧
    answer 6 22 = some (32,2) := by native_decide

theorem finite7 :
    T 7 28 = translate 5 (T 7 25) ∧
    answer 7 4  = some ( 7,2) ∧
    answer 7 7  = some (12,2) ∧
    answer 7 10 = some (17,2) ∧
    answer 7 13 = some (22,2) ∧
    answer 7 16 = some (27,2) ∧
    answer 7 19 = some (32,2) ∧
    answer 7 22 = some (37,2) ∧
    answer 7 25 = some (42,2) := by native_decide

end Grid
