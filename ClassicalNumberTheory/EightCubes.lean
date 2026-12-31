module

public import ClassicalNumberTheory.EightCubesTable
public import ClassicalNumberTheory.EightCubesLarge

/-!
# Dickson's eight-cube theorem

Every natural number except `23` and `239` is a sum of eight cubes of natural numbers
(Dickson, 1939).

- `isSumCubes_eight_1290741_B`: three cube ascents `5 → 6 → 7 → 8` from the five-cube table on
  `[1290741, 5290741]` (with `c = 1155, 22692, 1973682`) reach
  `7688333280186658072 ≥ 12 · 83 ^ 3 · 101 ^ 6`.
- `isSumCubes_eight_8043_230353655`: two ascents `6 → 7 → 8` from the six-cube table on
  `[8043, 40000]` (with `c = 103, 612`).
- `isSumCubes_eight`, `dickson_eight_cubes`, `dickson_eight_cubes_iff`: together with the
  tables below `8043` and `eight_cubes_of_ge_B`.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- Eight cubes on `[1290741, 7688333280186658072]`, which reaches past
`12 · 83 ^ 3 · 101 ^ 6 = 7283561068220327844`. -/
theorem isSumCubes_eight_1290741_B :
    ∀ n, 1290741 ≤ n → n ≤ 7688333280186658072 → IsSumCubes 8 n := by
  have h6 := IsSumCubes.ascent_of_le (c := 1155) isSumCubes_five_1290741_5290741 (by norm_num)
  have h7 := IsSumCubes.ascent_of_le (c := 22692) h6 (by norm_num)
  have h8 := IsSumCubes.ascent_of_le (c := 1973682) h7 (by norm_num)
  intro n h1 h2
  exact h8 n h1 (le_trans h2 (by norm_num))

/-- Eight cubes on `[8043, 230353655]`. -/
theorem isSumCubes_eight_8043_230353655 :
    ∀ n, 8043 ≤ n → n ≤ 230353655 → IsSumCubes 8 n := by
  have h7 := IsSumCubes.ascent_of_le (c := 103) isSumCubes_six_8043_40000 (by norm_num)
  have h8 := IsSumCubes.ascent_of_le (c := 612) h7 (by norm_num)
  intro n h1 h2
  exact h8 n h1 (le_trans h2 (by norm_num))

/-- Every natural number other than `23` and `239` is a sum of eight cubes. -/
theorem isSumCubes_eight (n : ℕ) (h23 : n ≠ 23) (h239 : n ≠ 239) : IsSumCubes 8 n := by
  by_cases h1 : n ≤ 454
  · exact isSumCubes_eight_le_454 n h1 h23 h239
  by_cases h2 : n ≤ 8042
  · exact (isSumCubes_seven_455_8042 n (by omega) h2).mono (by norm_num)
  by_cases h3 : n ≤ 230353655
  · exact isSumCubes_eight_8043_230353655 n (by omega) h3
  by_cases h4 : n ≤ 7688333280186658072
  · exact isSumCubes_eight_1290741_B n (by omega) h4
  · exact eight_cubes_of_ge_B n (by omega)

/-- **Dickson's eight-cube theorem** (1939). Every natural number other than `23` and `239` is
a sum of eight cubes of natural numbers. -/
theorem dickson_eight_cubes (n : ℕ) (h23 : n ≠ 23) (h239 : n ≠ 239) :
    ∃ a b c d e f g h : ℕ,
      n = a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 + e ^ 3 + f ^ 3 + g ^ 3 + h ^ 3 :=
  (isSumCubes_eight_iff n).1 (isSumCubes_eight n h23 h239)

/-- A natural number is a sum of eight cubes exactly when it is neither `23` nor `239`. -/
theorem dickson_eight_cubes_iff (n : ℕ) : IsSumCubes 8 n ↔ n ≠ 23 ∧ n ≠ 239 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact not_isSumCubes_eight_23 h
    · rintro rfl
      exact not_isSumCubes_eight_239 h
  · rintro ⟨h1, h2⟩
    exact isSumCubes_eight n h1 h2

end ClassicalNumberTheory
