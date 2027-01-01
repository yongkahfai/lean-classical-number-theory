module

public import ClassicalNumberTheory.EightCubesTable

/-!
# Seven cubes on a finite interval

The reversed bitset for 454 checks every candidate exception in both directions.
The six-cube table through 50000 bridges the two intervals in the eight-cube proof.
All summands are cubes of natural numbers, including zero.
-/

@[expose] public section

namespace ClassicalNumberTheory
open CubeTables

/-- Exceptions to seven-cube representation through 454. -/
def sevenCubeExceptions : Finset ℕ :=
  {15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454}

theorem sevenCubeExceptions_card : sevenCubeExceptions.card = 17 := by
  decide +kernel

private theorem small_table : ∀ i : Fin 455,
    (lev 454 7 7).testBit (454 - i.val) = true ↔ i.val ∉ sevenCubeExceptions := by
  decide +kernel

theorem isSumCubes_seven_iff_le_454 (n : ℕ) (hn : n ≤ 454) :
    IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions := by
  change IsSumCubes 7 n ↔ (⟨n, by omega⟩ : Fin 455).val ∉ sevenCubeExceptions
  rw [← small_table]
  constructor
  · exact lev_complete 454 7 (by norm_num) 7 n hn
  · intro h
    have hs := (lev_sound 454 7 7 (454 - n) h).2
    rwa [show 454 - (454 - n) = n by omega] at hs

private theorem six_to_50000 : ∀ n, 8043 ≤ n → n ≤ 50000 → IsSumCubes 6 n := by
  have t : allOnes (lev 50000 36 6) (50000 - 50000) (50000 + 1 - 8043) = true := by
    decide +kernel
  exact isSumCubes_of_allOnes (by norm_num) t

/-- The six-cube ascent reaches 1693032, overlapping the upper interval
beginning at 1290741. Two ascents from the five-cube table finish the proof. -/
theorem isSumCubes_seven_finite
    (n : ℕ) (lo : 455 ≤ n) (hi : n ≤ 11686266487504) : IsSumCubes 7 n := by
  by_cases small : n ≤ 8042
  · exact isSumCubes_seven_455_8042 n lo small
  by_cases mid : n ≤ 1290740
  · have h := IsSumCubes.ascent_of_le (c := 118) six_to_50000 (by norm_num)
    exact h n (by omega) (le_trans mid (by norm_num))
  have h6 := IsSumCubes.ascent_of_le (c := 1155) isSumCubes_five_1290741_5290741 (by norm_num)
  have h7 := IsSumCubes.ascent_of_le (c := 22692) h6 (by norm_num)
  exact h7 n (by omega) (le_trans hi (by norm_num))

/-- Exact classification up to the finite cutoff, inclusive. -/
theorem isSumCubes_seven_iff_of_le (n : ℕ) (hn : n ≤ 11686266487504) :
    IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions := by
  by_cases h : n ≤ 454
  · exact isSumCubes_seven_iff_le_454 n h
  · refine iff_of_true (isSumCubes_seven_finite n (by omega) hn) ?_
    simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton]
    omega

end ClassicalNumberTheory
