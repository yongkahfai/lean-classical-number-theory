module

public import ClassicalNumberTheory.SevenCubesTable

/-!
# A wider seven-cube interval

Only soundness is needed for a positive five-cube table. Restricting the
bases to 0 through 164 keeps the kernel computation smaller than using
every cube below the upper endpoint. A zero bit would not prove exclusion.
Retain the earlier intermediate bounds by restricting the larger table.
-/

@[expose] public section

namespace ClassicalNumberTheory
open CubeTables

private theorem five_window :
    allOnes (lev 9000000 164 5) (9000000 - 9000000) (9000000 + 1 - 1290741) = true := by
  decide +kernel

theorem isSumCubes_five_1290741_9000000 :
    ∀ n, 1290741 ≤ n → n ≤ 9000000 → IsSumCubes 5 n :=
  isSumCubes_of_allOnes (by norm_num) five_window

theorem isSumCubes_five_1290741_8280057 :
    ∀ n, 1290741 ≤ n → n ≤ 8280057 → IsSumCubes 5 n :=
  fun n lo hi => isSumCubes_five_1290741_9000000 n lo (by omega)

theorem isSumCubes_six_1290741_3561839633 :
    ∀ n, 1290741 ≤ n → n ≤ 3561839633 → IsSumCubes 6 n :=
  IsSumCubes.ascent_of_le (c := 1526) isSumCubes_five_1290741_8280057 (by norm_num)

theorem isSumCubes_seven_wide (n : ℕ) (lo : 455 ≤ n) (hi : n ≤ 40892468475484) :
    IsSumCubes 7 n := by
  by_cases small : n ≤ 11686266487504
  · exact isSumCubes_seven_finite n lo small
  exact IsSumCubes.ascent_of_le (c := 34451) isSumCubes_six_1290741_3561839633
    (by norm_num) n (by omega) hi

/-- The same 17 exceptions, now through 40892468475484 inclusive. -/
theorem isSumCubes_seven_iff_wide (n : ℕ) (hi : n ≤ 40892468475484) :
    IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions := by
  by_cases h : n ≤ 454
  · exact isSumCubes_seven_iff_le_454 n h
  · refine iff_of_true (isSumCubes_seven_wide n (by omega) hi) ?_
    simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton]
    omega

end ClassicalNumberTheory
