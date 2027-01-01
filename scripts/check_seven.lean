module

import ClassicalNumberTheory.SevenCubesCoverage
import ClassicalNumberTheory.SevenCubesTable

open ClassicalNumberTheory

-- Both sides of the last exception and the inclusive finite cutoff.
example : ¬ IsSumCubes 7 454 := by
  rw [isSumCubes_seven_iff_le_454 _ (by decide)]
  decide +kernel
example : IsSumCubes 7 455 := isSumCubes_seven_finite _ (by decide) (by decide)
example : IsSumCubes 7 11686266487504 := isSumCubes_seven_finite _ (by decide) (by decide)

-- A single number outside the finite range, on the upper boundary of Lemma 2.1.
example : IsSumCubes 7 12001800120003 :=
  isSumCubes_seven_of_root (m := 60003) (t := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide)

-- The target here shares both prime factors with the common modulus.
example : ∃! t : ℕ, t < 15 ∧ 30 ≡ 8*t^3 [MOD 15] := by
  apply existsUnique_siksek_root
  · decide +kernel
  · intro p hp hd
    rcases hp.dvd_mul.mp (show p ∣ 3*5 from hd) with h | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h]
      decide

-- A genuine split, a wrapped window that looks valid at both endpoints,
-- a strict radius equality and a split with an empty right child.
example : (SiksekCert.split 0 (.near 0 1) (.window 15)).check 170 190 1005 0 0 2 = true := by
  decide +kernel
example : (SiksekCert.window 15).check 170 190 1005 0 1 16 = false := by decide +kernel
example : (SiksekCert.near 0 1).check 1 8 16 0 0 1 = false := by decide +kernel
example : (SiksekCert.split 1 (.near 0 1) (.near 0 1)).check 1 8 17 0 0 1 = false := by
  decide +kernel

-- The same large construction for an even target with final cube 1.
example : IsSumCubes 7 12001800120004 :=
  isSumCubes_seven_of_opposite_cube (m := 60003) (t := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide)

-- End-to-end period checks exercise both offsets and both sides of a rational center.
example : IsSumCubes 7 1 := by
  let c := SiksekCert.split 0 (.near 0 1) (.near 1 1)
  have hc : c.check 0 1 3 0 0 2 = true := by decide +kernel
  apply isSumCubes_seven_of_offset_cover (by decide +kernel) _ (c.cover hc)
    (by decide) (by decide) (by decide)
  exact fun p hp hd => .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)

example : IsSumCubes 7 0 := by
  let c := SiksekCert.split 0 (.near 0 1) (.split 1 (.near 1 1) (.near 2 1))
  have hc : c.check 0 1 3 1 0 2 = true := by decide +kernel
  apply isSumCubes_seven_of_offset_cover (by decide +kernel) _ (c.cover hc)
    (by decide) (by decide) (by decide)
  exact fun p hp hd => .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)

example (n : ℕ) (h : n ≤ 1) : IsSumCubes 7 n := by
  apply isSumCubes_seven_of_certificates (M := 3) (L := 0) (U := 1)
    (by decide +kernel) _
    (.split 0 (.near 0 1) (.near 1 1))
    (.split 0 (.near 0 1) (.split 1 (.near 1 1) (.near 2 1)))
    (by decide +kernel) (by decide +kernel) (Nat.zero_le _) h
  exact fun p hp hd => .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)

-- An actual sieve step above the finite cutoff. In each of five translates,
-- 8801 residues have a window witness. The remaining gaps are explicit.
example : CubeStage 11686266487505 12037839703891 300315 1 300315
    [(8801,60062), (68864,120125), (128927,180188), (188990,240251), (249053,300314)] := by
  have first : CubeStage 11686266487505 12037839703891 300315 1 60063 [(8801,60062)] :=
    CubeStage.checkedLift (p := 1)
      (CubeStage.start _ _ _ _ 60063 (by decide)) (by decide) (by decide)
      (fun _ _ => .split 8800 (.window 60063) .keep) (by decide +kernel)
  exact CubeStage.checkedLift (p := 5) first (by decide) (by decide)
    (fun _ _ => .keep) (by decide +kernel)

-- Omitting a translate or using a nonperiodic window must fail.
example : CubePatch.keep.check 3 3 15 0 15 [(1,2)] 4 5 = false := by decide +kernel
example : (CubePatch.window 3).check 3 3 15 0 5 [] 0 0 = false := by decide +kernel

example : IsSumCubes 7 11686266489219 :=
  isSumCubes_seven_window_60063 (d := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide)
example : IsSumCubes 7 11686266606846 :=
  isSumCubes_seven_window_60063 (d := 17601) (by decide) (by decide) (by decide)
    (by decide) (by decide)
