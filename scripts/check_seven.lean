module

import ClassicalNumberTheory.SevenCubesSweep
import ClassicalNumberTheory.SevenCubesBands
import ClassicalNumberTheory.SevenCubesDescent
import ClassicalNumberTheory.SevenCubesLift
import ClassicalNumberTheory.SevenCubesGapTable
import ClassicalNumberTheory.SevenCubesShiftTable
import ClassicalNumberTheory.SevenCubesTail
import ClassicalNumberTheory.SevenCubesWeighted
import ClassicalNumberTheory.SevenCubesOverlap
import ClassicalNumberTheory.SevenCubesUnequal
import ClassicalNumberTheory.SevenCubesProgressions
import ClassicalNumberTheory.SevenCubesDensity
import ClassicalNumberTheory.SevenCubesFourModuli
import ClassicalNumberTheory.SevenCubesManyModuli
import ClassicalNumberTheory.SevenCubesClusters
import ClassicalNumberTheory.SevenCubesAsymptotic
import ClassicalNumberTheory.SevenCubesShort
import ClassicalNumberTheory.SevenCubesEven
import ClassicalNumberTheory.SevenCubesMixedSweep

open ClassicalNumberTheory

-- Both sides of the last exception and the inclusive finite cutoff.
example : ¬ IsSumCubes 7 454 := by
  rw [isSumCubes_seven_iff_le_454 _ (by decide)]
  decide +kernel
example : IsSumCubes 7 455 := isSumCubes_seven_finite _ (by decide) (by decide)
example : IsSumCubes 7 11686266487504 := isSumCubes_seven_finite _ (by decide) (by decide)

-- A single number outside the original finite range, on the upper boundary of Lemma 2.1.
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

-- An actual sieve step above the first wide cutoff. In each of five translates,
-- 13501 residues have a window witness. The remaining gaps are explicit.
example : CubeStage 40892468475485 40959375979345 451695 1 451695
    [(13501,90338), (103840,180677), (194179,271016), (284518,361355), (374857,451694)] := by
  have first : CubeStage 40892468475485 40959375979345 451695 1 90339 [(13501,90338)] :=
    CubeStage.checkedLift (p := 1)
      (CubeStage.start _ _ _ _ 90339 (by decide)) (by decide) (by decide)
      (fun _ _ => .split 13500 (.window 90339) .keep) (by decide +kernel)
  exact CubeStage.checkedLift (p := 5) first (by decide) (by decide)
    (fun _ _ => .keep) (by decide +kernel)

-- Omitting a translate or using a nonperiodic window must fail.
example : CubePatch.keep.check 3 3 15 0 15 [(1,2)] 4 5 = false := by decide +kernel
example : (CubePatch.window 3).check 3 3 15 0 5 [] 0 0 = false := by decide +kernel

example : IsSumCubes 7 40892468612301 :=
  isSumCubes_seven_window_90339 (d := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide)
example : IsSumCubes 7 40892468515954 :=
  isSumCubes_seven_window_90339 (d := 27001) (by decide) (by decide) (by decide)
    (by decide) (by decide)

example : IsSumCubes 7 11686266487505 := isSumCubes_seven_wide _ (by decide) (by decide)
example : IsSumCubes 7 40892468475484 := isSumCubes_seven_wide _ (by decide) (by decide)

-- The greedy residual is just beyond the unrestricted six-cube interval
-- and divisible by 11. Moving one step back produces an admissible residue.
example : 89192930542073 = 44679^3 + 4128083234 ∧ 11 ∣ 4128083234 ∧
    89192930542073 = 44678^3 + 10116588321 ∧ ¬ 11 ∣ 10116588321 := by decide +kernel
example : IsSumCubes 7 89192930542073 :=
  ⟨44678, 10116588321, by decide, isSumCubes_six_away_eleven (by decide) (by decide) (by decide)⟩
example : IsSumCubes 7 40892468475485 := isSumCubes_seven_two_step _ (by decide) (by decide)
example : IsSumCubes 7 89198919315227 := isSumCubes_seven_two_step _ (by decide) (by decide)

-- A word packing the pair (2,1) adds 9. A negative shift must be discarded.
example : CubeTables.pairShifts 0 9 1 1 1026 0 = 1 := by decide +kernel
example : CubeTables.pairShifts 0 10 1 1 1026 0 = 0 := by decide +kernel
example : IsSumCubes 5 9000001 := isSumCubes_five_bands _ (by decide) (by decide)
example : IsSumCubes 5 90000000 := isSumCubes_five_bands _ (by decide) (by decide)
example : IsSumCubes 7 89198919315228 := isSumCubes_seven_bands _ (by decide) (by decide)
example : IsSumCubes 7 20005961234702904 := isSumCubes_seven_bands _ (by decide) (by decide)

-- Unchecked suffixes and invalid proposed windows must remain in the gaps.
example : CubeSweep.gaps 1 2 3 3 [(3,0,2)] 0 0 2 = [(0,2)] := by decide +kernel
example : CubeSweep.gaps 1 2 3 3 [(3,0,2)] 1 0 2 = [(0,2)] := by decide +kernel
example : CubeSweep.lifted 1 2 6 3 2 [(1,2)] [] 1 = [(1,2),(4,5)] := by decide +kernel

private theorem outsideSweep {t : ℕ}
    (h : (CubeSweep.firstGaps.any fun I => decide (I.1 ≤ t ∧ t ≤ I.2)) = false) :
    ¬ InCubeGaps CubeSweep.firstGaps t := by
  rintro ⟨I, hi, hl, hu⟩
  have h' : (CubeSweep.firstGaps.any fun I => decide (I.1 ≤ t ∧ t ≤ I.2)) = true :=
    List.any_eq_true.mpr ⟨I, hi, decide_eq_true ⟨hl, hu⟩⟩
  exact Bool.false_ne_true (h.symm.trans h')

-- Right endpoints of windows for the two different moduli.
example : IsSumCubes 7 20005961332526339 :=
  isSumCubes_seven_of_sweep (t := 100000) (b := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (outsideSweep (by decide +kernel))
example : IsSumCubes 7 20005961254356610 :=
  isSumCubes_seven_of_sweep (t := 876561) (b := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (outsideSweep (by decide +kernel))

-- The first root missed by the two-window scan still gives a representable target.
example : InCubeGaps CubeSweep.firstGaps 100001 := by
  have mem : (100001,739622) ∈ CubeSweep.firstGaps := by decide +kernel
  exact ⟨_, mem, by decide, by decide⟩
example : 20005961383474195 ≡ (2*100001)^3 [MOD 79139661] := by decide
example : IsSumCubes 7 20005961383474195 :=
  isSumCubes_seven_extended _ (by decide) (by decide)

-- Band join, inclusive endpoints, and the entire earlier scan interval.
example : IsSumCubes 5 90000001 := isSumCubes_five_extended _ (by decide) (by decide)
example : IsSumCubes 5 240000000 := isSumCubes_five_extended _ (by decide) (by decide)
example : IsSumCubes 6 709972288000 := isSumCubes_six_extended _ (by decide) (by decide)
example (n : ℕ) (lo : 20005961234702905 ≤ n) (hi : n ≤ 22478000000000000) :
    IsSumCubes 7 n := isSumCubes_seven_extended n (by omega) (by omega)
example : IsSumCubes 7 115128164368392424 :=
  isSumCubes_seven_extended _ (by decide) (by decide)
example : ¬ IsSumCubes 7 454 := by
  rw [isSumCubes_seven_iff_extended _ (by decide)]
  decide +kernel

-- A cube divisor must not be discarded when the quotient is exceptional.
example : ¬ IsSumCubes 7 15 := by
  rw [isSumCubes_seven_iff_le_454 _ (by decide)]
  decide +kernel
example : IsSumCubes 7 (2^3 * 15) :=
  isSumCubes_seven_exception_scale (d := 2) (by decide +kernel) (dvd_refl _) (by decide) (by decide)
example (k : ℕ) : IsSumCubes 7 ((83273*k)^3 * 454) :=
  isSumCubes_seven_exception_scale (d := 83273) (by decide +kernel)
    (dvd_mul_right _ _) (by decide) (by decide)
example : IsSumCubes 7 ((3*10^100)^3 * 239) :=
  isSumCubes_seven_exception_scale (d := 3) (by decide +kernel)
    (dvd_mul_right _ _) (by decide) (by decide)
example : 83273^3 * 454 ≤ 262167127748627784 ∧
    262167127748627784 < 83274^3 * 454 := by decide +kernel

-- All three possible even tail residues, at the inclusive upper root bound.
example : IsSumCubes 7 116296781004260042 :=
  isSumCubes_seven_even_band (m := 710007) (t := 163000) (by decide) (by decide)
    (by decide) (by decide) (by decide) (.inr (.inl ⟨by decide, by decide⟩))
    (by decide) (by decide)
example : IsSumCubes 7 116296091002840004 :=
  isSumCubes_seven_even_band (m := 710001) (t := 163000) (by decide) (by decide)
    (by decide) (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
example : IsSumCubes 7 116296091004260006 :=
  isSumCubes_seven_even_band (m := 710001) (t := 163000) (by decide) (by decide)
    (by decide) (by decide) (by decide) (.inr (.inr ⟨by decide, by decide⟩))
    (by decide) (by decide)
example : ¬ EvenCubeResidue 2 710001 ∧ ¬ EvenCubeResidue 6 710007 := by
  unfold EvenCubeResidue
  decide

-- One common scaled root yields both an odd final base (89) and an even one (326000).
private theorem mixedExample (h : SevenMixedAt 116296091002840004 116296091002840004
    328208612265 4 158448956167) : IsSumCubes 7 116296091002840004 :=
  SevenMixedAt.represent (n := 116296091002840004) (M := 328208612265)
    (t := 158448956167) (L := 116296091002840004) (U := 116296091002840004)
    h (by decide) (by decide) (by decide) (by decide) (by decide)

example : IsSumCubes 7 116296091002840004 :=
  mixedExample (.inl (.inl ⟨1386795, by decide, by decide, by decide, by decide⟩))
example : IsSumCubes 7 116296091002840004 :=
  mixedExample (.inr ⟨710001, by decide, by decide, .inl rfl, by decide, by decide⟩)

-- Inclusive endpoints of the three mixed windows beyond the previous cutoff.
private theorem mixedOutside {r t : ℕ}
    (ok : ((CubeSweep.mixedGaps r).any fun I => decide (I.1 ≤ t ∧ t ≤ I.2)) = false) :
    ¬ InCubeGaps (CubeSweep.mixedGaps r) t := by
  rintro ⟨I, hi, hl, hu⟩
  have yes : ((CubeSweep.mixedGaps r).any fun I => decide (I.1 ≤ t ∧ t ≤ I.2)) = true :=
    List.any_eq_true.mpr ⟨I, hi, decide_eq_true ⟨hl, hu⟩⟩
  exact Bool.false_ne_true (ok.symm.trans yes)
example : IsSumCubes 7 115128164765783722 :=
  isSumCubes_seven_of_mixed_scan (t := 146075) (by decide) (by decide) (by decide)
    (by decide) (by decide) (mixedOutside (by decide +kernel))
example : IsSumCubes 7 115128164648850756 :=
  isSumCubes_seven_of_mixed_scan (t := 173766) (by decide) (by decide) (by decide)
    (by decide) (by decide) (mixedOutside (by decide +kernel))
example : IsSumCubes 7 115128164771755662 :=
  isSumCubes_seven_of_mixed_scan (t := 173766) (by decide) (by decide) (by decide)
    (by decide) (by decide) (mixedOutside (by decide +kernel))
example : IsSumCubes 7 115128164393121778 :=
  isSumCubes_seven_of_mixed_scan (t := 653750) (by decide) (by decide) (by decide)
    (by decide) (by decide) (mixedOutside (by decide +kernel))
example : IsSumCubes 7 115128164811980484 :=
  isSumCubes_seven_of_mixed_scan (t := 841608) (by decide) (by decide) (by decide)
    (by decide) (by decide) (mixedOutside (by decide +kernel))

-- One step past the even window and the wrong residue class must both fail.
example : CubeSweep.mixedCheck 115128164368392425 124000000000000000 61452453
    2 0 146076 740391 = false := by decide +kernel
example : CubeSweep.mixedCheck 115128164368392425 124000000000000000 61452453
    6 0 146075 740391 = false := by decide +kernel

-- Both earlier scan ranges, including every surviving root and both parities.
example (n : ℕ) (lo : 115128164368392425 ≤ n) (hi : n ≤ 159000000000000000) :
    IsSumCubes 7 n := isSumCubes_seven_three_step n (by omega) (by omega)
example : IsSumCubes 5 240000001 := isSumCubes_five_303M _ (by decide) (by decide)
example : IsSumCubes 5 303000000 := isSumCubes_five_303M _ (by decide) (by decide)
example : IsSumCubes 7 262167127748627784 :=
  isSumCubes_seven_three_step _ (by decide) (by decide)

-- The first remainder is in the gap, the next is divisible by 23.
example : 262165898881426872 = 640017^3 + 1008726541959 ∧
    1008726541952 < 1008726541959 ∧ 1008726541959 < 1816413036043 ∧
    262165898881426872 = 640016^3 + 2237589902776 ∧ 23 ∣ 2237589902776 := by decide
example : IsSumCubes 7 262165898881426872 :=
  ⟨640015, 3466449423497, by decide,
    isSumCubes_six_away_twenty_three (by decide) (by decide) (by decide)⟩

-- Counting concerns distinct represented targets, even far beyond the finite cutoff.
example : ∃ S : Finset ℕ, 10^99 ≤ S.card ∧ ∀ n ∈ S, n < 10^100 ∧ IsSumCubes 7 n := by
  obtain ⟨S, count, hit⟩ := seven_prefix_count (10^100)
  exact ⟨S, by omega, hit⟩

-- An interval ending at 10^30 with length ten times its cube root.
example : ∃ S : Finset ℕ, 3*10^9 ≤ S.card ∧
    ∀ n ∈ S, 10^30-10^11 ≤ n ∧ n < 10^30 ∧ IsSumCubes 7 n := by
  obtain ⟨S, count, hit⟩ := seven_interval_count (10^30-10^11) (10^30) (10^10) (by decide)
  exact ⟨S, by norm_num at count; omega, hit⟩

-- Boundary of the block argument and the small-prefix case.
example : ∃ S : Finset ℕ, 857681 ≤ 10*S.card ∧
    ∀ n ∈ S, n < 857681 ∧ IsSumCubes 7 n := seven_prefix_count _
example : ∃ S : Finset ℕ, 2 ≤ S.card ∧ ∀ n ∈ S, n < 18 ∧ IsSumCubes 7 n := by
  obtain ⟨S, count, hit⟩ := seven_prefix_count 18
  exact ⟨S, by omega, hit⟩

-- The residue bound is strict. Wrapping any one modulus suffices.
example : ¬ FourModuli.hit 58 ∧ FourModuli.hit 641 ∧ FourModuli.hit 647 ∧
    FourModuli.hit 653 ∧ FourModuli.hit 659 := by decide +kernel
example : ∃ S : Finset ℕ, 31*10^98 ≤ S.card ∧ ∀ n ∈ S, n < 10^100 ∧ IsSumCubes 7 n := by
  obtain ⟨S, count, hit⟩ := seven_prefix_count_31 (10^100)
  exact ⟨S, by omega, hit⟩
example : ∃ B < 262167127748627785, ∃ S : Finset ℕ,
    31*(262167127748627785-B) ≤ 100*S.card ∧
    ∀ n ∈ S, B ≤ n ∧ n < 262167127748627785 ∧ IsSumCubes 7 n :=
  FourModuli.block _ (by decide)

-- Check the strict residue cutoff and both inclusive thresholds.
example : ManyModuli.misses ManyModuli.factors 3693 3693 ∧
    ¬ ManyModuli.misses ManyModuli.factors 3693 3692 := by decide +kernel
example : ∃ S : Finset ℕ, 99*456*10^369 ≤ S.card ∧
    ∀ n ∈ S, n < 456*10^371 ∧ IsSumCubes 7 n := by
  obtain ⟨S, count, hit⟩ := seven_prefix_count_99 (456*10^371) le_rfl
  exact ⟨S, by omega, hit⟩
example : ∃ S : Finset ℕ, 99*10^373 ≤ S.card ∧
    ∀ n ∈ S, 10^375 ≤ n ∧ n < 2*10^375 ∧ IsSumCubes 7 n := by
  obtain ⟨S, count, hit⟩ := seven_dyadic_count_99 (10^375) le_rfl
  exact ⟨S, by omega, hit⟩

-- Eight factors at the first halving threshold, with 719 just below 12*60.
section
private def sampleFactors := [641, 647, 653, 659, 677, 683, 701, 719]
private def sampleQ := [5, 11, 17, 23, 29, 41, 47].prod
private def sampleB := 360000000*sampleQ^3
private def sampleLength := 6*(sampleFactors.prod*sampleQ)

example : ∃ S : Finset ℕ, 2*(sampleLength-S.card) ≤ sampleLength ∧
    ∀ n ∈ S, sampleB ≤ n ∧ n < sampleB+sampleLength ∧ IsSumCubes 7 n := by
  have hc : ClassProd (sampleFactors.prod*sampleQ) := by
    rw [show sampleFactors.prod*sampleQ =
      [641,647,653,659,677,683,701,719,5,11,17,23,29,41,47].prod by decide +kernel]
    exact classProd_of_list _ (by decide +kernel) (by decide +kernel)
  exact ManyModuli.count_halving sampleFactors 60 sampleB 1 hc (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)
end

-- The cutoff and run length are independent. Check both ends of a run
-- beyond the range of the finite classification.
example : ∃ B > 10^100, IsSumCubes 7 B ∧ IsSumCubes 7 (B+999999) := by
  obtain ⟨B,gt,run⟩ := seven_consecutive 1000000 (10^100)
  exact ⟨B,gt,by simpa using run 0 (by decide),run 999999 (by decide)⟩

example : ∃ B > 0, ∀ i < 0, IsSumCubes 7 (B+i) := seven_consecutive 0 0

-- Exact exception membership respects the open right endpoint.
example : 454 ∉ sevenMissing 454 ∧ 454 ∈ sevenMissing 455 ∧ 455 ∉ sevenMissing 456 := by
  have miss : ¬ IsSumCubes 7 454 := by
    rw [isSumCubes_seven_iff_le_454 _ (by decide)]
    decide +kernel
  have hit : IsSumCubes 7 455 := isSumCubes_seven_finite _ (by decide) (by decide)
  simp [mem_sevenMissing, miss, hit]

example : ∃ T, ∀ N ≥ T, 1000000*(sevenMissing N).card < N := seven_density_one 1000000

-- In every sufficiently large dyadic interval, fewer than one in a million fail.
example : ∃ T, ∀ N ≥ T, ∀ E : Finset ℕ,
    (∀ n ∈ E, N ≤ n ∧ n < 2*N ∧ ¬ IsSumCubes 7 n) → 1000000*E.card < N := by
  obtain ⟨T,h⟩ := seven_interval_density_one 1000000 1
  refine ⟨T,?_⟩
  intro N hn E he
  apply h N hn N (by omega) E
  simpa only [two_mul] using he

-- Strict endpoints for a run of length 100 between consecutive squares.
example : ∃ T, ∀ n ≥ T, ∃ b > n^2, b+99 < (n+1)^2 ∧
    IsSumCubes 7 b ∧ IsSumCubes 7 (b+99) := by
  obtain ⟨T,h⟩ := seven_runs_between_squares 100
  refine ⟨T,?_⟩
  intro n hn
  obtain ⟨b,lo,hi,run⟩ := h n hn
  exact ⟨b,lo,by omega,by simpa using run 0 (by decide),run 99 (by decide)⟩

-- Allow the final offset to be exactly half the interval length.
example : ∃ C > 0, ∀ B L : ℕ, 0 < L → C*(B+L) ≤ L^3 →
    ∃ S : Finset ℕ, L < 4*S.card ∧ ∀ n ∈ S, B ≤ n ∧ n < B+L ∧
      ∀ i ∈ ({0,L/2} : Finset ℕ), n+i < B+L ∧ IsSumCubes 7 (n+i) := by
  obtain ⟨C,pos,h⟩ := seven_short_patterns 2
  refine ⟨C,pos,?_⟩
  intro B L hl size
  apply h B L hl size
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    intro i hi
    omega

-- A surviving congruence class requires a separate Watson check.
example : IsSumCubes 7 262168576769284612 := isSumCubes_seven_lift _ (by decide) (by decide)
example : IsSumCubes 7 262178407906592692 := isSumCubes_seven_lift _ (by decide) le_rfl
example : IsSumCubes 7 (118588^3 * 454) :=
  isSumCubes_seven_exception_divisor (by decide) (dvd_refl _) (by decide) le_rfl
example : 118588^3*454 ≤ 757150426779000000 ∧ 757150426779000000 < 118589^3*454 :=
  by decide +kernel
example : IsSumCubes 7 361034325356582272 := by
  by_contra bad
  exact (by decide : ¬ 276971 ∣ 361034325356582272)
    (seven_missing_multiple (by decide) le_rfl bad)

-- One row with one surviving candidate. Reject missing and corrupted witnesses.
example : SevenGap.row 640323 0x6fb039a3733a4bedbc638dcc9 = true := by decide +kernel
example : SevenGap.row 640323 262544529427061961 = false := by decide +kernel
example : SevenGap.row 640323 0x6fb039a3723a4bedbc638dcc9 = false := by decide +kernel
example : SevenGap.check 640325 640323 [0x6fb039a3733a4bedbc638dcc9] = false := by decide +kernel
example : SevenGap.scan 261967203959 0 0 0 = true := by decide +kernel
example : SevenGap.scan 261967203960 0 0 0 = false := by decide +kernel
example : IsSumCubes 7 262178407906592693 := seven_gap_table _ (by decide) (by decide)
example : IsSumCubes 7 270001996387997108 := isSumCubes_seven_gap _ (by decide) (by decide)

-- A two-witness row must fail if its second witness is truncated.
example : SevenGap.row 662409 0x12db033589edfc6b9a397408a0d482d9e3c1 = true := by decide +kernel
example : SevenGap.row 662409 (0x12db033589edfc6b9a397408a0d482d9e3c1 % 2^101) = false :=
  by decide +kernel
example : IsSumCubes 7 310140258093615028 := isSumCubes_seven_gap _ (by decide) (by decide)

-- Check both endpoints of the sliding sieve independently of the table.
example : IsSumCubes 7 261380694067733991 := by
  by_contra bad
  exact (by decide : ¬ 669992849 ∣ 261380694067733991)
    (seven_sliding_multiple le_rfl (by decide) bad)
example : IsSumCubes 7 310994248459559808 := by
  by_contra bad
  exact (by decide : ¬ 669992849 ∣ 310994248459559808)
    (seven_sliding_multiple (by decide) le_rfl bad)

-- The first new row uses the 53 progression. Both endpoints are included.
example : IsSumCubes 7 310140258093615029 := seven_gap_table _ (by decide) (by decide)
example : IsSumCubes 7 349544467316427764 := isSumCubes_seven_gap _ (by decide) (by decide)
example : SevenGap.outerRow 676890 0x14bc78c6fa73999c62ff44dd792fa2860ca = true :=
  by decide +kernel
example : SevenGap.outerRow 698650
    0x4940e30d481429f19b2c13d838c592b91efc62ff4bb8e6885f7e1d1 = true := by decide +kernel
example : SevenGap.outerRow 698650
    (0x4940e30d481429f19b2c13d838c592b91efc62ff4bb8e6885f7e1d1 % 2^183) = false :=
  by decide +kernel

-- Packed rows are consumed from low to high. Reject trailing or missing data.
example : SevenGap.packed SevenGap.outerRow (2^144) 1 676890
    0x14bc78c6fa73999c62ff44dd792fa2860ca = true := by decide +kernel
example : SevenGap.packed SevenGap.outerRow (2^144) 1 676890
    (2^144 + 0x14bc78c6fa73999c62ff44dd792fa2860ca) = false := by decide +kernel
example : SevenGap.packed SevenGap.outerRow (2^144) 2 676890
    0x14bc78c6fa73999c62ff44dd792fa2860ca = false := by decide +kernel

-- First target beyond the 17 window, and both sides of the 89 threshold.
example : IsSumCubes 7 349544467316427765 := seven_gap_table _ (by decide) (by decide)
example : IsSumCubes 7 350356403708775949 := seven_gap_table _ (by decide) (by decide)
example : IsSumCubes 7 350356403708775950 := seven_gap_table _ (by decide) (by decide)
example : IsSumCubes 7 370146232001290740 := isSumCubes_seven_gap _ (by decide) (by decide)
example : IsSumCubes 7 370146232001290741 := isSumCubes_seven_gap _ (by decide) (by decide)
example : IsSumCubes 7 406045955126290740 := isSumCubes_seven_gap _ (by decide) le_rfl

-- A preceding point alone cannot cover a nonempty gap. The first row of
-- the six-prime scan is outside the range of the previous four-witness test.
example : SevenGap.transition 704422 349545167865785992 = false := by decide +kernel
example : SevenGap.sixPrime 704967 0x8eb93dc3554dcb77bea0ad93d = true := by decide +kernel
example : SevenGap.sixPrime 704967 350356613863495997 = false := by decide +kernel
example : SevenGap.outerRow 704967 0x8eb93dc3554dcb77bea0ad93d = false := by decide +kernel
example : SevenGap.sixPrime 717997 0x5810fdc25952304dd767304ad = true := by decide +kernel

-- The second witness is necessary in this row.
example : SevenGap.sixPrime 740117
    0x11ad1bd5c1231eefeacb35a0562852ec0147 = true := by decide +kernel
example : SevenGap.sixPrime 740117
    (0x11ad1bd5c1231eefeacb35a0562852ec0147 % 2^101) = false := by decide +kernel

-- Starting just beyond the 59 bound, check witness consumption and rejection.
example : SevenScaled.scan 454 1 118589 0x207fee890b9 = true := by decide +kernel
example : SevenScaled.scan 454 1 118589 0 = false := by decide +kernel
example : SevenScaled.scan 454 1 118590 0 = true := by decide +kernel
example : SevenScaled.scan 454 1 118590 1 = false := by decide +kernel
example : IsSumCubes 7 (118589^3 * 454) := SevenScaled.gap (by decide) (by decide) (by decide)
example : IsSumCubes 7 (142708^3 * 454) :=
  isSumCubes_seven_scaled (by decide) (by decide) (by decide)
example : 1319475050511000000 < 142709^3 * 454 := by decide +kernel
example (b : ℕ) : IsSumCubes 7 ((142708*b)^3 * 454) :=
  isSumCubes_seven_scaled_divisor (by decide) (dvd_mul_right 142708 b) (by decide) le_rfl

-- The unequal-centre criterion can work when no Watson window exists.
example : ¬ HasSevenWindow 26 := by
  rintro ⟨m,t,parity,res,h,lo,_⟩
  have small : t < 3 := by
    by_contra! h3
    have := Nat.pow_le_pow_left h3 3
    omega
  have hd : 3 ∣ m := by omega
  have r := h.of_dvd hd
  interval_cases t <;> first | exact parity (by decide) | exact (by decide : ¬ 26 ≡ 1^3 [MOD 3]) r
example : IsSumCubes 7 26 :=
  isSumCubes_seven_weighted_window (A := 1) (d := 20) (t := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : IsSumCubes 7 (7^3 + 78*1000001^3) :=
  isSumCubes_seven_weighted_window (A := 1000001) (d := 72) (t := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
example : ¬ WeightedForm 20 56 := by
  rintro (⟨_,bad⟩ | ⟨h,_⟩)
  · exact bad ⟨1,0,rfl⟩
  · omega
example : WeightedForm 72 56 := by
  rcases weightedForm_cases 56 with h | h
  · rcases h with ⟨_,bad⟩ | ⟨eq,_⟩
    · exact False.elim (bad ⟨1,0,rfl⟩)
    · omega
  exact h

-- For B = 4 and t = 22, both quotients are even in each test.
-- At 139240 the 72 form fails (k = 58), at 138664 the 20 form fails (l = 94).
example : ¬ WeightedForm 72 58 := by
  rintro (⟨h,_⟩ | ⟨_,bad⟩)
  · omega
  · exact bad ⟨0,3,rfl⟩
example : ¬ WeightedForm 20 94 := by
  rintro (⟨_,bad⟩ | ⟨h,_⟩)
  · exact bad ⟨0,5,rfl⟩
  · omega
example : IsSumCubes 7 139240 :=
  isSumCubes_seven_overlap_band (B := 4) (t := 22) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
example : IsSumCubes 7 138664 :=
  isSumCubes_seven_overlap_band (B := 4) (t := 22) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

-- Test the opposite endpoint of the root interval beyond the finite cutoff.
example : IsSumCubes 7 140800000000004000000 := by
  apply isSumCubes_seven_overlap_band (B := 400000) (t := 2300000) <;> decide +kernel

-- Neither member of this consecutive pair can use the 18B congruence.
example (B t : ℕ) : ¬ t^3 ≡ 2817992391406848197945264 [MOD 18*B] ∧
    ¬ t^3 ≡ 2817992391406848197945265 [MOD 18*B] := by
  constructor <;> intro h <;> have := seven_overlap_mod_nine h <;> norm_num at this
example : IsSumCubes 7 2817992391406848197945264 ∧ IsSumCubes 7 2817992391406848197945265 :=
  seven_unequal_neighbors (B := 9999991) (n := 2817992391406848197945264)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : IsSumCubes 7 2817992391406848137969707 :=
  isSumCubes_seven_unequal_band (B := 9999991) (i := 29)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- Arbitrary steps, including one sharing every prime factor of 30.
example : ∃ i : ℕ, i^3 < 10*(2818*300001^3) ∧
    IsSumCubes 7 (2818*300001^3 + 30*i) :=
  seven_progression_hit (by decide) (by decide)
example : ∃ a, 10^27 ≤ a ∧ (a-10^27)^3 < 10*10^27*97^3 ∧
    a ≡ 96 [MOD 97] ∧ IsSumCubes 7 a :=
  seven_short_residue (by decide) (by decide) _
example : ∃ a, 406045955126290740 ≤ a ∧ (a-406045955126290740)^3 < 10*406045955126290740 ∧
    IsSumCubes 7 a ∧ IsSumCubes 7 (a+1) := seven_nearby_pair (by decide)
example : ∃ a, 49 < a ∧ a+1 < 64 ∧ IsSumCubes 7 a ∧ IsSumCubes 7 (a+1) :=
  seven_pair_between_squares (n := 7) (by decide)
example : ∃ a, 484 < a ∧ a+1 < 529 ∧ IsSumCubes 7 a ∧ IsSumCubes 7 (a+1) :=
  seven_pair_between_squares (n := 22) (by decide)

-- Both ends of the extension and the two changes of divisor.
example : IsSumCubes 7 406045955126290741 := seven_shift_table _ (by decide) (by decide)
example : IsSumCubes 7 465484375001290740 := isSumCubes_seven_shift_table _ (by decide) (by decide)
example : SevenGap.before59 750797 0x5df8ce0c1f3cd84 = true := by decide +kernel
example : SevenGap.between59 750798 0x9800ff97555df9b0c2f4ee33f = true := by decide +kernel
example : SevenGap.between59 761997 0xe6d6ffa0d3623e5d8c9a9b9b9 = true := by decide +kernel
example : SevenGap.after59 761998 0x623e554298d942d = true := by decide +kernel
-- The preceding point can lie below the seventh cube. Reject corruption
-- of that point and truncation of the second witness.
example : SevenGap.before59 740498 0x5a28e6914d76bdc = true := by decide +kernel
example : SevenGap.before59 740498 0x5a28e6914d76bdd = false := by decide +kernel
example : SevenGap.between59 750800
    0x63a97f32be95329f98ab5df9dbdc6b49d14 = true := by decide +kernel
example : SevenGap.between59 750800
    (0x63a97f32be95329f98ab5df9dbdc6b49d14 % 2^101) = false := by decide +kernel

-- The extended five-cube table and the first and last new seventh bases.
example : IsSumCubes 5 303000001 := isSumCubes_five_345M _ (by decide) (by decide)
example : IsSumCubes 5 345000000 := isSumCubes_five_345M _ (by decide) le_rfl
example : IsSumCubes 7 465484375001290741 := seven_shift_table _ (by decide) (by decide)
example : IsSumCubes 7 575930368001290740 := isSumCubes_seven_shift_table _ (by decide) le_rfl
example : SevenGap.row345 774998 0 = true := by decide +kernel
example : SevenGap.row345 831997 0 = true := by decide +kernel
example : SevenGap.row345 775008 0x10b8eff96a1 = true := by decide +kernel
example : SevenGap.row345 775008 0 = false := by decide +kernel
example : SevenGap.row345 775008 0x10b8eff96a2 = false := by decide +kernel
