module

public import ClassicalNumberTheory.SevenCubesDescent
public import ClassicalNumberTheory.SevenCubesRoot
public import ClassicalNumberTheory.EightCubesFill

/-!
# Counting representable integers without a cutoff

At the end of a long prefix [0,N), take a block of length 6Q with Q
a product of distinct primes congruent to 5 modulo 6. Every small d
specifies one target congruent to d³ + 3Q modulo 6Q. These targets are
distinct and Watson's identity applies to each. Peel off whole blocks
and use the verified finite classification for the final short prefix.
-/

@[expose] public section

namespace ClassicalNumberTheory

theorem ClassProd.siksek_modulus {Q : ℕ} (hq : ClassProd Q) :
    Squarefree (3*Q) ∧ ∀ p : ℕ, p.Prime → p ∣ 3*Q → p = 3 ∨ p%6 = 5 := by
  induction hq with
  | one =>
    rw [mul_one]
    exact ⟨(Nat.prime_iff.mp Nat.prime_three).squarefree, fun _ hp hd =>
      .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)⟩
  | @mul p q hp nd _ ih =>
    have cop : p.Coprime (3*q) := by
      apply hp.1.coprime_iff_not_dvd.mpr
      rw [hp.1.dvd_mul, Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three]
      have := hp.2
      omega
    rw [show 3*(p*q) = p*(3*q) by ring]
    refine ⟨(Nat.squarefree_mul cop).mpr ⟨(Nat.prime_iff.mp hp.1).squarefree, ih.1⟩, ?_⟩
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp.1).mp h]
      exact .inr hp.2
    exact ih.2 r hr h

/-- The unique representative of d³ + 3Q in a block starting at B. -/
def sevenBlockTarget (B Q d : ℕ) : ℕ :=
  B + (d^3 + 3*Q + 6*Q - B%(6*Q)) % (6*Q)

theorem sevenBlockTarget_mod {B Q d : ℕ} (hq : ClassProd Q) :
    sevenBlockTarget B Q d ≡ d^3 + 3*Q [MOD 6*Q] := by
  have less := Nat.mod_lt B (show 0 < 6*Q by have := hq.pos; omega)
  unfold sevenBlockTarget
  refine ((Nat.mod_modEq _ _).add_left B).trans ?_
  refine ((Nat.mod_modEq B (6*Q)).symm.add_right _).trans ?_
  rw [Nat.add_sub_of_le (by omega)]
  simp [Nat.ModEq]

theorem sevenBlockTarget_cube {B Q d : ℕ} (hq : ClassProd Q) :
    sevenBlockTarget B Q d ≡ d^3 [MOD 3*Q] := by
  refine ((sevenBlockTarget_mod hq).of_dvd (show 3*Q ∣ 6*Q from ⟨2, by ring⟩)).trans ?_
  simp [Nat.ModEq]

theorem sevenBlockTarget_injective {B Q : ℕ} (hq : ClassProd Q) :
    Set.InjOn (sevenBlockTarget B Q) ↑(Finset.range (3*Q/5+1)) := by
  intro d hd e he eq
  have hd' := Finset.mem_range.mp hd
  have he' := Finset.mem_range.mp he
  have pos := hq.pos
  have h : d^3 ≡ e^3 [MOD 3*Q] := by
    have h1 := sevenBlockTarget_cube (B := B) (d := d) hq
    rw [eq] at h1
    exact h1.symm.trans (sevenBlockTarget_cube hq)
  obtain ⟨sf, primes⟩ := hq.siksek_modulus
  exact (existsUnique_siksek_root sf primes (8*d^3)).unique
    ⟨by omega, Nat.ModEq.refl _⟩ ⟨by omega, h.mul_left 8⟩

private theorem target_rep {B Q d x : ℕ} (hq : ClassProd Q)
    (hx : 83 ≤ x) (size : 20*Q ≤ 23*x) (hd : 5*d ≤ 3*Q)
    (low : 3*x^3 ≤ 2*(B+6*Q)) (high : 2*(B+6*Q) ≤ 3*Q^3) :
    B ≤ sevenBlockTarget B Q d ∧ sevenBlockTarget B Q d < B+6*Q ∧
    IsSumCubes 7 (sevenBlockTarget B Q d) := by
  have hr := hq.mod_six
  have interval : B ≤ sevenBlockTarget B Q d ∧ sevenBlockTarget B Q d < B+6*Q := by
    unfold sevenBlockTarget
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) _⟩
  refine ⟨interval.1, interval.2, isSumCubes_seven_of_opposite_cube ?_ (by omega)
    (sevenBlockTarget_cube hq) ?_ ?_⟩
  · have eq := (sevenBlockTarget_mod (B := B) (d := d) hq).of_dvd (show 2 ∣ 6*Q from ⟨3*Q, by ring⟩)
    unfold Nat.ModEq at eq
    omega
  · have h1 := Nat.pow_le_pow_left hd 3
    have h2 := Nat.pow_le_pow_left size 3
    have h3 : 83^2*x ≤ x^3 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx 2)
    simp only [mul_pow] at h1 h2 ⊢
    omega
  · rw [mul_pow]
    omega

/-- Every prefix of length at least 857681 ends in a block of length
6Q containing strictly more than one tenth representable integers. -/
theorem seven_dense_block (N : ℕ) (hn : 857681 ≤ N) :
    ∃ Q : ℕ, ClassProd Q ∧ 6*Q ≤ N ∧ 3*(20*Q)^3 ≤ 2*23^3*N ∧
      ∃ S : Finset ℕ, 6*Q < 10*S.card ∧
        ∀ n ∈ S, N-6*Q ≤ n ∧ n < N ∧ IsSumCubes 7 n := by
  obtain ⟨i, left, right⟩ := exists_cube_bracket (D := 2*N/3) (by omega)
  let x := i+1
  change x^3 ≤ 2*N/3 at left
  change 2*N/3 < (x+1)^3 at right
  have hx : 83 ≤ x := by
    by_contra! h
    have := Nat.pow_le_pow_left (show x+1 ≤ 83 by omega) 3
    omega
  obtain ⟨Q, hq, gt, size⟩ := exists_classProd_fill x hx
  have room : 6*Q ≤ N := by
    have h : 83^2*x ≤ x^3 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx 2)
    omega
  refine ⟨Q, hq, room, ?_, (Finset.range (3*Q/5+1)).image (sevenBlockTarget (N-6*Q) Q),
    ?_, ?_⟩
  · have := Nat.pow_le_pow_left size 3
    rw [mul_pow 23] at this
    omega
  · rw [Finset.card_image_iff.mpr (sevenBlockTarget_injective hq), Finset.card_range]
    omega
  · intro n h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp hd
    have := Nat.pow_le_pow_left (show x+1 ≤ Q by omega) 3
    simpa only [Nat.sub_add_cancel room] using
      target_rep (B := N-6*Q) (d := d) hq hx size (by omega) (by omega) (by omega)

private theorem small_count (B N : ℕ) (small : N < 857681) :
    ∃ S : Finset ℕ, N ≤ B + 10*S.card + (if B = 0 then 0 else 17) ∧
      ∀ n ∈ S, B ≤ n ∧ n < N ∧ IsSumCubes 7 n := by
  by_cases tiny : B = 0 ∧ N < 19
  · refine ⟨Finset.range (min 2 N), ?_, ?_⟩
    · rw [Finset.card_range]
      omega
    · intro n hn
      have := Finset.mem_range.mp hn
      refine ⟨by omega, by omega, (isSumCubes_seven_iff_le_454 n (by omega)).mpr ?_⟩
      rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> decide +kernel
  let T := Finset.range N \ Finset.range B
  refine ⟨T \ sevenCubeExceptions, ?_, ?_⟩
  · have h1 := Finset.card_sdiff_add_card_inter (Finset.range N) (Finset.range B)
    have h2 : ((Finset.range N) ∩ (Finset.range B)).card ≤ (Finset.range B).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 := Finset.card_sdiff_add_card_inter T sevenCubeExceptions
    have h4 : (T ∩ sevenCubeExceptions).card ≤ sevenCubeExceptions.card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [sevenCubeExceptions_card] at h4
    rw [Finset.card_range] at h1 h2
    change T.card + _ = N at h1
    split <;> omega
  · intro n hn
    obtain ⟨ht, he⟩ := Finset.mem_sdiff.mp hn
    simp only [T, Finset.mem_sdiff, Finset.mem_range] at ht
    exact ⟨by omega, ht.1, (isSumCubes_seven_iff_three_step n (by omega)).mpr he⟩

/-- An arbitrary interval loses at most one partial block. Prefixes have
no boundary loss. All bounds are expressed using natural numbers. -/
theorem seven_interval_count (B N K : ℕ) (bound : 2*N ≤ 3*K^3) :
    ∃ S : Finset ℕ, N ≤ B + 10*S.card + (if B = 0 then 0 else 7*K) ∧
      ∀ n ∈ S, B ≤ n ∧ n < N ∧ IsSumCubes 7 n := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases small : N < 857681
    · obtain ⟨S, count, hit⟩ := small_count B N small
      refine ⟨S, ?_, hit⟩
      by_cases h : 3 ≤ K
      · split <;> split at count <;> omega
      have := Nat.pow_le_pow_left (show K ≤ 2 by omega) 3
      by_cases hk : K = 0
      · subst K; omega
      by_cases hk1 : K = 1
      · subst K; split <;> split at count <;> omega
      split <;> split at count <;> omega
    obtain ⟨Q, hq, room, size, T, card, hits⟩ := seven_dense_block N (by omega)
    have width : 6*Q ≤ 7*K := by
      have h : 20*Q ≤ 23*K := by
        by_contra! lt
        have := Nat.pow_lt_pow_left lt (by decide : 3 ≠ 0)
        rw [mul_pow 23] at this
        omega
      omega
    by_cases short : N-6*Q < B
    · refine ⟨∅, ?_, by simp⟩
      split <;> omega
    have := hq.pos
    obtain ⟨S, count, hit⟩ := ih (N-6*Q) (by omega) (by omega)
    have dis : Disjoint S T := by
      refine Finset.disjoint_left.mpr fun n hs ht => ?_
      exact (not_lt.mpr (hits n ht).1) (hit n hs).2.1
    refine ⟨S ∪ T, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis]
      omega
    · intro n hn
      rcases Finset.mem_union.mp hn with hs | ht
      · obtain ⟨a,b,c⟩ := hit n hs
        exact ⟨a, by omega, c⟩
      · obtain ⟨a,b,c⟩ := hits n ht
        exact ⟨by omega, b, c⟩

/-- At least one tenth of every prefix [0,N) consists of sums of seven cubes. -/
theorem seven_prefix_count (N : ℕ) :
    ∃ S : Finset ℕ, N ≤ 10*S.card ∧ ∀ n ∈ S, n < N ∧ IsSumCubes 7 n := by
  have h : N ≤ N^3 := Nat.le_self_pow (by decide) N
  simpa using seven_interval_count 0 N N (by omega)

end ClassicalNumberTheory
