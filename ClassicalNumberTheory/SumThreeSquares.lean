module

public import ClassicalNumberTheory.GaussEureka

/-!
# Complete Legendre Three-Square Theorem (Ankeny Proof, Pure-Integer Reduction)

Building on `ClassicalNumberTheory.GaussEureka` (and the real-free 3D Hermite reduction
in `ClassicalNumberTheory.Unimodular`), proves the remaining congruence classes and
completes Legendre's characterization of sums of three squares:

- `sum_three_squares_of_two_mul_odd`: every `2 * M` (`M` odd) is a sum of three integer squares.
- `sum_three_squares_of_mod_eight_eq_one_or_five`: every `N ≡ 1, 5 (mod 8)` is a sum of
  three integer squares via the direct symmetric Ankeny Gram matrix.
- `not_sum_three_squares_of_four_pow_mul_eight_add_seven`: necessity via mod-8 square
  residues and 2-adic descent.
- `legendre_sum_three_squares_int_iff` and `legendre_sum_three_squares_iff`:
  `N` is a sum of three squares iff `N ≠ 4 ^ a * (8 * b + 7)`.
-/

@[expose] public section

namespace ClassicalNumberTheory

open Matrix

/-- **Even-Sphere Three-Squares Theorem (Integer Ankeny Gram Construction)**:
For every odd natural number `M`, `2 * M` is a sum of three integer squares. -/
theorem sum_three_squares_of_two_mul_odd (M : ℕ) (hM : M % 2 = 1) :
    ∃ s t u : ℤ, (2 * M : ℤ) = s ^ 2 + t ^ 2 + u ^ 2 := by
  by_cases hM1 : M = 1
  · subst hM1; exact ⟨1, 1, 0, by norm_num⟩
  have hM3 : 3 ≤ M := by omega
  have hM_odd : Odd M := Nat.odd_iff.mpr hM
  let a8 : ℕ := if M % 4 = 1 then 1 else 3
  have hcop_8M : (8 : ℕ).Coprime M := by
    have h2 : (2 : ℕ).Coprime M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.pow_left 3
  let crt := Nat.chineseRemainder hcop_8M a8 (M - 1)
  let a₀ : ℕ := crt.val
  have ha0_8 : a₀ % 8 = a8 := by
    have h : a₀ % 8 = a8 % 8 := crt.property.1
    have hlt : a8 < 8 := by dsimp only [a8]; split_ifs <;> omega
    omega
  have ha0_M : a₀ ≡ M - 1 [MOD M] := crt.property.2
  have hcop_a0_8 : a₀.Coprime 8 := by
    have ha0_odd : a₀ % 2 = 1 := by dsimp only [a8] at ha0_8; split_ifs at ha0_8 <;> omega
    have h2 : (2 : ℕ).Coprime a₀ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : a₀ % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.symm.pow_right 3
  have hcop_a0_M : a₀.Coprime M := by
    refine (modEq_coprime_left ha0_M).mpr ?_
    have hM_eq : M = (M - 1) + 1 := by omega
    rw [hM_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hcop_a0_8M : a₀.Coprime (8 * M) := hcop_a0_8.mul_right hcop_a0_M
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * M) (by omega) hcop_a0_8M
  have hq8 : q % 8 = a8 := by
    have h : q % 8 = a₀ % 8 := hq_mod.of_dvd (show 8 ∣ 8 * M from ⟨M, rfl⟩)
    omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by dsimp only [a8] at hq8; split_ifs at hq8 <;> omega)
  have hq_mod_M : q ≡ M - 1 [MOD M] :=
    (hq_mod.of_dvd (show M ∣ 8 * M from ⟨8, by ring⟩)).trans ha0_M
  have hM_dvd_q1 : M ∣ q + 1 := by
    have h1 : (q : ℤ) ≡ (M - 1 : ℤ) [ZMOD (M : ℤ)] := by
      have hcast : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
      simpa [hcast] using (Int.natCast_modEq_iff.mpr hq_mod_M)
    have h2 : (M : ℤ) ∣ (q : ℤ) + 1 := by
      obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp h1
      exact ⟨-w + 1, by linarith⟩
    exact_mod_cast h2
  have h2M_dvd_q1 : 2 * M ∣ q + 1 := by
    have hcop_2M : (2 : ℕ).Coprime M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    have h2_dvd : 2 ∣ q + 1 := by
      rcases hq_odd with ⟨j, hj⟩
      exact ⟨j + 1, by omega⟩
    exact hcop_2M.mul_dvd_of_dvd_of_dvd h2_dvd hM_dvd_q1
  obtain ⟨k_nat, hk_nat⟩ := h2M_dvd_q1
  have hq_mod_neg1_M : (q : ℤ) ≡ -1 [ZMOD (M : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(k_nat : ℤ) * 2, by
      have hkz : (q : ℤ) + 1 = 2 * (M : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
      linarith⟩
  have hj_neg2M_q : jacobiSym (-2 * (M : ℤ)) q = 1 := by
    rw [show (-2 * (M : ℤ)) = (-2 : ℤ) * (M : ℤ) by ring, jacobiSym.mul_left]
    by_cases hM4 : M % 4 = 1
    · have hq8_1 : q % 8 = 1 := by simpa [a8, hM4] using hq8
      have hq4_1 : q % 4 = 1 := by omega
      have hj_neg2 : jacobiSym (-2 : ℤ) q = 1 := by
        rw [jacobiSym.at_neg_two hq_odd]
        have hqz : (q : ZMod 8) = 1 := by rw [← ZMod.natCast_mod q 8, hq8_1]; rfl
        change (match (q : ZMod 8) with
          | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0
          | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1) = 1
        rw [hqz]
      have hj_Mq : jacobiSym (M : ℤ) q = 1 := by
        rw [jacobiSym.quadratic_reciprocity_one_mod_four' hM_odd hq4_1,
          jacobiSym.mod_left' hq_mod_neg1_M, jacobiSym.at_neg_one hM_odd,
          ZMod.χ₄_nat_mod_four, hM4]
        rfl
      rw [hj_neg2, hj_Mq, one_mul]
    · have hM4_3 : M % 4 = 3 := by omega
      have hq8_3 : q % 8 = 3 := by simpa [a8, hM4] using hq8
      have hq4_3 : q % 4 = 3 := by omega
      have hj_neg2 : jacobiSym (-2 : ℤ) q = 1 := by
        rw [jacobiSym.at_neg_two hq_odd]
        have hqz : (q : ZMod 8) = 3 := by rw [← ZMod.natCast_mod q 8, hq8_3]; rfl
        change (match (q : ZMod 8) with
          | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0
          | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1) = 1
        rw [hqz]
      have hj_Mq : jacobiSym (M : ℤ) q = 1 := by
        have hqr := jacobiSym.quadratic_reciprocity_three_mod_four hM4_3 hq4_3
        have hj_qM : jacobiSym (q : ℤ) M = -1 := by
          rw [jacobiSym.mod_left' hq_mod_neg1_M, jacobiSym.at_neg_one hM_odd,
            ZMod.χ₄_nat_mod_four, hM4_3]
          rfl
        omega
      rw [hj_neg2, hj_Mq, one_mul]
  have : Fact q.Prime := ⟨hq_prime⟩
  have h2M_ne0 : ((2 * (M : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : (q : ℤ) ∣ 2 * (M : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hd_n : q ∣ 2 * M := by exact_mod_cast hd
    have := Nat.le_of_dvd (by omega) hd_n
    omega
  have hneg2M_ne0 : ((-2 * (M : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have : ((2 * (M : ℤ) : ℤ) : ZMod q) = 0 := by
      have : ((-2 * (M : ℤ) : ℤ) : ZMod q) = -((2 * (M : ℤ) : ℤ) : ZMod q) := by push_cast; ring
      rw [this] at h0; exact neg_eq_zero.mp h0
    exact h2M_ne0 this
  have hsq : IsSquare ((-2 * (M : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_neg2M_q
    exact (legendreSym.eq_one_iff q hneg2M_ne0).mp hj_neg2M_q
  obtain ⟨r, hr⟩ := hsq
  let b₀ : ZMod q := r * (2 * (M : ZMod q))⁻¹
  let b : ℤ := (b₀.val : ℤ)
  have hq_dvd_2Mb2_1 : (q : ℤ) ∣ 2 * (M : ℤ) * b ^ 2 + 1 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    have hb_z : (b : ZMod q) = b₀ := by simp [b]
    push_cast
    rw [hb_z]
    have hb2 : (2 * (M : ZMod q)) * (b₀ ^ 2) = -1 := by
      dsimp only [b₀]
      have h2ne : (2 * (M : ZMod q)) ≠ 0 := by simpa using h2M_ne0
      have hr2 : r * r = -(2 * (M : ZMod q)) := by simpa using hr.symm
      calc
        (2 * (M : ZMod q)) * (r * (2 * (M : ZMod q))⁻¹) ^ 2
            = (2 * (M : ZMod q)) * (r * r) * ((2 * (M : ZMod q))⁻¹ * (2 * (M : ZMod q))⁻¹) := by
              ring
        _ = -(2 * (M : ZMod q)) * ((2 * (M : ZMod q)) * (2 * (M : ZMod q))⁻¹) *
              (2 * (M : ZMod q))⁻¹ := by rw [hr2]; ring
        _ = -(2 * (M : ZMod q)) * 1 * (2 * (M : ZMod q))⁻¹ := by rw [mul_inv_cancel₀ h2ne]
        _ = -1 := by rw [mul_one, neg_mul, mul_inv_cancel₀ h2ne]
    calc
      2 * (M : ZMod q) * b₀ ^ 2 + 1 = -1 + 1 := by rw [hb2]
      _ = 0 := by ring
  let k : ℤ := (k_nat : ℤ)
  have hk_eq : 2 * (M : ℤ) * k = (q : ℤ) + 1 := by
    have hcast : ((2 * M * k_nat : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := by exact_mod_cast hk_nat.symm
    push_cast at hcast
    exact hcast
  have hq_dvd_b2k : (q : ℤ) ∣ b ^ 2 + k := by
    have hcop_q_2M : IsCoprime (q : ℤ) (2 * (M : ℤ)) := by
      have hcop_nat : q.Coprime (2 * M) := hq_prime.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      simpa using Nat.isCoprime_iff_coprime.mpr hcop_nat
    refine hcop_q_2M.dvd_of_dvd_mul_left ?_
    have hEq : 2 * (M : ℤ) * (b ^ 2 + k) = (2 * (M : ℤ) * b ^ 2 + 1) + (q : ℤ) := by linarith
    rw [hEq]
    exact dvd_add hq_dvd_2Mb2_1 (dvd_refl _)
  obtain ⟨c, hc⟩ := hq_dvd_b2k
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![2 * (M : ℤ), 0, 1;
       0, (q : ℤ), b;
       1, b, c]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hqc : (q : ℤ) * c - b ^ 2 = k := by linarith
    linear_combination (2 * (M : ℤ)) * hqc + hk_eq
  have hA_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v := by
    intro v hv
    have hMz : (0 : ℤ) < (M : ℤ) := by omega
    have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_prime.pos
    have hqc : (q : ℤ) * c - b ^ 2 = k := by linarith
    have hrel : 2 * (M : ℤ) * (q : ℤ) * c - 2 * (M : ℤ) * b ^ 2 - (q : ℤ) - 1 = 0 := by
      linear_combination 2 * (M : ℤ) * hqc + hk_eq
    have hid : 2 * (M : ℤ) * (q : ℤ) * (v ⬝ᵥ A.mulVec v) =
        (q : ℤ) * (2 * (M : ℤ) * v 0 + v 2) ^ 2 +
        2 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 +
        (v 2) ^ 2 := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination (v 2) ^ 2 * hrel
    have hstrict : 0 <
        (q : ℤ) * (2 * (M : ℤ) * v 0 + v 2) ^ 2 +
        2 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 +
        (v 2) ^ 2 := by
      have hs1 : 0 ≤ (q : ℤ) * (2 * (M : ℤ) * v 0 + v 2) ^ 2 :=
        mul_nonneg (le_of_lt hqz) (sq_nonneg _)
      have hs2 : 0 ≤ 2 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hs3 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
      by_cases hv2 : v 2 = 0
      · by_cases hv1 : v 1 = 0
        · have hv0 : v 0 ≠ 0 := by
            intro h0; apply hv; ext i; fin_cases i
            · exact h0
            · exact hv1
            · exact hv2
          have ht1 : 0 < (q : ℤ) * (2 * (M : ℤ) * v 0 + v 2) ^ 2 := by
            rw [hv2]; simp only [add_zero]
            exact mul_pos hqz (sq_pos_of_ne_zero (mul_ne_zero (by linarith) hv0))
          linarith
        · have ht2 : 0 < 2 * (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 := by
            rw [hv2]; simp only [mul_zero, add_zero]
            exact mul_pos (by linarith) (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hqz) hv1))
          linarith
      · have ht3 : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hv2
        linarith
    have h2Mq_pos : 0 < 2 * (M : ℤ) * (q : ℤ) := mul_pos (by linarith) hqz
    nlinarith [hid, hstrict, h2Mq_pos]
  obtain ⟨s, t, u, hstu⟩ := unimodular_three_represents_sq A hA_sym hA_pos hA_det ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = 2 * (M : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨s, t, u, by rwa [h00] at hstu⟩

/-- **Legendre's Three-Square Theorem for `N ≡ 1, 5 (mod 8)`** (integer Ankeny Gram matrix). -/
theorem sum_three_squares_of_mod_eight_eq_one_or_five (N : ℕ) (hN : N % 8 = 1 ∨ N % 8 = 5) :
    ∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  by_cases hN1 : N = 1
  · subst hN1; exact ⟨1, 0, 0, by norm_num⟩
  have hN5 : 5 ≤ N := by omega
  have hN4 : N % 4 = 1 := by omega
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  let a4 : ℕ := if N % 8 = 1 then 1 else 3
  let rN : ℕ := (N - 1) / 2
  have h2rN : 2 * rN + 1 = N := by omega
  have hcop_4N : (4 : ℕ).Coprime N := by
    have h2 : (2 : ℕ).Coprime N := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.pow_left 2
  let crt := Nat.chineseRemainder hcop_4N a4 rN
  let a₀ : ℕ := crt.val
  have ha0_4 : a₀ % 4 = a4 := by
    have h : a₀ % 4 = a4 % 4 := crt.property.1
    have hlt : a4 < 4 := by dsimp only [a4]; split_ifs <;> omega
    omega
  have ha0_N : a₀ ≡ rN [MOD N] := crt.property.2
  have hcop_a0_4 : a₀.Coprime 4 := by
    have ha0_odd : a₀ % 2 = 1 := by dsimp only [a4] at ha0_4; split_ifs at ha0_4 <;> omega
    have h2 : (2 : ℕ).Coprime a₀ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : a₀ % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
    simpa using h2.symm.pow_right 2
  have hcop_a0_N : a₀.Coprime N := by
    refine (modEq_coprime_left ha0_N).mpr ?_
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    have hg1 : Nat.gcd rN N ∣ rN := Nat.gcd_dvd_left rN N
    have hg2 : Nat.gcd rN N ∣ N := Nat.gcd_dvd_right rN N
    have hg_one : Nat.gcd rN N ∣ 1 := by
      have : Nat.gcd rN N ∣ 2 * rN := dvd_mul_of_dvd_right hg1 2
      exact (Nat.dvd_add_right this).mp (by rwa [h2rN])
    exact Nat.eq_one_of_dvd_one hg_one
  have hcop_a0_4N : a₀.Coprime (4 * N) := hcop_a0_4.mul_right hcop_a0_N
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (by omega) hcop_a0_4N
  have hq4 : q % 4 = a4 := by
    have h : q % 4 = a₀ % 4 := hq_mod.of_dvd (show 4 ∣ 4 * N from ⟨N, rfl⟩)
    omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by dsimp only [a4] at hq4; split_ifs at hq4 <;> omega)
  have hq_mod_N : q ≡ rN [MOD N] :=
    (hq_mod.of_dvd (show N ∣ 4 * N from ⟨4, by ring⟩)).trans ha0_N
  have hN_dvd_2q1 : N ∣ 2 * q + 1 := by
    have h2q : 2 * q ≡ 2 * rN [MOD N] := hq_mod_N.mul_left 2
    have h1 : 2 * q + 1 ≡ 2 * rN + 1 [MOD N] := h2q.add_right 1
    rw [h2rN] at h1
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
  obtain ⟨k_nat, hk_nat⟩ := hN_dvd_2q1
  have h2q_mod_neg1 : (2 * (q : ℤ)) ≡ -1 [ZMOD (N : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(k_nat : ℤ), by
      have hkz : 2 * (q : ℤ) + 1 = (N : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
      linarith⟩
  have hj_negN_q : jacobiSym (-(N : ℤ)) q = 1 := by
    rw [show (-(N : ℤ)) = (-1 : ℤ) * (N : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd,
      ← jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hN4]
    have hj_2qN : jacobiSym (2 : ℤ) N * jacobiSym (q : ℤ) N = 1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' h2q_mod_neg1,
        jacobiSym.at_neg_one hN_odd, ZMod.χ₄_nat_mod_four, hN4]
      rfl
    have hj_2N_eq : jacobiSym (2 : ℤ) N = if N % 8 = 1 then 1 else -1 := by
      rw [jacobiSym.at_two hN_odd]
      rcases hN with h1 | h5
      · simp only [h1, ↓reduceIte]
        rw [ZMod.χ₈_nat_mod_eight, h1]; decide
      · have hne : N % 8 ≠ 1 := by omega
        simp only [hne, ↓reduceIte]
        rw [ZMod.χ₈_nat_mod_eight, h5]; decide
    have hj_qN : jacobiSym (q : ℤ) N = if N % 8 = 1 then 1 else -1 := by
      by_cases h1 : N % 8 = 1
      · simp only [h1, ↓reduceIte] at hj_2N_eq ⊢; rw [hj_2N_eq, one_mul] at hj_2qN; exact hj_2qN
      · simp only [h1, ↓reduceIte] at hj_2N_eq ⊢; rw [hj_2N_eq] at hj_2qN; linarith
    rw [ZMod.χ₄_nat_mod_four, hq4, hj_qN]
    by_cases h1 : N % 8 = 1 <;> simp [a4, h1]
  have : Fact q.Prime := ⟨hq_prime⟩
  have hN_ne0 : ((N : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : (q : ℤ) ∣ (N : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hd_n : q ∣ N := by exact_mod_cast hd
    have := Nat.le_of_dvd (by omega) hd_n
    omega
  have hnegN_ne0 : ((-(N : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have : ((N : ℤ) : ZMod q) = 0 := by
      have : ((-(N : ℤ) : ℤ) : ZMod q) = -((N : ℤ) : ZMod q) := by push_cast; ring
      rw [this] at h0; exact neg_eq_zero.mp h0
    exact hN_ne0 this
  have hsq : IsSquare ((-(N : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_negN_q
    exact (legendreSym.eq_one_iff q hnegN_ne0).mp hj_negN_q
  obtain ⟨r, hr⟩ := hsq
  let b₀ : ZMod q := r * (N : ZMod q)⁻¹
  let b : ℤ := if b₀.val % 2 = 1 then (b₀.val : ℤ) else (b₀.val : ℤ) + (q : ℤ)
  have hb_odd : Odd b := by
    by_cases h : b₀.val % 2 = 1
    · have heq_n : b₀.val = 2 * (b₀.val / 2) + 1 := by omega
      exact ⟨((b₀.val / 2 : ℕ) : ℤ), by simp only [b, h, ↓reduceIte]; exact_mod_cast heq_n⟩
    · have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
      have heq_n : b₀.val + q = 2 * ((b₀.val + q) / 2) + 1 := by omega
      exact ⟨(((b₀.val + q) / 2 : ℕ) : ℤ), by simp only [b, h, ↓reduceIte]; exact_mod_cast heq_n⟩
  have h2q_dvd_Nb2_1 : (2 * (q : ℤ)) ∣ (N : ℤ) * b ^ 2 + 1 := by
    have hcop_2q : IsCoprime (2 : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; have h0 : q % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
        have h1 : q % 2 = 1 := Nat.odd_iff.mp hq_odd; omega))
    refine hcop_2q.mul_dvd ?_ ?_
    · rcases hb_odd with ⟨jb, hjb⟩
      rcases hN_odd with ⟨jN, hjN⟩
      have hNz : (N : ℤ) = 2 * (jN : ℤ) + 1 := by exact_mod_cast hjN
      refine ⟨4 * (jN : ℤ) * jb ^ 2 + 4 * (jN : ℤ) * jb + (jN : ℤ) + 2 * jb ^ 2 + 2 * jb + 1, ?_⟩
      rw [hjb, hNz]; ring
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
      have hb_z : (b : ZMod q) = b₀ := by
        by_cases h : b₀.val % 2 = 1 <;> simp [b, h]
      push_cast
      rw [hb_z]
      have hNne : (N : ZMod q) ≠ 0 := by simpa using hN_ne0
      have hr2 : r * r = -(N : ZMod q) := by simpa using hr.symm
      have hb2 : (N : ZMod q) * b₀ ^ 2 = -1 := by
        dsimp only [b₀]
        calc (N : ZMod q) * (r * (N : ZMod q)⁻¹) ^ 2
            = (N : ZMod q) * (r * r) * ((N : ZMod q)⁻¹ * (N : ZMod q)⁻¹) := by ring
          _ = -(N : ZMod q) * ((N : ZMod q) * (N : ZMod q)⁻¹) * (N : ZMod q)⁻¹ := by
                rw [hr2]; ring
          _ = -(N : ZMod q) * 1 * (N : ZMod q)⁻¹ := by rw [mul_inv_cancel₀ hNne]
          _ = -1 := by rw [mul_one, neg_mul, mul_inv_cancel₀ hNne]
      rw [hb2]; ring
  let k : ℤ := (k_nat : ℤ)
  have hk_eq : (N : ℤ) * k = 2 * (q : ℤ) + 1 := by
    have hcast : ((N * k_nat : ℕ) : ℤ) = ((2 * q + 1 : ℕ) : ℤ) := by exact_mod_cast hk_nat.symm
    push_cast at hcast; exact hcast
  have h2q_dvd_b2k : (2 * (q : ℤ)) ∣ b ^ 2 + k := by
    have hcop_2q_N : IsCoprime (2 * (q : ℤ)) (N : ℤ) := by
      have hcop_2N : (2 : ℕ).Coprime N := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; have : N % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
      have hcop_qN : q.Coprime N := hq_prime.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega)
      simpa using Nat.isCoprime_iff_coprime.mpr (hcop_2N.mul_left hcop_qN)
    refine hcop_2q_N.dvd_of_dvd_mul_left ?_
    have hEq : (N : ℤ) * (b ^ 2 + k) = ((N : ℤ) * b ^ 2 + 1) + 2 * (q : ℤ) := by linarith
    rw [hEq]
    exact dvd_add h2q_dvd_Nb2_1 (dvd_refl _)
  obtain ⟨c, hc⟩ := h2q_dvd_b2k
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(N : ℤ), 0, 1;
       0, 2 * (q : ℤ), b;
       1, b, c]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h2qc : 2 * (q : ℤ) * c - b ^ 2 = k := by linarith
    linear_combination (N : ℤ) * h2qc + hk_eq
  have hA_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v := by
    intro v hv
    have hNz : (0 : ℤ) < (N : ℤ) := by omega
    have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_prime.pos
    have h2qc : 2 * (q : ℤ) * c - b ^ 2 = k := by linarith
    have hrel : 2 * (N : ℤ) * (q : ℤ) * c - (N : ℤ) * b ^ 2 - 2 * (q : ℤ) - 1 = 0 := by
      linear_combination (N : ℤ) * h2qc + hk_eq
    have hid : 2 * (N : ℤ) * (q : ℤ) * (v ⬝ᵥ A.mulVec v) =
        2 * (q : ℤ) * ((N : ℤ) * v 0 + v 2) ^ 2 +
        (N : ℤ) * (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 +
        (v 2) ^ 2 := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination (v 2) ^ 2 * hrel
    have hstrict : 0 <
        2 * (q : ℤ) * ((N : ℤ) * v 0 + v 2) ^ 2 +
        (N : ℤ) * (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 +
        (v 2) ^ 2 := by
      have hs1 : 0 ≤ 2 * (q : ℤ) * ((N : ℤ) * v 0 + v 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hs2 : 0 ≤ (N : ℤ) * (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 :=
        mul_nonneg (le_of_lt hNz) (sq_nonneg _)
      have hs3 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
      by_cases hv2 : v 2 = 0
      · by_cases hv1 : v 1 = 0
        · have hv0 : v 0 ≠ 0 := by
            intro h0; apply hv; ext i; fin_cases i
            · exact h0
            · exact hv1
            · exact hv2
          have ht1 : 0 < 2 * (q : ℤ) * ((N : ℤ) * v 0 + v 2) ^ 2 := by
            rw [hv2]; simp only [add_zero]
            exact mul_pos (by linarith) (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hNz) hv0))
          linarith
        · have ht2 : 0 < (N : ℤ) * (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 := by
            rw [hv2]; simp only [mul_zero, add_zero]
            exact mul_pos hNz (sq_pos_of_ne_zero (mul_ne_zero (by linarith) hv1))
          linarith
      · have ht3 : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hv2
        linarith
    have h2Nq_pos : 0 < 2 * (N : ℤ) * (q : ℤ) := mul_pos (by linarith) hqz
    nlinarith [hid, hstrict, h2Nq_pos]
  obtain ⟨x, y, z, hxyz⟩ := unimodular_three_represents_sq A hA_sym hA_pos hA_det ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = (N : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨x, y, z, by rwa [h00] at hxyz⟩

private lemma int_sq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)

private lemma int_sq_mod4 (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)

private lemma two_dvd_of_four_dvd_sum_three_sq {x y z : ℤ}
    (h : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y ∧ (2 : ℤ) ∣ z := by
  have hx := int_sq_mod4 x
  have hy := int_sq_mod4 y
  have hz := int_sq_mod4 z
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have hx0 : x ^ 2 % 4 = 0 := by omega
  have hy0 : y ^ 2 % 4 = 0 := by omega
  have hz0 : z ^ 2 % 4 = 0 := by omega
  have hd : ∀ t : ℤ, t ^ 2 % 4 = 0 → (2 : ℤ) ∣ t := by
    intro t ht
    by_contra hnd
    have hodd : t % 2 = 1 := by omega
    have h4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
    rcases h4 with h1 | h1 <;> (rw [sq, Int.mul_emod, h1] at ht; norm_num at ht)
  exact ⟨hd x hx0, hd y hy0, hd z hz0⟩

/-- Necessity direction of Legendre's Three-Square Theorem: no integer of the form
`4 ^ a * (8 * b + 7)` is a sum of three squares. -/
theorem not_sum_three_squares_of_four_pow_mul_eight_add_seven (a b : ℕ) :
    ¬ ∃ x y z : ℤ, ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  induction a with
  | zero =>
    rintro ⟨x, y, z, hxyz⟩
    have hx := int_sq_mod8 x
    have hy := int_sq_mod8 y
    have hz := int_sq_mod8 z
    simp only [pow_zero, one_mul] at hxyz
    have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by omega
    omega
  | succ a ih =>
    rintro ⟨x, y, z, hxyz⟩
    have h4_dvd : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      refine ⟨((4 ^ a * (8 * b + 7) : ℕ) : ℤ), ?_⟩
      have hpow : (4 ^ (a + 1) * (8 * b + 7) : ℕ) = 4 * (4 ^ a * (8 * b + 7)) := by ring
      have hc : ((4 ^ (a + 1) * (8 * b + 7) : ℕ) : ℤ) = 4 * ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by
        exact_mod_cast hpow
      linarith
    obtain ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩⟩ := two_dvd_of_four_dvd_sum_three_sq h4_dvd
    apply ih
    refine ⟨x', y', z', ?_⟩
    have hpow : (4 ^ (a + 1) * (8 * b + 7) : ℕ) = 4 * (4 ^ a * (8 * b + 7)) := by ring
    have hc : ((4 ^ (a + 1) * (8 * b + 7) : ℕ) : ℤ) = 4 * ((4 ^ a * (8 * b + 7) : ℕ) : ℤ) := by
      exact_mod_cast hpow
    rw [hc, hx', hy', hz'] at hxyz
    linarith

/-- **Legendre's Three-Square Theorem (integer squares form)**:
A natural number `N` is a sum of three integer squares iff it is not of the form
`4 ^ a * (8 * b + 7)`. -/
theorem legendre_sum_three_squares_int_iff (N : ℕ) :
    (∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2) ↔
      ¬ ∃ a b : ℕ, N = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro h ⟨a, b, rfl⟩
    exact not_sum_three_squares_of_four_pow_mul_eight_add_seven a b h
  · intro hnot
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases h0 : N = 0
      · subst h0; exact ⟨0, 0, 0, by norm_num⟩
      by_cases h4 : 4 ∣ N
      · obtain ⟨M, hM⟩ := h4
        have hM_lt : M < N := by omega
        have hM_not : ¬ ∃ a b : ℕ, M = 4 ^ a * (8 * b + 7) := by
          rintro ⟨a, b, rfl⟩
          exact hnot ⟨a + 1, b, by rw [hM]; ring⟩
        obtain ⟨x, y, z, hxyz⟩ := ih M hM_lt hM_not
        refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
        have hc : (N : ℤ) = 4 * (M : ℤ) := by exact_mod_cast hM
        rw [hc, hxyz]; ring
      · have hmod8 : N % 8 = 1 ∨ N % 8 = 2 ∨ N % 8 = 3 ∨ N % 8 = 5 ∨ N % 8 = 6 ∨ N % 8 = 7 := by
          omega
        rcases hmod8 with h1 | h2 | h3 | h5 | h6 | h7
        · exact sum_three_squares_of_mod_eight_eq_one_or_five N (Or.inl h1)
        · obtain ⟨s, t, u, hstu⟩ := sum_three_squares_of_two_mul_odd (N / 2) (by omega)
          have hN_eq : (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) := by omega
          exact ⟨s, t, u, by linarith⟩
        · exact sum_three_squares_of_mod_eight_eq_three N h3
        · exact sum_three_squares_of_mod_eight_eq_one_or_five N (Or.inr h5)
        · obtain ⟨s, t, u, hstu⟩ := sum_three_squares_of_two_mul_odd (N / 2) (by omega)
          have hN_eq : (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) := by omega
          exact ⟨s, t, u, by linarith⟩
        · exfalso; exact hnot ⟨0, N / 8, by omega⟩

/-- **Legendre's Three-Square Theorem (natural squares form)**:
A natural number `N` is a sum of three natural squares iff it is not of the form
`4 ^ a * (8 * b + 7)`. -/
theorem legendre_sum_three_squares_iff (N : ℕ) :
    (∃ x y z : ℕ, N = x ^ 2 + y ^ 2 + z ^ 2) ↔
      ¬ ∃ a b : ℕ, N = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩
    refine (legendre_sum_three_squares_int_iff N).mp ⟨(x : ℤ), (y : ℤ), (z : ℤ), ?_⟩
    exact_mod_cast hxyz
  · intro hnot
    obtain ⟨x, y, z, hxyz⟩ := (legendre_sum_three_squares_int_iff N).mpr hnot
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have hc : (N : ℤ) = ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; simpa [sq_abs] using hxyz
    exact_mod_cast hc

end ClassicalNumberTheory
