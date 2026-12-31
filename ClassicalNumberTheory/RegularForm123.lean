module

public import ClassicalNumberTheory.Unimodular
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Congruence-Class Representation Theorems for X² + 2Y² + 3Z²

Reuses ClassicalNumberTheory.Unimodular (2D Gauss reduction, Bézout SL(3, ℤ)
extension, and the pure-integer 3D Hermite bound 27 * m₁³ ≤ 64 * det G) to prove
representation theorems for X² + 2Y² + 3Z² on two specific congruence classes
(not a complete characterization of all integers represented by the form):
- genus_1_2_3_represents_diag: every positive-definite symmetric 3 × 3 integer matrix
  G of determinant 6 that represents an odd value and admits a mod-3 isotropic vector
  outside its mod-3 radical is unimodularly congruent over ℤ to diag(1, 2, 3).
- 
egular_1_2_3_of_mod_24: every natural number M with M % 24 = 11 is represented
  over ℤ as X² + 2Y² + 3Z².
- 
egular_1_2_3_of_three_mul_odd: every 3 * m0 with m0 % 2 = 1 is represented over
  ℤ as U² + 2W² + 3V² with (U, W) ≢ (0, 0) (mod 3).
-/

@[expose] public section

namespace ClassicalNumberTheory

open Matrix

private lemma quad_cong_two (B U : Matrix (Fin 2) (Fin 2) ℤ) (w : Fin 2 → ℤ) :
    w ⬝ᵥ (Uᵀ * B * U).mulVec w = (U.mulVec w) ⬝ᵥ B.mulVec (U.mulVec w) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
  ring

private lemma mul_adj_eq_one_of_unimod {n : ℕ} (P : Matrix (Fin n) (Fin n) ℤ)
    (hdet : P.det.natAbs = 1) :
    P * (P.det • P.adjugate) = 1 ∧ (P.det • P.adjugate) * P = 1 := by
  have hsq : P.det * P.det = 1 := by
    rcases (show P.det = 1 ∨ P.det = -1 by omega) with h | h <;> simp [h]
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]

/-! ### Part 2: Elementary Genus Reduction (`det G = 6 ⟹ G ≅ diag(1, 2, 3)`) -/

private lemma block_diag_embed_det (V : Matrix (Fin 2) (Fin 2) ℤ) :
    (!![1, 0, 0;
        0, V 0 0, V 0 1;
        0, V 1 0, V 1 1] : Matrix (Fin 3) (Fin 3) ℤ).det = V.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp

private lemma even_of_two_orth_split (H : Matrix (Fin 3) (Fin 3) ℤ)
    (hH_sym : Hᵀ = H) (hH00 : H 0 0 = 2) (hH01 : (2 : ℤ) ∣ H 0 1) (hH02 : (2 : ℤ) ∣ H 0 2)
    (hH_det : H.det = 6) (hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H.mulVec w) :
    ∀ v : Fin 3 → ℤ, (v ⬝ᵥ H.mulVec v) % 2 = 0 := by
  obtain ⟨k1, hk1⟩ := hH01
  obtain ⟨k2, hk2⟩ := hH02
  let E : Matrix (Fin 3) (Fin 3) ℤ := !![1, -k1, -k2; 0, 1, 0; 0, 0, 1]
  have hE_det : E.det = 1 := by rw [Matrix.det_fin_three]; simp [E]
  let H' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H * E
  have hH'_sym : H'ᵀ = H' := by simp [H', Matrix.transpose_mul, Matrix.mul_assoc, hH_sym]
  have hH'00 : H' 0 0 = 2 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00]
  have hH'01 : H' 0 1 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hk1]
  have hH'02 : H' 0 2 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00, hk2]
  have hH'10 : H' 1 0 = 0 := by
    have := congr_fun (congr_fun hH'_sym 0) 1; simpa [hH'01] using this
  have hH'20 : H' 2 0 = 0 := by
    have := congr_fun (congr_fun hH'_sym 0) 2; simpa [hH'02] using this
  have hH'_det : H'.det = 6 := by
    rw [show H' = Eᵀ * H * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hE_det, hH_det]; norm_num
  have hmin' : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H'.mulVec w := by
    intro w hw
    have hEw_ne : E.mulVec w ≠ 0 := fun h0 => hw <| by
      have h := congr_arg (E.det • E.adjugate).mulVec h0
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E (by rw [hE_det]; decide)).2,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    rw [show H' = Eᵀ * H * E from rfl, quad_cong_vec]
    exact hmin _ hEw_ne
  let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => H' i.succ j.succ
  have hB_sym : Bᵀ = B := by
    ext i j
    exact congr_fun (congr_fun hH'_sym i.succ) j.succ
  have hB_det : B.det = 3 := by
    have hd : H'.det = 2 * B.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [B, hH'00, hH'01, hH'02, hH'10, hH'20]; ring
    linarith
  have hB00_ge : 2 ≤ B 0 0 := by
    have := hmin' ![0, 1, 0] (fun h => by have := congr_fun h 1; norm_num at this)
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hB11_ge : 2 ≤ B 1 1 := by
    have := hmin' ![0, 0, 1] (fun h => by have := congr_fun h 2; norm_num at this)
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  obtain ⟨V, hVdet, _, hVle, hVred, hV01, hVdet_eq, hVbd⟩ :=
    binary_gauss_reduce B hB_sym (by omega) (by omega) (by rw [hB_det]; norm_num)
  set B' := Vᵀ * B * V
  have hB'00_ge : 2 ≤ B' 0 0 := by
    have hcol : (![0, V 0 0, V 1 0] : Fin 3 → ℤ) ≠ 0 := by
      intro h0
      have hv0 : V 0 0 = 0 := by simpa using congr_fun h0 1
      have hv1 : V 1 0 = 0 := by simpa using congr_fun h0 2
      have : V.det = 0 := by rw [Matrix.det_fin_two, hv0, hv1]; ring
      simp [this] at hVdet
    have hge := hmin' ![0, V 0 0, V 1 0] hcol
    have heq : (![0, V 0 0, V 1 0] : Fin 3 → ℤ) ⬝ᵥ H'.mulVec ![0, V 0 0, V 1 0] = B' 0 0 := by
      have hc0 := (quad_col0_two B V).symm
      change _ = (Vᵀ * B * V) 0 0
      rw [hc0]
      simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hH'01, hH'02]
    linarith
  have hB'00_eq : B' 0 0 = 2 := by rw [hB_det] at hVbd; nlinarith
  have hB'01_cases : B' 0 1 = 0 ∨ B' 0 1 = 1 ∨ B' 0 1 = -1 := by
    rw [hB'00_eq] at hVred
    have : |B' 0 1| ≤ 1 := by omega
    rw [abs_le] at this; omega
  have hB'11_eq : B' 1 1 = 2 := by
    rw [Matrix.det_fin_two, ← hV01, hB'00_eq, hB_det] at hVdet_eq
    rcases hB'01_cases with h | h | h <;> (rw [h] at hVdet_eq; omega)
  let W : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, V 0 0, V 0 1; 0, V 1 0, V 1 1]
  have hW_det : W.det.natAbs = 1 := by rw [block_diag_embed_det]; exact hVdet
  let P : Matrix (Fin 3) (Fin 3) ℤ := E * W
  have hP_det : P.det.natAbs = 1 := by
    rw [Matrix.det_mul, hE_det, one_mul]; exact hW_det
  let Q : Matrix (Fin 3) (Fin 3) ℤ := Pᵀ * H * P
  have hQ_eq : Q = Wᵀ * H' * W := by simp [Q, P, H', Matrix.transpose_mul, Matrix.mul_assoc]
  have hQ_even : ∀ w : Fin 3 → ℤ, (w ⬝ᵥ Q.mulVec w) % 2 = 0 := by
    intro w
    have hQ00 : Q 0 0 = 2 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'00, hH'01, hH'02]
    have hQ01 : Q 0 1 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
    have hQ02 : Q 0 2 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
    have hQ10 : Q 1 0 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
    have hQ20 : Q 2 0 = 0 := by
      rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
    have hQsub : ∀ i j : Fin 2, Q i.succ j.succ = B' i j := by
      intro i j
      rw [hQ_eq]
      fin_cases i <;> fin_cases j <;>
        (simp only [B', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two];
         simp [W, B, Fin.sum_univ_three, hH'10, hH'20])
    have hQ11 : Q 1 1 = 2 := by simpa [hB'00_eq] using hQsub 0 0
    have hQ22 : Q 2 2 = 2 := by simpa [hB'11_eq] using hQsub 1 1
    have hQ21 : Q 2 1 = Q 1 2 := (hQsub 1 0).trans (hV01.symm.trans (hQsub 0 1).symm)
    have hquad : w ⬝ᵥ Q.mulVec w =
        2 * (w 0 ^ 2 + w 1 ^ 2 + Q 1 2 * w 1 * w 2 + w 2 ^ 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hQ00, hQ01, hQ02, hQ10, hQ20,
        hQ11, hQ22, hQ21]
      ring
    rw [hquad]; omega
  intro v
  let w := (P.det • P.adjugate).mulVec v
  have hPw : P.mulVec w = v := by
    rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod P hP_det).1, Matrix.one_mulVec]
  have hveq : v ⬝ᵥ H.mulVec v = w ⬝ᵥ Q.mulVec w := by
    rw [show Q = Pᵀ * H * P from rfl, quad_cong_vec, hPw]
  rw [hveq]
  exact hQ_even w

private lemma even_of_two_odd_split (H : Matrix (Fin 3) (Fin 3) ℤ)
    (hH_sym : Hᵀ = H) (hH00 : H 0 0 = 2) (hodd12 : ¬ ((2 : ℤ) ∣ H 0 1 ∧ (2 : ℤ) ∣ H 0 2))
    (hH_det : H.det = 6) (hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H.mulVec w) :
    ∀ v : Fin 3 → ℤ, (v ⬝ᵥ H.mulVec v) % 2 = 0 := by
  -- Step 1: ensure (0, 1) is odd via optional swap of cols 1, 2
  have hex_step1 : ∃ H1 : Matrix (Fin 3) (Fin 3) ℤ,
      H1ᵀ = H1 ∧ H1 0 0 = 2 ∧ H1 0 1 % 2 = 1 ∧ H1.det = 6 ∧
      (∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H1.mulVec w) ∧
      (∀ v : Fin 3 → ℤ, ∃ w : Fin 3 → ℤ, v ⬝ᵥ H.mulVec v = w ⬝ᵥ H1.mulVec w) := by
    by_cases hb : H 0 1 % 2 = 1
    · exact ⟨H, hH_sym, hH00, hb, hH_det, hmin, fun v => ⟨v, rfl⟩⟩
    · have hc : H 0 2 % 2 = 1 := by
        by_contra hnc
        apply hodd12
        exact ⟨by omega, by omega⟩
      let S : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
      have hS_det : S.det = -1 := by rw [Matrix.det_fin_three]; simp [S]
      have hS_u : S.det.natAbs = 1 := by rw [hS_det]; decide
      refine ⟨Sᵀ * H * S,
        by simp [Matrix.transpose_mul, Matrix.mul_assoc, hH_sym],
        by simp [S, Matrix.mul_apply, Fin.sum_univ_three, hH00],
        by simpa [S, Matrix.mul_apply, Fin.sum_univ_three] using hc,
        by rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hS_det, hH_det]; norm_num,
        fun w hw => ?_,
        fun v => ⟨(S.det • S.adjugate).mulVec v, by
          rw [quad_cong_vec, Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod S hS_u).1,
            Matrix.one_mulVec]⟩⟩
      have hSw : S.mulVec w ≠ 0 := fun h0 => hw <| by
        have h := congr_arg (S.det • S.adjugate).mulVec h0
        rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod S hS_u).2,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      rw [quad_cong_vec]; exact hmin _ hSw
  obtain ⟨H1, hH1_sym, hH1_00, hH1_01, hH1_det, hH1_min, hH1_trans⟩ := hex_step1
  -- Step 2: shear into H2 with H2 0 0 = 2, H2 0 1 = 1, H2 0 2 = 0
  let k1 : ℤ := (H1 0 1 - 1) / 2
  let k2 : ℤ := H1 0 2 / 2
  let c0 : ℤ := H1 0 2 % 2
  have hk1_eq : H1 0 1 - 2 * k1 = 1 := by dsimp [k1]; omega
  have hk2_eq : H1 0 2 - 2 * k2 = c0 := by dsimp [k2, c0]; omega
  have hc0_cases : c0 = 0 ∨ c0 = 1 := by dsimp [c0]; omega
  let E : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, -k1, -k2;
       0, 1, 0;
       0, 0, 1] *
    !![1, 0, 0;
       0, 1, -c0;
       0, 0, 1]
  have hE_det : E.det = 1 := by
    simp only [E, Matrix.det_mul, Matrix.det_fin_three]
    norm_num
  have hE_u : E.det.natAbs = 1 := by rw [hE_det]; decide
  let H2 : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H1 * E
  have hH2_sym : H2ᵀ = H2 := by simp [H2, Matrix.transpose_mul, Matrix.mul_assoc, hH1_sym]
  have hH2_00 : H2 0 0 = 2 := by
    simp [H2, E, Matrix.mul_apply, Fin.sum_univ_three, hH1_00]
  have hH2_01 : H2 0 1 = 1 := by
    simp [H2, E, Matrix.mul_apply, Fin.sum_univ_three, hH1_00]
    linarith
  have hH2_02 : H2 0 2 = 0 := by
    simp [H2, E, Matrix.mul_apply, Fin.sum_univ_three, hH1_00]
    linear_combination hk2_eq - c0 * hk1_eq
  have hH2_10 : H2 1 0 = 1 := by
    have := congr_fun (congr_fun hH2_sym 0) 1; simpa [hH2_01] using this
  have hH2_20 : H2 2 0 = 0 := by
    have := congr_fun (congr_fun hH2_sym 0) 2; simpa [hH2_02] using this
  have hH2_21 : H2 2 1 = H2 1 2 := by
    have := congr_fun (congr_fun hH2_sym 1) 2; simpa [Matrix.transpose_apply] using this
  have hH2_det : H2.det = 6 := by
    rw [show H2 = Eᵀ * H1 * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hE_det, hH1_det]; norm_num
  have hH2_min : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H2.mulVec w := by
    intro w hw
    have hEw : E.mulVec w ≠ 0 := fun h0 => hw <| by
      have h := congr_arg (E.det • E.adjugate).mulVec h0
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E hE_u).2,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    rw [show H2 = Eᵀ * H1 * E from rfl, quad_cong_vec]; exact hH1_min _ hEw
  -- Step 3: analyze Schur complement K = !![2a - 1, 2d; 2d, 2c] of det 12
  set a := H2 1 1
  set d := H2 1 2
  set c := H2 2 2
  let K : Matrix (Fin 2) (Fin 2) ℤ := !![2 * a - 1, 2 * d; 2 * d, 2 * c]
  have hK_sym : Kᵀ = K := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hK_det : K.det = 12 := by
    rw [Matrix.det_fin_two]
    rw [Matrix.det_fin_three] at hH2_det
    simp only [K, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [hH2_00, hH2_01, hH2_02, hH2_10, hH2_20, hH2_21, a, d, c] at hH2_det ⊢
    linarith
  have hschur : ∀ x y z : ℤ,
      2 * ((![x, y, z] : Fin 3 → ℤ) ⬝ᵥ H2.mulVec ![x, y, z]) =
        (2 * x + y) ^ 2 + ((![y, z] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![y, z]) := by
    intro x y z
    simp only [K, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hH2_00, hH2_01, hH2_02, hH2_10, hH2_20, hH2_21, a, d, c]
    ring
  have hK_min : ∀ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) → 3 ≤ (![y, z] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![y, z] := by
    intro y z hyz
    let x : ℤ := -(y / 2)
    have hxy_bd : (2 * x + y) ^ 2 ≤ 1 := by
      have : 2 * x + y = y % 2 := by dsimp [x]; omega
      rw [this]
      have : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hw_ne : (![x, y, z] : Fin 3 → ℤ) ≠ 0 := fun h0 => by
      rcases hyz with hy | hz
      · exact hy (by simpa using congr_fun h0 1)
      · exact hz (by simpa using congr_fun h0 2)
    have hge := hH2_min ![x, y, z] hw_ne
    have hs := hschur x y z
    linarith
  have hK00_ge : 3 ≤ K 0 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hK_min 1 0 (Or.inl one_ne_zero)
  have hK11_ge : 3 ≤ K 1 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hK_min 0 1 (Or.inr one_ne_zero)
  obtain ⟨V, hVdet, _, hVle, hVred, hV01, hVdet_eq, hVbd⟩ :=
    binary_gauss_reduce K hK_sym (by omega) (by omega) (by rw [hK_det]; norm_num)
  set K' := Vᵀ * K * V
  have hK'00_ge : 3 ≤ K' 0 0 := by
    have hvne : V 0 0 ≠ 0 ∨ V 1 0 ≠ 0 := by
      by_contra h0; push Not at h0
      have : V.det = 0 := by rw [Matrix.det_fin_two, h0.1, h0.2]; ring
      simp [this] at hVdet
    have heq : (![V 0 0, V 1 0] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![V 0 0, V 1 0] = K' 0 0 := by
      have hc0 := (quad_col0_two K V).symm
      change _ = (Vᵀ * K * V) 0 0
      rw [hc0]
      have : (fun i : Fin 2 => V i 0) = ![V 0 0, V 1 0] := by ext i; fin_cases i <;> rfl
      rw [this]
    linarith [hK_min (V 0 0) (V 1 0) hvne]
  have hK'00_le4 : K' 0 0 ≤ 4 := by rw [hK_det] at hVbd; nlinarith
  have hK'00_ne4 : K' 0 0 ≠ 4 := by
    intro h4
    rw [h4] at hVred hVle
    have hβ_bd : |K' 0 1| ≤ 2 := by omega
    rw [abs_le] at hβ_bd
    rw [Matrix.det_fin_two, ← hV01, h4, hK_det] at hVdet_eq
    have hK'even : ∀ w : Fin 2 → ℤ, (w ⬝ᵥ K'.mulVec w) % 2 = 0 := by
      have hcases : K' 0 1 = -2 ∨ K' 0 1 = -1 ∨ K' 0 1 = 0 ∨ K' 0 1 = 1 ∨ K' 0 1 = 2 := by omega
      rcases hcases with h | h | h | h | h
      all_goals rw [h] at hVdet_eq hV01
      · have hγ : K' 1 1 = 4 := by omega
        intro w
        have hq : w ⬝ᵥ K'.mulVec w = 2 * (2 * w 0 ^ 2 - 2 * w 0 * w 1 + 2 * w 1 ^ 2) := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h4, hγ, h, ← hV01]; ring
        rw [hq]; omega
      · omega
      · omega
      · omega
      · have hγ : K' 1 1 = 4 := by omega
        intro w
        have hq : w ⬝ᵥ K'.mulVec w = 2 * (2 * w 0 ^ 2 + 2 * w 0 * w 1 + 2 * w 1 ^ 2) := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h4, hγ, h, ← hV01]; ring
        rw [hq]; omega
    let u := (V.det • V.adjugate).mulVec ![1, 0]
    have hVu : V.mulVec u = ![1, 0] := by
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod V hVdet).1, Matrix.one_mulVec]
    have hodd_val : (![1, 0] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![1, 0] = 2 * a - 1 := by
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hev := hK'even u
    rw [show K' = Vᵀ * K * V from rfl, quad_cong_two, hVu, hodd_val] at hev
    omega
  have hK'00_eq3 : K' 0 0 = 3 := by omega
  have hK'01_eq0 : K' 0 1 = 0 := by
    rw [hK'00_eq3] at hVred
    have hβ_bd : |K' 0 1| ≤ 1 := by omega
    rw [abs_le] at hβ_bd
    rw [Matrix.det_fin_two, ← hV01, hK'00_eq3, hK_det] at hVdet_eq
    have : K' 0 1 = -1 ∨ K' 0 1 = 0 ∨ K' 0 1 = 1 := by omega
    rcases this with h | h | h
    · rw [h] at hVdet_eq; omega
    · exact h
    · rw [h] at hVdet_eq; omega
  have hK'11_eq4 : K' 1 1 = 4 := by
    rw [Matrix.det_fin_two, ← hV01, hK'00_eq3, hK'01_eq0, hK_det] at hVdet_eq
    omega
  -- Conclude every vector has even quadratic value under H2, hence under H
  have hH2_even : ∀ w : Fin 3 → ℤ, (w ⬝ᵥ H2.mulVec w) % 2 = 0 := by
    intro w
    have hw_eq : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw_eq]
    have hs := hschur (w 0) (w 1) (w 2)
    let u : Fin 2 → ℤ := (V.det • V.adjugate).mulVec ![w 1, w 2]
    have hVu : V.mulVec u = ![w 1, w 2] := by
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod V hVdet).1, Matrix.one_mulVec]
    have hKeq : (![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2] = 3 * u 0 ^ 2 + 4 * u 1 ^ 2 := by
      have h1 : u ⬝ᵥ K'.mulVec u = (![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2] := by
        rw [show K' = Vᵀ * K * V from rfl, quad_cong_two, hVu]
      rw [← h1]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hK'00_eq3, hK'01_eq0, hK'11_eq4, ← hV01]
      ring
    have hKmod2 : ((![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2]) % 2 = (w 1 ^ 2) % 2 := by
      have hLHS : (![w 1, w 2] : Fin 2 → ℤ) ⬝ᵥ K.mulVec ![w 1, w 2] =
          w 1 ^ 2 + 2 * ((a - 1) * w 1 ^ 2 + 2 * d * w 1 * w 2 + c * w 2 ^ 2) := by
        simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hLHS]; omega
    have hu_par : u 0 % 2 = w 1 % 2 := by
      have h1 : (3 * u 0 ^ 2 + 4 * u 1 ^ 2) % 2 = (w 1 ^ 2) % 2 := by rw [← hKeq, hKmod2]
      have hu_c : u 0 % 2 = 0 ∨ u 0 % 2 = 1 := by omega
      have hw_c : w 1 % 2 = 0 ∨ w 1 % 2 = 1 := by omega
      rcases hu_c with hu0 | hu1 <;> rcases hw_c with hw0 | hw1
      · omega
      · have hsq1 : (u 0 ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, hu0]; norm_num
        have hsq2 : (w 1 ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hw1]; norm_num
        omega
      · have hsq1 : (u 0 ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hu1]; norm_num
        have hsq2 : (w 1 ^ 2) % 2 = 0 := by rw [sq, Int.mul_emod, hw0]; norm_num
        omega
      · omega
    have h4dvd : (2 * w 0 + w 1) ^ 2 % 4 = (u 0 ^ 2) % 4 := by
      have hpar : (2 * w 0 + w 1) % 2 = u 0 % 2 := by omega
      have : (2 * w 0 + w 1) % 2 = 0 ∨ (2 * w 0 + w 1) % 2 = 1 := by omega
      rcases this with hp | hp
      · have hq : ∃ t, 2 * w 0 + w 1 = 2 * t := ⟨(2 * w 0 + w 1) / 2, by omega⟩
        have hq2 : ∃ s, u 0 = 2 * s := ⟨u 0 / 2, by omega⟩
        obtain ⟨t, ht⟩ := hq; obtain ⟨s, hs⟩ := hq2
        rw [ht, hs]
        have ht1 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        have hs1 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        rw [ht1, hs1]; omega
      · have hq : ∃ t, 2 * w 0 + w 1 = 2 * t + 1 := ⟨(2 * w 0 + w 1) / 2, by omega⟩
        have hq2 : ∃ s, u 0 = 2 * s + 1 := ⟨u 0 / 2, by omega⟩
        obtain ⟨t, ht⟩ := hq; obtain ⟨s, hs⟩ := hq2
        rw [ht, hs]
        have ht1 : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
        have hs1 : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
        rw [ht1, hs1]; omega
    rw [hKeq] at hs
    omega
  intro v
  obtain ⟨w1, hw1⟩ := hH1_trans v
  let w2 := (E.det • E.adjugate).mulVec w1
  have hEw2 : E.mulVec w2 = w1 := by
    rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E hE_u).1, Matrix.one_mulVec]
  rw [hw1, ← hEw2, ← quad_cong_vec]
  exact hH2_even w2

/-- **Regularity Classification Theorem for `X² + 2Y² + 3Z²`**:
Every positive-definite symmetric `3 × 3` integer matrix `G` of determinant `6`
representing an odd value and admitting a mod-3 isotropic vector outside its mod-3
radical is unimodularly congruent over `ℤ` to `diag(1, 2, 3)`. -/
theorem genus_1_2_3_represents_diag (G : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Gᵀ = G)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hdet : G.det = 6)
    (hodd : ∃ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 2 = 1)
    (hmod3 : ∃ v : Fin 3 → ℤ, (3 : ℤ) ∣ (v ⬝ᵥ G.mulVec v) ∧
      ¬ (∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i)) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det.natAbs = 1 ∧
      Pᵀ * G * P = Matrix.diagonal ![1, 2, 3] := by
  obtain ⟨m, v₁, hm_pos, _, hv₁_eq, hmin_G, hv₁_prim⟩ := exists_min_quad_val G hpos
  obtain ⟨U, hU_det, hU_col0⟩ := primitive_vec_extend_sl3 v₁ hv₁_prim
  have hU_u : U.det.natAbs = 1 := by rw [hU_det]; decide
  let H : Matrix (Fin 3) (Fin 3) ℤ := Uᵀ * G * U
  have hH_sym : Hᵀ = H := by simp [H, Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have hH_det : H.det = 6 := by
    rw [show H = Uᵀ * G * U from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hU_det, hdet]; norm_num
  have hH00 : H 0 0 = (m : ℤ) := by
    rw [show H = Uᵀ * G * U from rfl, quad_col0_three,
      show (fun i => U i 0) = v₁ from funext hU_col0, hv₁_eq]
  have hmin_H : ∀ w : Fin 3 → ℤ, w ≠ 0 → H 0 0 ≤ w ⬝ᵥ H.mulVec w := by
    intro w hw
    have hUw : U.mulVec w ≠ 0 := fun h0 => hw <| by
      have h := congr_arg (U.det • U.adjugate).mulVec h0
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod U hU_u).2,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    rw [hH00, show H = Uᵀ * G * U from rfl, quad_cong_vec]
    exact hmin_G _ hUw
  have hherm := hermite_three_bound H hH_sym (by rw [hH00]; exact_mod_cast hm_pos)
    (by rw [hH_det]; norm_num) hmin_H
  rw [hH00, hH_det] at hherm
  have hm_le2 : m ≤ 2 := by
    by_contra h
    have h3 : (3 : ℤ) ≤ (m : ℤ) := by omega
    have hsq : (9 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
    have hcb : (27 : ℤ) ≤ (m : ℤ) ^ 3 := by nlinarith
    linarith
  have hm_cases : m = 1 ∨ m = 2 := by omega
  rcases hm_cases with hm1 | hm2
  · -- Case m = 1: orthogonal split ⟨1⟩ ⊕ B with det B = 6
    have hH00_1 : H 0 0 = 1 := by rw [hH00, hm1]; norm_num
    let E : Matrix (Fin 3) (Fin 3) ℤ := !![1, -(H 0 1), -(H 0 2); 0, 1, 0; 0, 0, 1]
    have hE_det : E.det = 1 := by rw [Matrix.det_fin_three]; simp [E]
    let H' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H * E
    have hH'_sym : H'ᵀ = H' := by simp [H', Matrix.transpose_mul, Matrix.mul_assoc, hH_sym]
    have hH'00 : H' 0 0 = 1 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_1]
    have hH'01 : H' 0 1 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_1]
    have hH'02 : H' 0 2 = 0 := by simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_1]
    have hH'10 : H' 1 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 1; simpa [hH'01] using this
    have hH'20 : H' 2 0 = 0 := by
      have := congr_fun (congr_fun hH'_sym 0) 2; simpa [hH'02] using this
    have hH'_det : H'.det = 6 := by
      rw [show H' = Eᵀ * H * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        hE_det, hH_det]; norm_num
    have hE_u : E.det.natAbs = 1 := by rw [hE_det]; decide
    have hmin_H' : ∀ w : Fin 3 → ℤ, w ≠ 0 → 1 ≤ w ⬝ᵥ H'.mulVec w := by
      intro w hw
      have hEw : E.mulVec w ≠ 0 := fun h0 => hw <| by
        have h := congr_arg (E.det • E.adjugate).mulVec h0
        rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod E hE_u).2,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      rw [show H' = Eᵀ * H * E from rfl, quad_cong_vec]
      have := hmin_H _ hEw; rw [hH00_1] at this; exact this
    let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => H' i.succ j.succ
    have hB_sym : Bᵀ = B := by
      ext i j
      exact congr_fun (congr_fun hH'_sym i.succ) j.succ
    have hB_det : B.det = 6 := by
      have hd : H'.det = 1 * B.det := by
        rw [Matrix.det_fin_three, Matrix.det_fin_two]
        simp [B, hH'00, hH'01, hH'02, hH'10, hH'20]
      linarith
    have hB00_pos : 0 < B 0 0 := by
      have := hmin_H' ![0, 1, 0] (fun h => by have := congr_fun h 1; norm_num at this)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at this
      change 0 < H' 1 1; linarith
    have hB11_pos : 0 < B 1 1 := by
      have := hmin_H' ![0, 0, 1] (fun h => by have := congr_fun h 2; norm_num at this)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at this
      change 0 < H' 2 2; linarith
    obtain ⟨V, hVdet, hVpos, _, hVred, hV01, hVdet_eq, hVbd⟩ :=
      binary_gauss_reduce B hB_sym hB00_pos hB11_pos (by rw [hB_det]; norm_num)
    set B' := Vᵀ * B * V
    have hB'00_le2 : B' 0 0 ≤ 2 := by rw [hB_det] at hVbd; nlinarith
    have hB'00_cases : B' 0 0 = 1 ∨ B' 0 0 = 2 := by omega
    let W : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, V 0 0, V 0 1; 0, V 1 0, V 1 1]
    have hW_det : W.det.natAbs = 1 := by rw [block_diag_embed_det]; exact hVdet
    let P : Matrix (Fin 3) (Fin 3) ℤ := U * E * W
    have hP_det : P.det.natAbs = 1 := by
      simp only [P, Matrix.det_mul, hU_det, hE_det, one_mul]; exact hW_det
    have hQ_eq : Pᵀ * G * P = Wᵀ * H' * W := by
      simp [P, H', H, Matrix.transpose_mul, Matrix.mul_assoc]
    have hQsub : ∀ i j : Fin 2, (Pᵀ * G * P) i.succ j.succ = B' i j := by
      intro i j
      rw [hQ_eq]
      fin_cases i <;> fin_cases j <;>
        (simp only [B', Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two];
         simp [W, B, Fin.sum_univ_three, hH'10, hH'20])
    rcases hB'00_cases with h1 | h2
    · -- Rule out diag(1, 1, 6) via the mod-3 isotropic-outside-radical invariant
      have hB'01 : B' 0 1 = 0 := by
        have hle : |B' 0 1| ≤ 0 := by rw [h1] at hVred; omega
        exact abs_nonpos_iff.mp hle
      have hB'11 : B' 1 1 = 6 := by
        rw [Matrix.det_fin_two, ← hV01, h1, hB'01, hB_det] at hVdet_eq; omega
      have hP_diag : Pᵀ * G * P = Matrix.diagonal ![1, 1, 6] := by
        ext i j; fin_cases i <;> fin_cases j
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'00, hH'01, hH'02]
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
        · simpa [h1] using hQsub 0 0
        · simpa [hB'01] using hQsub 0 1
        · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
        · simpa [← hV01, hB'01] using hQsub 1 0
        · simpa [hB'11] using hQsub 1 1
      exfalso
      obtain ⟨v, hvdvd, hnotrad⟩ := hmod3
      let Pinv : Matrix (Fin 3) (Fin 3) ℤ := P.det • P.adjugate
      have hPPinv := (mul_adj_eq_one_of_unimod P hP_det).1
      let w : Fin 3 → ℤ := Pinv.mulVec v
      have hPw : P.mulVec w = v := by
        rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
      have hquad : w 0 ^ 2 + w 1 ^ 2 + 6 * w 2 ^ 2 = v ⬝ᵥ G.mulVec v := by
        have h1' : w ⬝ᵥ (Pᵀ * G * P).mulVec w = v ⬝ᵥ G.mulVec v := by
          rw [quad_cong_vec, hPw]
        rw [hP_diag] at h1'
        rw [← h1']
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      have h3w01 : (3 : ℤ) ∣ w 0 ∧ (3 : ℤ) ∣ w 1 := by
        rw [← hquad] at hvdvd
        have h0c : w 0 % 3 = 0 ∨ w 0 % 3 = 1 ∨ w 0 % 3 = 2 := by omega
        have h1c : w 1 % 3 = 0 ∨ w 1 % 3 = 1 ∨ w 1 % 3 = 2 := by omega
        rcases h0c with h0 | h0 | h0 <;> rcases h1c with h1' | h1' | h1'
        · exact ⟨by omega, by omega⟩
        all_goals
          have hs0 : (w 0 ^ 2) % 3 = (w 0 % 3) ^ 2 % 3 := by rw [sq, Int.mul_emod, ← sq]
          have hs1 : (w 1 ^ 2) % 3 = (w 1 % 3) ^ 2 % 3 := by rw [sq, Int.mul_emod, ← sq]
          rw [h0] at hs0; rw [h1'] at hs1; norm_num at hs0 hs1; omega
      have h3rad : ∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i := by
        have hG_eq : G.mulVec v = Pinvᵀ.mulVec ((Matrix.diagonal ![1, 1, 6]).mulVec w) := by
          have hPinvT_PT : Pinvᵀ * Pᵀ = 1 := by
            rw [← Matrix.transpose_mul, hPPinv, Matrix.transpose_one]
          have hmat : Pinvᵀ * (Pᵀ * G * P) * Pinv = G := by
            calc Pinvᵀ * (Pᵀ * G * P) * Pinv
                = (Pinvᵀ * Pᵀ) * G * (P * Pinv) := by simp only [Matrix.mul_assoc]
              _ = 1 * G * 1 := by rw [hPinvT_PT, hPPinv]
              _ = G := by simp
          rw [← hP_diag, show w = Pinv.mulVec v from rfl, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hmat]
        rw [hG_eq]
        intro i
        have hdw : ∀ j : Fin 3, (3 : ℤ) ∣ ((Matrix.diagonal ![1, 1, 6]).mulVec w) j := by
          intro j; fin_cases j
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h3w01.1
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h3w01.2
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; exact ⟨2 * w 2, by ring⟩
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdw j) _
      exact hnotrad h3rad
    · -- Winning case: diag(1, 2, 3)!
      have hB'01_cases : B' 0 1 = -1 ∨ B' 0 1 = 0 ∨ B' 0 1 = 1 := by
        have hle : |B' 0 1| ≤ 1 := by rw [h2] at hVred; omega
        rw [abs_le] at hle; omega
      have hB'01 : B' 0 1 = 0 := by
        rw [Matrix.det_fin_two, ← hV01, h2, hB_det] at hVdet_eq
        rcases hB'01_cases with h | h | h
        · rw [h] at hVdet_eq; omega
        · exact h
        · rw [h] at hVdet_eq; omega
      have hB'11 : B' 1 1 = 3 := by
        rw [Matrix.det_fin_two, ← hV01, h2, hB'01, hB_det] at hVdet_eq; omega
      refine ⟨P, hP_det, ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'00, hH'01, hH'02]
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'01, hH'02]
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
      · simpa [h2] using hQsub 0 0
      · simpa [hB'01] using hQsub 0 1
      · rw [hQ_eq]; simp [W, Matrix.mul_apply, Fin.sum_univ_three, hH'10, hH'20]
      · simpa [← hV01, hB'01] using hQsub 1 0
      · simpa [hB'11] using hQsub 1 1
  · -- Case m = 2: ruled out since every det = 6 ternary form with m₁ = 2 is even-valued
    exfalso
    have hH00_2 : H 0 0 = 2 := by rw [hH00, hm2]; norm_num
    have hH_min2 : ∀ w : Fin 3 → ℤ, w ≠ 0 → 2 ≤ w ⬝ᵥ H.mulVec w := by
      intro w hw; have := hmin_H w hw; rw [hH00_2] at this; exact this
    have hH_even : ∀ w : Fin 3 → ℤ, (w ⬝ᵥ H.mulVec w) % 2 = 0 := by
      by_cases hdiv : (2 : ℤ) ∣ H 0 1 ∧ (2 : ℤ) ∣ H 0 2
      · exact even_of_two_orth_split H hH_sym hH00_2 hdiv.1 hdiv.2 hH_det hH_min2
      · exact even_of_two_odd_split H hH_sym hH00_2 hdiv hH_det hH_min2
    obtain ⟨v, hv_odd⟩ := hodd
    let w := (U.det • U.adjugate).mulVec v
    have hUw : U.mulVec w = v := by
      rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod U hU_u).1, Matrix.one_mulVec]
    have hev := hH_even w
    rw [show H = Uᵀ * G * U from rfl, quad_cong_vec, hUw] at hev
    omega

/-! ### Part 3: Ankeny `det = 6` Gram Matrix Construction for `M ≡ 11 (mod 24)` -/

private lemma exists_prime_ankeny_123 (M : ℕ) (h24 : M % 24 = 11) :
    ∃ q : ℕ, Nat.Prime q ∧ 24 * M < q ∧ q % 24 = 1 ∧ q % M = M - 6 := by
  have hM_ge : 11 ≤ M := by omega
  have hcop : Nat.Coprime 24 M := by
    rw [Nat.Coprime, Nat.gcd_rec 24 M, h24]; decide
  let crt := Nat.chineseRemainder hcop 1 (M - 6)
  let r := crt.val
  have hr24 : r % 24 = 1 := crt.property.1
  have hrM : r % M = M - 6 := by
    have := crt.property.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : M - 6 < M)] at this
    exact this
  let N := 24 * M
  have hN_ne : N ≠ 0 := by omega
  have hcop_rN : Nat.Coprime r N := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 24 r, hr24]; decide
    · have h6 : Nat.gcd 6 M = 1 := by
        have hM2 : M % 2 = 1 := by omega
        have hM3 : M % 3 = 2 := by omega
        have hc2 : Nat.Coprime 2 M := by rw [Nat.Coprime, Nat.gcd_rec 2 M, hM2]; decide
        have hc3 : Nat.Coprime 3 M := by rw [Nat.Coprime, Nat.gcd_rec 3 M, hM3]; decide
        simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hc2.mul_left hc3
      have hgcd_rM : Nat.gcd r M = Nat.gcd (M - 6) M := by
        rw [Nat.gcd_comm r M, Nat.gcd_rec M r, hrM]
      rw [Nat.Coprime, hgcd_rM]
      have hgd : Nat.gcd (M - 6) M = Nat.gcd 6 M := by
        have hM1 : M = 6 + (M - 6) := by omega
        have hM2 : M = (M - 6) + 6 := by omega
        have h1 : Nat.gcd (M - 6) M = Nat.gcd (M - 6) 6 := by
          calc Nat.gcd (M - 6) M = Nat.gcd (M - 6) (6 + (M - 6)) := by rw [← hM1]
            _ = Nat.gcd (M - 6) 6 := Nat.gcd_add_self_right (M - 6) 6
        have h2 : Nat.gcd 6 M = Nat.gcd 6 (M - 6) := by
          calc Nat.gcd 6 M = Nat.gcd 6 ((M - 6) + 6) := by rw [← hM2]
            _ = Nat.gcd 6 (M - 6) := Nat.gcd_add_self_right 6 (M - 6)
        rw [h1, h2, Nat.gcd_comm]
      rw [hgd, h6]
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (24 * M) hN_ne hcop_rN
  have hq24 : q % 24 = 1 := by
    calc q % 24 = r % 24 := hq_mod.of_dvd ⟨M, by ring⟩
      _ = 1 := hr24
  have hqM : q % M = M - 6 := by
    calc q % M = r % M := hq_mod.of_dvd ⟨24, by ring⟩
      _ = M - 6 := hrM
  exact ⟨q, hq_prime, hq_gt, hq24, hqM⟩

/-- **Unconditional Regularity Theorem for `X² + 2Y² + 3Z²` on `M ≡ 11 (mod 24)`**:
Every natural number `M` with `M % 24 = 11` is representable as `X² + 2Y² + 3Z²` over `ℤ`. -/
theorem regular_1_2_3_of_mod_24 (M : ℕ) (h24 : M % 24 = 11) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = (M : ℤ) := by
  obtain ⟨q, hq_prime, hq_gt, hq24, hqM⟩ := exists_prime_ankeny_123 M h24
  have hM_pos : 0 < M := by omega
  have hM_odd_n : M % 2 = 1 := by omega
  have hM_odd : Odd M := Nat.odd_iff.mpr hM_odd_n
  have hM_mod4 : M % 4 = 3 := by omega
  have hM_mod8 : M % 8 = 3 := by omega
  have hM_mod3 : M % 3 = 2 := by omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hq_mod4 : q % 4 = 1 := by omega
  have hq_mod8 : q % 8 = 1 := by omega
  have hq_mod3 : q % 3 = 1 := by omega
  -- Compute Jacobi symbol J(-6*M, q) = 1
  have hJ_M_q : jacobiSym (M : ℤ) q = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hM_odd hq_mod4]
    have hq_eq_neg6 : (q : ℤ) ≡ -6 [ZMOD M] := by
      rw [Int.modEq_iff_dvd]
      have hdiv := Nat.div_add_mod q M
      rw [hqM] at hdiv
      refine ⟨-((q / M + 1 : ℕ) : ℤ), ?_⟩
      have hdivz : (M : ℤ) * ((q / M : ℕ) : ℤ) + ((M : ℤ) - 6) = (q : ℤ) := by
        have hc : ((M * (q / M) + (M - 6) : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hdiv
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ M)] at hc
        simpa using hc
      simp only [Nat.cast_add, Nat.cast_one]
      linarith
    rw [jacobiSym.mod_left' hq_eq_neg6]
    have hsplit : (-6 : ℤ) = (-1) * 2 * 3 := by norm_num
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hM_odd, ZMod.χ₄_nat_mod_four, hM_mod4,
      jacobiSym.at_two hM_odd, ZMod.χ₈_nat_mod_eight, hM_mod8]
    have hJ3M : jacobiSym (3 : ℤ) M = 1 := by
      have hqr := jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) hM_mod4
      simp only [Nat.cast_ofNat] at hqr
      rw [hqr]
      have hM3z : (M : ℤ) ≡ 2 [ZMOD (3 : ℤ)] := by rw [Int.modEq_iff_dvd]; omega
      rw [jacobiSym.mod_left' hM3z]
      norm_num [jacobiSym]
    rw [hJ3M]; decide
  have hJ_neg6_q : jacobiSym (-6 : ℤ) q = 1 := by
    have hsplit : (-6 : ℤ) = (-1) * 2 * 3 := by norm_num
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq_mod4,
      jacobiSym.at_two hq_odd, ZMod.χ₈_nat_mod_eight, hq_mod8]
    have hJ3q : jacobiSym (3 : ℤ) q = 1 := by
      have hqr := (jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hq_mod4).symm
      simp only [Nat.cast_ofNat] at hqr
      rw [← hqr]
      have hq3z : (q : ℤ) ≡ 1 [ZMOD (3 : ℤ)] := by rw [Int.modEq_iff_dvd]; omega
      rw [jacobiSym.mod_left' hq3z]
      norm_num [jacobiSym]
    rw [hJ3q]; decide
  have hJ_prod : jacobiSym (-6 * (M : ℤ)) q = 1 := by
    rw [jacobiSym.mul_left, hJ_neg6_q, hJ_M_q]; norm_num
  -- Extract b : ℤ with q ∣ M * b^2 + 6
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hM_ne0 : (M : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ M := (ZMod.natCast_eq_zero_iff M q).mp h0
    have := Nat.le_of_dvd hM_pos hd
    omega
  have hneg6M_ne0 : ((-6 * (M : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have h6_ne0 : (6 : ZMod q) ≠ 0 := by
      intro h6
      have hd : q ∣ 6 := (ZMod.natCast_eq_zero_iff 6 q).mp (by simpa using h6)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hm : (-6 : ZMod q) * (M : ZMod q) = 0 := by simpa using h0
    rcases mul_eq_zero.mp hm with h1 | h2
    · exact h6_ne0 (neg_eq_zero.mp h1)
    · exact hM_ne0 h2
  have hsq : IsSquare ((-6 * (M : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ_prod
    exact (legendreSym.eq_one_iff q hneg6M_ne0).mp hJ_prod
  obtain ⟨r0, hr0⟩ := hsq
  let bz : ZMod q := r0 * (M : ZMod q)⁻¹
  have hbz : (M : ZMod q) * bz ^ 2 + (6 : ZMod q) = 0 := by
    have hr2 : r0 * r0 = (-6 : ZMod q) * (M : ZMod q) := by simpa using hr0.symm
    have hcalc : (M : ZMod q) * bz ^ 2 = -6 := by
      dsimp only [bz]
      calc (M : ZMod q) * (r0 * (M : ZMod q)⁻¹) ^ 2
          = (M : ZMod q) * (r0 * r0) * ((M : ZMod q)⁻¹ * (M : ZMod q)⁻¹) := by ring
        _ = (-6 : ZMod q) * ((M : ZMod q) * (M : ZMod q)⁻¹) * ((M : ZMod q) * (M : ZMod q)⁻¹) := by
              rw [hr2]; ring
        _ = -6 := by rw [mul_inv_cancel₀ hM_ne0]; ring
    rw [hcalc]; ring
  let b : ℤ := bz.val
  have hq_dvd : (q : ℤ) ∣ (M : ℤ) * b ^ 2 + 6 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast
    simpa [b] using hbz
  have hM_dvd : (M : ℤ) ∣ (q : ℤ) + 6 := by
    have hdiv := Nat.div_add_mod q M
    rw [hqM] at hdiv
    refine ⟨((q / M + 1 : ℕ) : ℤ), ?_⟩
    have hdivz : (M : ℤ) * ((q / M : ℕ) : ℤ) + ((M : ℤ) - 6) = (q : ℤ) := by
      have hc : ((M * (q / M) + (M - 6) : ℕ) : ℤ) = (q : ℤ) := by exact_mod_cast hdiv
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ M)] at hc
      simpa using hc
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hcop_Mq : IsCoprime (M : ℤ) (q : ℤ) := by
    have hcop_qM : Nat.Coprime q M :=
      hq_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hM_pos hd; omega
    exact (Nat.isCoprime_iff_coprime.mpr hcop_qM.symm)
  have hMq_dvd : (M : ℤ) * (q : ℤ) ∣ (M : ℤ) * b ^ 2 + (q : ℤ) + 6 := by
    refine hcop_Mq.mul_dvd ?_ ?_
    · have : (M : ℤ) * b ^ 2 + (q : ℤ) + 6 = (M : ℤ) * b ^ 2 + ((q : ℤ) + 6) := by ring
      rw [this]; exact dvd_add (dvd_mul_right _ _) hM_dvd
    · have : (M : ℤ) * b ^ 2 + (q : ℤ) + 6 = ((M : ℤ) * b ^ 2 + 6) + (q : ℤ) := by ring
      rw [this]; exact dvd_add hq_dvd (dvd_refl _)
  let c : ℤ := ((M : ℤ) * b ^ 2 + (q : ℤ) + 6) / ((M : ℤ) * (q : ℤ))
  have hc_eq : (M : ℤ) * (q : ℤ) * c = (M : ℤ) * b ^ 2 + (q : ℤ) + 6 :=
    Int.mul_ediv_cancel' hMq_dvd
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(M : ℤ), 0, 1;
       0, (q : ℤ), b;
       1, b, c]
  have hG_sym : Gᵀ = G := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_det : G.det = 6 := by
    rw [Matrix.det_fin_three]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [hc_eq]
  have hG_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v := by
    intro v hv
    have hMz : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hqz : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_prime.pos
    have hquad : (M : ℤ) * (q : ℤ) * (v ⬝ᵥ G.mulVec v) =
        (q : ℤ) * ((M : ℤ) * v 0 + v 2) ^ 2 +
        (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 +
        6 * v 2 ^ 2 := by
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination v 2 ^ 2 * hc_eq
    have hMq_pos : (0 : ℤ) < (M : ℤ) * (q : ℤ) := mul_pos hMz hqz
    have hRHS_pos : 0 < (q : ℤ) * ((M : ℤ) * v 0 + v 2) ^ 2 +
        (M : ℤ) * ((q : ℤ) * v 1 + b * v 2) ^ 2 + 6 * v 2 ^ 2 := by
      by_cases hv2 : v 2 ≠ 0
      · have h6 : 0 < 6 * v 2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hv2]
        nlinarith [sq_nonneg ((M : ℤ) * v 0 + v 2), sq_nonneg ((q : ℤ) * v 1 + b * v 2)]
      · push Not at hv2
        by_cases hv1 : v 1 ≠ 0
        · have h1 : 0 < (M : ℤ) * ((q : ℤ) * v 1) ^ 2 :=
            mul_pos hMz (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hqz) hv1))
          rw [hv2]; norm_num; nlinarith [sq_nonneg ((M : ℤ) * v 0)]
        · push Not at hv1
          have hv0 : v 0 ≠ 0 := fun h0 => hv <| by
            ext i; fin_cases i <;> assumption
          have h0 : 0 < (q : ℤ) * ((M : ℤ) * v 0) ^ 2 :=
            mul_pos hqz (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hMz) hv0))
          rw [hv1, hv2]; norm_num; exact h0
    nlinarith
  have hG_odd : ∃ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 2 = 1 :=
    ⟨![1, 0, 0], by simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; omega⟩
  have hG_mod3 : ∃ v : Fin 3 → ℤ, (3 : ℤ) ∣ (v ⬝ᵥ G.mulVec v) ∧
      ¬ (∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i) := by
    refine ⟨![1, 1, 0], ?_, ?_⟩
    · have : (![1, 1, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 1, 0] = (M : ℤ) + (q : ℤ) := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this]; omega
    · intro hall
      have h0 := hall 0
      have : (G.mulVec ![1, 1, 0]) 0 = (M : ℤ) := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this] at h0; omega
  obtain ⟨P, hP_det, hP_diag⟩ :=
    genus_1_2_3_represents_diag G hG_sym hG_pos hG_det hG_odd hG_mod3
  let w : Fin 3 → ℤ := (P.det • P.adjugate).mulVec ![1, 0, 0]
  have hPw : P.mulVec w = ![1, 0, 0] := by
    rw [Matrix.mulVec_mulVec, (mul_adj_eq_one_of_unimod P hP_det).1, Matrix.one_mulVec]
  refine ⟨w 0, w 1, w 2, ?_⟩
  have heq : w ⬝ᵥ (Pᵀ * G * P).mulVec w = (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] := by
    rw [quad_cong_vec, hPw]
  rw [hP_diag] at heq
  simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
  linarith

/-! ### Part 4: Non-Radical Representation on All Odd Multiples of 3 -/

private lemma exists_prime_ankeny_123_3m0 (m0 : ℕ) (hm0 : m0 % 2 = 1) (hge : 3 ≤ m0) :
    ∃ p : ℕ, Nat.Prime p ∧ 24 * m0 < p ∧
      p % 8 = (if m0 % 8 = 1 ∨ m0 % 8 = 3 then 1 else 5) ∧
      p % (3 * m0) = 3 * m0 - 2 := by
  let r8 : ℕ := if m0 % 8 = 1 ∨ m0 % 8 = 3 then 1 else 5
  have hr8_lt : r8 < 8 := by dsimp [r8]; split_ifs <;> omega
  have hr8_odd : r8 % 2 = 1 := by dsimp [r8]; split_ifs <;> omega
  have hcop : Nat.Coprime 8 (3 * m0) := by
    have h2 : Nat.Coprime 2 (3 * m0) := by
      rw [Nat.Coprime, Nat.gcd_rec 2 (3 * m0)]
      have : (3 * m0) % 2 = 1 := by omega
      rw [this]; decide
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_left 3
  let crt := Nat.chineseRemainder hcop r8 (3 * m0 - 2)
  let r := crt.val
  have hr_8 : r % 8 = r8 := by
    have := crt.property.1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr8_lt] at this
    exact this
  have hr_3m0 : r % (3 * m0) = 3 * m0 - 2 := by
    have := crt.property.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 3 * m0 - 2 < 3 * m0)] at this
    exact this
  let N := 24 * m0
  have hN_ne : N ≠ 0 := by omega
  have hcop_rN : Nat.Coprime r N := by
    rw [show N = 8 * (3 * m0) by ring]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 8 r, hr_8]
      dsimp [r8]; split_ifs <;> decide
    · have hgcd : Nat.gcd r (3 * m0) = Nat.gcd (3 * m0 - 2) (3 * m0) := by
        rw [Nat.gcd_comm r (3 * m0), Nat.gcd_rec (3 * m0) r, hr_3m0]
      rw [Nat.Coprime, hgcd]
      have hsub : 3 * m0 = 2 + (3 * m0 - 2) := by omega
      have h1 : Nat.gcd (3 * m0 - 2) (3 * m0) = Nat.gcd (3 * m0 - 2) 2 := by
        calc Nat.gcd (3 * m0 - 2) (3 * m0)
            = Nat.gcd (3 * m0 - 2) (2 + (3 * m0 - 2)) := by rw [← hsub]
          _ = Nat.gcd (3 * m0 - 2) 2 := Nat.gcd_add_self_right (3 * m0 - 2) 2
      rw [h1, Nat.gcd_comm, Nat.gcd_rec 2 (3 * m0 - 2)]
      have : (3 * m0 - 2) % 2 = 1 := by omega
      rw [this]; decide
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (24 * m0) hN_ne hcop_rN
  have hp_8 : p % 8 = r8 := by
    calc p % 8 = r % 8 := hp_mod.of_dvd ⟨3 * m0, by ring⟩
      _ = r8 := hr_8
  have hp_3m0 : p % (3 * m0) = 3 * m0 - 2 := by
    calc p % (3 * m0) = r % (3 * m0) := hp_mod.of_dvd ⟨8, by ring⟩
      _ = 3 * m0 - 2 := hr_3m0
  exact ⟨p, hp_prime, hp_gt, hp_8, hp_3m0⟩

/-- **Non-Radical Regularity Theorem for `U² + 2W² + 3V²` on All Odd Multiples of 3**:
For every odd natural number `m0`, `3 * m0` is represented as `U² + 2W² + 3V²` over `ℤ`
with `(U, W) ≢ (0, 0) (mod 3)`. -/
theorem regular_1_2_3_of_three_mul_odd (m0 : ℕ) (hm0 : m0 % 2 = 1) :
    ∃ U W V : ℤ, U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 = (3 * m0 : ℤ) ∧
      ¬ ((3 : ℤ) ∣ U ∧ (3 : ℤ) ∣ W) := by
  by_cases h1 : m0 = 1
  · subst h1
    exact ⟨1, 1, 0, by norm_num, by omega⟩
  have hge : 3 ≤ m0 := by omega
  obtain ⟨p, hp_prime, hp_gt, hp_8, hp_3m0⟩ := exists_prime_ankeny_123_3m0 m0 hm0 hge
  have hm0_pos : 0 < m0 := by omega
  have hm0_odd : Odd m0 := Nat.odd_iff.mpr hm0
  have hp_odd : Odd p := Nat.odd_iff.mpr (by split_ifs at hp_8 <;> omega)
  have hp_mod4 : p % 4 = 1 := by split_ifs at hp_8 <;> omega
  have h3m0_nat : 3 * m0 ∣ p + 2 := by
    have hdiv := Nat.div_add_mod p (3 * m0)
    rw [hp_3m0] at hdiv
    refine ⟨p / (3 * m0) + 1, ?_⟩
    have : 3 * m0 * (p / (3 * m0) + 1) = 3 * m0 * (p / (3 * m0)) + 3 * m0 := by ring
    omega
  have hm0_dvd_p2 : (m0 : ℤ) ∣ (p : ℤ) + 2 := by
    exact_mod_cast (dvd_of_mul_left_dvd h3m0_nat)
  have h3m0_dvd_p2 : (3 * (m0 : ℤ)) ∣ (p : ℤ) + 2 := by
    exact_mod_cast h3m0_nat
  have hp_mod3 : p % 3 = 1 := by
    have h3 : 3 ∣ p + 2 := dvd_of_mul_right_dvd h3m0_nat
    omega
  -- Compute Jacobi symbol J(-2 * m0, p) = 1
  have hJ_m0_p : jacobiSym (m0 : ℤ) p = jacobiSym (-2 : ℤ) m0 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm0_odd hp_mod4]
    have hp_eq : (p : ℤ) ≡ -2 [ZMOD (m0 : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨t, ht⟩ := hm0_dvd_p2
      exact ⟨-t, by linarith⟩
    exact jacobiSym.mod_left' hp_eq
  have hJ_neg2_p : jacobiSym (-2 : ℤ) p = jacobiSym (-2 : ℤ) m0 := by
    have hsplit : (-2 : ℤ) = (-1) * 2 := by norm_num
    rw [hsplit, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hp_odd, jacobiSym.at_two hp_odd,
      jacobiSym.at_neg_one hm0_odd, jacobiSym.at_two hm0_odd,
      ZMod.χ₄_nat_mod_four p, ZMod.χ₈_nat_mod_eight p,
      ZMod.χ₄_nat_mod_four m0, ZMod.χ₈_nat_mod_eight m0,
      hp_mod4, hp_8]
    have hm0_cases : m0 % 8 = 1 ∨ m0 % 8 = 3 ∨ m0 % 8 = 5 ∨ m0 % 8 = 7 := by omega
    rcases hm0_cases with h | h | h | h
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
  have hJ_prod : jacobiSym (-2 * (m0 : ℤ)) p = 1 := by
    rw [jacobiSym.mul_left, hJ_neg2_p, hJ_m0_p]
    have hm0_cases : m0 % 8 = 1 ∨ m0 % 8 = 3 ∨ m0 % 8 = 5 ∨ m0 % 8 = 7 := by omega
    have hsplit : (-2 : ℤ) = (-1) * 2 := by norm_num
    rw [hsplit, jacobiSym.mul_left,
      jacobiSym.at_neg_one hm0_odd, jacobiSym.at_two hm0_odd,
      ZMod.χ₄_nat_mod_four m0, ZMod.χ₈_nat_mod_eight m0]
    rcases hm0_cases with h | h | h | h
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 1 := by omega
      rw [h, h4]; decide
    · have h4 : m0 % 4 = 3 := by omega
      rw [h, h4]; decide
  -- Extract b0 : ℤ with p ∣ m0 * b0^2 + 2
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hm0_ne0 : (m0 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ m0 := (ZMod.natCast_eq_zero_iff m0 p).mp h0
    have := Nat.le_of_dvd hm0_pos hd
    omega
  have hneg2m0_ne0 : ((-2 * (m0 : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hm : (-2 : ZMod p) * (m0 : ZMod p) = 0 := by simpa using h0
    rcases mul_eq_zero.mp hm with h_1 | h_2
    · exact h2_ne0 (neg_eq_zero.mp h_1)
    · exact hm0_ne0 h_2
  have hsq : IsSquare ((-2 * (m0 : ℤ) : ℤ) : ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ_prod
    exact (legendreSym.eq_one_iff p hneg2m0_ne0).mp hJ_prod
  obtain ⟨r0, hr0⟩ := hsq
  let bz : ZMod p := r0 * (m0 : ZMod p)⁻¹
  have hbz : (m0 : ZMod p) * bz ^ 2 + (2 : ZMod p) = 0 := by
    have hr2 : r0 * r0 = (-2 : ZMod p) * (m0 : ZMod p) := by simpa using hr0.symm
    have hcalc : (m0 : ZMod p) * bz ^ 2 = -2 := by
      dsimp only [bz]
      calc (m0 : ZMod p) * (r0 * (m0 : ZMod p)⁻¹) ^ 2
          = (m0 : ZMod p) * (r0 * r0) * ((m0 : ZMod p)⁻¹ * (m0 : ZMod p)⁻¹) := by ring
        _ = (-2 : ZMod p) * ((m0 : ZMod p) * (m0 : ZMod p)⁻¹) *
              ((m0 : ZMod p) * (m0 : ZMod p)⁻¹) := by rw [hr2]; ring
        _ = -2 := by rw [mul_inv_cancel₀ hm0_ne0]; ring
    rw [hcalc]; ring
  let b0 : ℤ := bz.val
  have hp_dvd_b0 : (p : ℤ) ∣ (m0 : ℤ) * b0 ^ 2 + 2 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
    push_cast
    simpa [b0] using hbz
  -- Lift b0 mod p to b divisible by 3 (since p % 3 = 1)
  let b : ℤ :=
    if b0 % 3 = 0 then b0 else if b0 % 3 = 1 then b0 + 2 * (p : ℤ) else b0 + (p : ℤ)
  have hb_mod3 : (3 : ℤ) ∣ b := by
    dsimp [b]; split_ifs <;> omega
  have hp_dvd_b : (p : ℤ) ∣ (m0 : ℤ) * b ^ 2 + 2 := by
    have hdiff : (p : ℤ) ∣ b - b0 := by
      dsimp [b]; split_ifs
      · exact ⟨0, by ring⟩
      · exact ⟨2, by ring⟩
      · exact ⟨1, by ring⟩
    obtain ⟨t, ht⟩ := hdiff
    have hb_eq : b = b0 + (p : ℤ) * t := by linarith
    rw [hb_eq]
    have hexp : (m0 : ℤ) * (b0 + (p : ℤ) * t) ^ 2 + 2 =
        ((m0 : ℤ) * b0 ^ 2 + 2) + (p : ℤ) * ((m0 : ℤ) * (2 * b0 * t + (p : ℤ) * t ^ 2)) := by
      ring
    rw [hexp]
    exact dvd_add hp_dvd_b0 (dvd_mul_right _ _)
  have hcop_3m0_p : IsCoprime (3 * (m0 : ℤ)) (p : ℤ) := by
    have hcop_p_3m0 : Nat.Coprime p (3 * m0) :=
      hp_prime.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd (by omega : 0 < 3 * m0) hd; omega
    exact Nat.isCoprime_iff_coprime.mpr hcop_p_3m0.symm
  have hdvd_num : (3 * (m0 : ℤ)) * (p : ℤ) ∣ (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 := by
    refine hcop_3m0_p.mul_dvd ?_ ?_
    · obtain ⟨b', hb'⟩ := hb_mod3
      have hrewrite : (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 =
          (3 * (m0 : ℤ)) * (3 * b' ^ 2) + ((p : ℤ) + 2) := by rw [hb']; ring
      rw [hrewrite]
      exact dvd_add (dvd_mul_right _ _) h3m0_dvd_p2
    · have hrewrite : (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 =
          ((m0 : ℤ) * b ^ 2 + 2) + (p : ℤ) := by ring
      rw [hrewrite]
      exact dvd_add hp_dvd_b (dvd_refl _)
  let c : ℤ := ((m0 : ℤ) * b ^ 2 + (p : ℤ) + 2) / (3 * (m0 : ℤ) * (p : ℤ))
  have hc_eq : 3 * (m0 : ℤ) * (p : ℤ) * c = (m0 : ℤ) * b ^ 2 + (p : ℤ) + 2 :=
    Int.mul_ediv_cancel' hdvd_num
  let G : Matrix (Fin 3) (Fin 3) ℤ :=
    !![3 * (m0 : ℤ), 0, 1;
       0, 3 * (p : ℤ), b;
       1, b, c]
  have hG_sym : Gᵀ = G := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hG_det : G.det = 6 := by
    rw [Matrix.det_fin_three]
    simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [hc_eq]
  have hG_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v := by
    intro v hv
    have hm0z : (0 : ℤ) < (m0 : ℤ) := by exact_mod_cast hm0_pos
    have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_prime.pos
    have hquad : 3 * (m0 : ℤ) * (p : ℤ) * (v ⬝ᵥ G.mulVec v) =
        (p : ℤ) * (3 * (m0 : ℤ) * v 0 + v 2) ^ 2 +
        (m0 : ℤ) * (3 * (p : ℤ) * v 1 + b * v 2) ^ 2 +
        2 * v 2 ^ 2 := by
      simp only [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination v 2 ^ 2 * hc_eq
    have hden_pos : (0 : ℤ) < 3 * (m0 : ℤ) * (p : ℤ) := by positivity
    have hRHS_pos : 0 < (p : ℤ) * (3 * (m0 : ℤ) * v 0 + v 2) ^ 2 +
        (m0 : ℤ) * (3 * (p : ℤ) * v 1 + b * v 2) ^ 2 + 2 * v 2 ^ 2 := by
      by_cases hv2 : v 2 ≠ 0
      · have h2 : 0 < 2 * v 2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hv2]
        nlinarith [sq_nonneg (3 * (m0 : ℤ) * v 0 + v 2),
          sq_nonneg (3 * (p : ℤ) * v 1 + b * v 2)]
      · push Not at hv2
        by_cases hv1 : v 1 ≠ 0
        · have h1 : 0 < (m0 : ℤ) * (3 * (p : ℤ) * v 1) ^ 2 :=
            mul_pos hm0z (sq_pos_of_ne_zero (mul_ne_zero (by omega) hv1))
          rw [hv2]; norm_num; nlinarith [sq_nonneg (3 * (m0 : ℤ) * v 0)]
        · push Not at hv1
          have hv0 : v 0 ≠ 0 := fun h0 => hv <| by
            ext i; fin_cases i <;> assumption
          have h0 : 0 < (p : ℤ) * (3 * (m0 : ℤ) * v 0) ^ 2 :=
            mul_pos hpz (sq_pos_of_ne_zero (mul_ne_zero (by omega) hv0))
          rw [hv1, hv2]; norm_num; exact h0
    nlinarith
  have hG_odd : ∃ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 2 = 1 :=
    ⟨![1, 0, 0], by simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; omega⟩
  have hG_mod3 : ∃ v : Fin 3 → ℤ, (3 : ℤ) ∣ (v ⬝ᵥ G.mulVec v) ∧
      ¬ (∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i) := by
    refine ⟨![1, 0, 0], ?_, ?_⟩
    · have : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] = 3 * (m0 : ℤ) := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this]; exact dvd_mul_right 3 _
    · intro hall
      have h2 := hall 2
      have : (G.mulVec ![1, 0, 0]) 2 = 1 := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [this] at h2; omega
  obtain ⟨P, hP_det, hP_diag⟩ :=
    genus_1_2_3_represents_diag G hG_sym hG_pos hG_det hG_odd hG_mod3
  let Q : Matrix (Fin 3) (Fin 3) ℤ := P.det • P.adjugate
  have hPQ : P * Q = 1 ∧ Q * P = 1 := mul_adj_eq_one_of_unimod P hP_det
  let w : Fin 3 → ℤ := Q.mulVec ![1, 0, 0]
  have hPw : P.mulVec w = ![1, 0, 0] := by
    rw [Matrix.mulVec_mulVec, hPQ.1, Matrix.one_mulVec]
  refine ⟨w 0, w 1, w 2, ?_, ?_⟩
  · have heq : w ⬝ᵥ (Pᵀ * G * P).mulVec w =
        (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ G.mulVec ![1, 0, 0] := by
      rw [quad_cong_vec, hPw]
    rw [hP_diag] at heq
    simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    linarith
  · intro ⟨h3u, h3w⟩
    have hdiag_vec : Pᵀ.mulVec (G.mulVec ![1, 0, 0]) =
        (Matrix.diagonal ![1, 2, 3]).mulVec w := by
      have h := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M.mulVec w) hP_diag
      rw [← Matrix.mulVec_mulVec, hPw, ← Matrix.mulVec_mulVec] at h
      exact h
    have hinv : Qᵀ * Pᵀ = 1 := by
      rw [← Matrix.transpose_mul, hPQ.1, Matrix.transpose_one]
    have hGe0 : G.mulVec ![1, 0, 0] =
        Qᵀ.mulVec ((Matrix.diagonal ![1, 2, 3]).mulVec w) := by
      have h := congr_arg Qᵀ.mulVec hdiag_vec
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h
      exact h
    have h3_dw : ∀ j : Fin 3, (3 : ℤ) ∣ ((Matrix.diagonal ![1, 2, 3]).mulVec w) j := by
      intro j
      fin_cases j
      · simpa [Matrix.mulVec_diagonal] using h3u
      · simpa [Matrix.mulVec_diagonal] using dvd_mul_of_dvd_right h3w 2
      · simp [Matrix.mulVec_diagonal]
    have h3_2 : (3 : ℤ) ∣ (G.mulVec ![1, 0, 0]) 2 := by
      rw [hGe0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_right (h3_dw 0) _) (dvd_mul_of_dvd_right (h3_dw 1) _))
        (dvd_mul_of_dvd_right (h3_dw 2) _)
    have hval : (G.mulVec ![1, 0, 0]) 2 = 1 := by
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hval] at h3_2
    omega

end ClassicalNumberTheory
