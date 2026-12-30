module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic

/-!
# Real-Free Unimodular Reduction and 3D Hermite Bound over `ℤ`

Provides pure-integer foundations for ternary quadratic forms without real analysis,
Minkowski's convex body theorem, or PID module splitting:
- `modEq_coprime_left`: congruence preserves coprimality.
- `binary_gauss_reduce`: 2D Gauss reduction yielding `3 * a'² ≤ 4 * det B`.
- `unimodular_two_exists_orthonormal`: every positive-definite symmetric `2 × 2`
  integer matrix of determinant `1` is unimodularly congruent to `1`.
- `primitive_vec_extend_sl3`: explicit Bézout extension of a primitive `ℤ³` vector
  to a matrix in `SL(3, ℤ)`.
- `exists_min_quad_val`: existence of a primitive minimizer for a positive-definite
  integral ternary form.
- `hermite_three_bound`: elementary 3D Hermite bound `27 * m₁³ ≤ 64 * det H` via
  2D Gauss reduction on the scaled Schur complement.
- `unimodular_three_exists_orthonormal` and `unimodular_three_represents_sq`:
  every positive-definite symmetric `3 × 3` integer matrix of determinant `1` is
  unimodularly congruent to `1`, hence represents every vector value as a sum of
  three integer squares.
-/

@[expose] public section

namespace ClassicalNumberTheory

open Matrix

/-- Two integers congruent modulo `m` are simultaneously coprime to `m`. -/
lemma modEq_coprime_left {a b m : ℕ} (h : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  change Nat.gcd a m = 1 ↔ Nat.gcd b m = 1
  rw [Nat.ModEq] at h
  rw [Nat.gcd_comm a m, Nat.gcd_rec m a, h, ← Nat.gcd_rec m b, Nat.gcd_comm m b]

private lemma binary_gauss_reduce_aux :
    ∀ n : ℕ, ∀ B : Matrix (Fin 2) (Fin 2) ℤ,
      2 * (B 0 0 + B 1 1).toNat + (if B 0 0 > B 1 1 then 1 else 0) = n →
      B 0 1 = B 1 0 →
      0 < B 0 0 → 0 < B 1 1 →
      0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 →
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧
        0 < (Uᵀ * B * U) 0 0 ∧
        (Uᵀ * B * U) 0 0 ≤ (Uᵀ * B * U) 1 1 ∧
        2 * |(Uᵀ * B * U) 0 1| ≤ (Uᵀ * B * U) 0 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hn hsym ha hc hdet
    set a := B 0 0
    set b := B 0 1
    set c := B 1 1
    have hb_eq : B 1 0 = b := hsym.symm
    have hdet' : 0 < a * c - b * b := by simpa [a, b, c, hb_eq] using hdet
    by_cases hswap : a > c
    · let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
      let B' : Matrix (Fin 2) (Fin 2) ℤ := Sᵀ * B * S
      have hB'00 : B' 0 0 = c := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, c]
      have hB'11 : B' 1 1 = a := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, a]
      have hB'01 : B' 0 1 = b := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, hb_eq]
      have hB'10 : B' 1 0 = b := by simp [B', S, Matrix.mul_apply, Fin.sum_univ_two, b]
      have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
        rw [hB'00, hB'11]
        have hnot : ¬ (c > a) := by omega
        simp only [hnot, hswap, ↓reduceIte] at hn ⊢
        omega
      obtain ⟨U', hU'det, h1, h2, h3⟩ :=
        ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by omega) (by omega)
          (by rw [hB'00, hB'11, hB'01, hB'10]; linarith)
      refine ⟨S * U', ?_, ?_, ?_, ?_⟩
      · have hSdet : S.det = -1 := by simp [S, Matrix.det_fin_two]
        rw [Matrix.det_mul, hSdet, neg_one_mul, Int.natAbs_neg]; exact hU'det
      all_goals
        have hcong : (S * U')ᵀ * B * (S * U') = U'ᵀ * B' * U' := by
          simp [B', Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hcong]
        first | exact h1 | exact h2 | exact h3
    · have hac : a ≤ c := le_of_not_gt hswap
      by_cases hred : 2 * |b| ≤ a
      · exact ⟨1, by simp, by simpa using ha, by simpa using hac, by simpa using hred⟩
      · push Not at hred
        have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hred; omega
        let s : ℤ := if 0 < b then -1 else 1
        have hsb : s * b = -|b| := by
          by_cases hbp : 0 < b
          · simp [s, hbp, abs_of_pos hbp]
          · have hbn : b < 0 := lt_of_le_of_ne (le_of_not_gt hbp) hb0
            simp [s, hbp, abs_of_neg hbn]
        have hs2 : s * s = 1 := by by_cases hbp : 0 < b <;> simp [s, hbp]
        let E : Matrix (Fin 2) (Fin 2) ℤ := !![1, s; 0, 1]
        let B' : Matrix (Fin 2) (Fin 2) ℤ := Eᵀ * B * E
        have hB'00 : B' 0 0 = a := by simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a]
        have hB'01 : B' 0 1 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b]; ring
        have hB'10 : B' 1 0 = s * a + b := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, hb_eq]
        have hB'11 : B' 1 1 = a + 2 * s * b + c := by
          simp [B', E, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, hb_eq]
          have : s ^ 2 = 1 := by rw [sq]; exact hs2
          linear_combination a * this
        have hdetB' : 0 < B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 := by
          rw [hB'00, hB'11, hB'01, hB'10]
          have hsq : (s * a + b) * (s * a + b) = a * a + 2 * s * a * b + b * b := by
            linear_combination a * a * hs2
          linarith
        have hB'11_pos : 0 < B' 1 1 := by
          have hsq : 0 ≤ B' 0 1 * B' 1 0 := by rw [hB'10, ← hB'01]; exact mul_self_nonneg _
          have : 0 < a * B' 1 1 := by rw [← hB'00]; linarith
          nlinarith
        have hB'11_lt : B' 1 1 < c := by
          rw [hB'11]
          have : 2 * s * b = -2 * |b| := by linarith
          linarith
        have hlt : 2 * (B' 0 0 + B' 1 1).toNat + (if B' 0 0 > B' 1 1 then 1 else 0) < n := by
          rw [hB'00]
          simp only [hswap, ↓reduceIte] at hn
          split_ifs <;> omega
        obtain ⟨U', hU'det, h1, h2, h3⟩ :=
          ih _ hlt B' rfl (by rw [hB'01, hB'10]) (by rw [hB'00]; exact ha) hB'11_pos hdetB'
        refine ⟨E * U', ?_, ?_, ?_, ?_⟩
        · have hEdet : E.det = 1 := by simp [E, Matrix.det_fin_two]
          rw [Matrix.det_mul, hEdet, one_mul]; exact hU'det
        all_goals
          have hcong : (E * U')ᵀ * B * (E * U') = U'ᵀ * B' * U' := by
            simp [B', Matrix.transpose_mul, Matrix.mul_assoc]
          rw [hcong]
          first | exact h1 | exact h2 | exact h3

/-- **2D Gauss Reduction**: every positive-definite symmetric `2 × 2` integer matrix `B`
is unimodularly congruent to a reduced matrix `B' = Uᵀ B U` satisfying
`0 < B' 0 0 ≤ B' 1 1`, `2 * |B' 0 1| ≤ B' 0 0`, and `3 * (B' 0 0)² ≤ 4 * det B`. -/
theorem binary_gauss_reduce (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : Bᵀ = B) (ha : 0 < B 0 0) (hc : 0 < B 1 1) (hdet : 0 < B.det) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧
      0 < (Uᵀ * B * U) 0 0 ∧
      (Uᵀ * B * U) 0 0 ≤ (Uᵀ * B * U) 1 1 ∧
      2 * |(Uᵀ * B * U) 0 1| ≤ (Uᵀ * B * U) 0 0 ∧
      (Uᵀ * B * U) 0 1 = (Uᵀ * B * U) 1 0 ∧
      (Uᵀ * B * U).det = B.det ∧
      3 * ((Uᵀ * B * U) 0 0) ^ 2 ≤ 4 * B.det := by
  have h01 : B 0 1 = B 1 0 := by
    have := congr_fun (congr_fun hsym 1) 0
    simpa [Matrix.transpose_apply] using this
  have hdet' : 0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 := by rwa [Matrix.det_fin_two] at hdet
  obtain ⟨U, hUdet, hpos, hle, hred⟩ := binary_gauss_reduce_aux _ B rfl h01 ha hc hdet'
  set B' := Uᵀ * B * U
  have hsym' : B'ᵀ = B' := by simp [B', Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have h01' : B' 0 1 = B' 1 0 := by
    have := congr_fun (congr_fun hsym' 1) 0
    simpa [Matrix.transpose_apply] using this
  have hdet_eq : B'.det = B.det := by
    rw [show B' = Uᵀ * B * U from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have : U.det = 1 ∨ U.det = -1 := by omega
    rcases this with h | h <;> simp [h]
  have hbound : 3 * (B' 0 0) ^ 2 ≤ 4 * B.det := by
    have hb2 : 4 * (B' 0 1) ^ 2 ≤ (B' 0 0) ^ 2 := by
      have h1 : (2 * |B' 0 1|) ^ 2 ≤ (B' 0 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hred 2
      have h2 : |B' 0 1| ^ 2 = (B' 0 1) ^ 2 := sq_abs _
      nlinarith
    have hdet_b' : B' 0 0 * B' 1 1 - (B' 0 1) ^ 2 = B.det := by
      rw [← hdet_eq, Matrix.det_fin_two, ← h01']; ring
    nlinarith
  exact ⟨U, hUdet, hpos, hle, hred, h01', hdet_eq, hbound⟩

/-- Every positive-definite symmetric `2 × 2` integer matrix of determinant `1`
is unimodularly congruent to the identity matrix `1`. -/
theorem unimodular_two_exists_orthonormal (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : Bᵀ = B) (ha : 0 < B 0 0) (hc : 0 < B 1 1) (hdet : B.det = 1) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det.natAbs = 1 ∧ Uᵀ * B * U = 1 := by
  obtain ⟨U, hUdet, hpos, _, hred, h01, hdet_eq, hbound⟩ :=
    binary_gauss_reduce B hsym ha hc (by rw [hdet]; norm_num)
  rw [hdet] at hbound hdet_eq
  set B' := Uᵀ * B * U
  have h00 : B' 0 0 = 1 := by nlinarith
  have h01z : B' 0 1 = 0 := by
    rw [h00] at hred
    have hnn := abs_nonneg (B' 0 1)
    have : |B' 0 1| = 0 := by omega
    exact abs_eq_zero.mp this
  have h10z : B' 1 0 = 0 := by rw [← h01]; exact h01z
  have h11 : B' 1 1 = 1 := by
    rw [Matrix.det_fin_two, h00, h01z, h10z] at hdet_eq
    linarith
  refine ⟨U, hUdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B', h00, h01z, h10z, h11]

/-- First diagonal entry of `Uᵀ B U` expressed as a quadratic form on column `0` of `U`. -/
lemma quad_col0_two (B : Matrix (Fin 2) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ) :
    (fun i : Fin 2 => U i 0) ⬝ᵥ B.mulVec (fun i : Fin 2 => U i 0) = (Uᵀ * B * U) 0 0 := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
  ring

/-- Quadratic scaling identity `(c • w)ᵀ G (c • w) = c² (wᵀ G w)` in dimension `3`. -/
lemma quad_smul_three (G : Matrix (Fin 3) (Fin 3) ℤ) (c : ℤ) (w : Fin 3 → ℤ) :
    (c • w) ⬝ᵥ G.mulVec (c • w) = c ^ 2 * (w ⬝ᵥ G.mulVec w) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- Congruence identity `wᵀ (Uᵀ G U) w = (U w)ᵀ G (U w)` in dimension `3`. -/
lemma quad_cong_vec (G U : Matrix (Fin 3) (Fin 3) ℤ) (w : Fin 3 → ℤ) :
    w ⬝ᵥ (Uᵀ * G * U).mulVec w = (U.mulVec w) ⬝ᵥ G.mulVec (U.mulVec w) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
  ring

/-- First diagonal entry of `Uᵀ G U` expressed as a quadratic form on column `0` of `U`. -/
lemma quad_col0_three (G U : Matrix (Fin 3) (Fin 3) ℤ) :
    (Uᵀ * G * U) 0 0 = (fun i : Fin 3 => U i 0) ⬝ᵥ G.mulVec (fun i : Fin 3 => U i 0) := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply]
  ring

/-- Explicit Bézout extension of any primitive vector `v : Fin 3 → ℤ` to a matrix
`U ∈ SL(3, ℤ)` whose first column is `v`. -/
lemma primitive_vec_extend_sl3 (v : Fin 3 → ℤ)
    (hg : Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs = 1) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, U.det = 1 ∧ (∀ i, U i 0 = v i) := by
  by_cases h01 : v 0 = 0 ∧ v 1 = 0
  · obtain ⟨hv0, hv1⟩ := h01
    have h2 : (v 2).natAbs = 1 := by simpa [hv0, hv1] using hg
    have hv2sq : v 2 * v 2 = 1 := by
      rcases (show v 2 = 1 ∨ v 2 = -1 by omega) with h | h <;> simp [h]
    refine ⟨!![0, 1, 0; 0, 0, v 2; v 2, 0, 0], ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simp [hv2sq]
    · intro i; fin_cases i <;> simp [hv0, hv1]
  · set gN := Nat.gcd (v 0).natAbs (v 1).natAbs
    have hgN_pos : 0 < gN := by
      by_contra h0
      have hgz : gN = 0 := by omega
      have h1 : (v 0).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hgz
      have h2 : (v 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hgz
      exact h01 ⟨by omega, by omega⟩
    let g : ℤ := (gN : ℤ)
    have hd0 : g ∣ v 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd1 : g ∣ v 1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    obtain ⟨a, ha⟩ := hd0
    obtain ⟨b, hb⟩ := hd1
    have hab_gcd : Int.gcd a b = 1 := by
      have hmul : gN * Nat.gcd a.natAbs b.natAbs = gN := by
        calc gN * Nat.gcd a.natAbs b.natAbs
            = Nat.gcd (gN * a.natAbs) (gN * b.natAbs) := (Nat.gcd_mul_left _ _ _).symm
          _ = Nat.gcd (v 0).natAbs (v 1).natAbs := by
              rw [ha, hb, Int.natAbs_mul, Int.natAbs_mul]; rfl
          _ = gN := rfl
      have h1 : Nat.gcd a.natAbs b.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hgN_pos (by simpa using hmul)
      simpa [Int.gcd] using h1
    have hbez1 : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
      have h := Int.gcd_eq_gcd_ab a b
      rw [hab_gcd] at h; simpa using h.symm
    let α := Int.gcdA a b
    let β := Int.gcdB a b
    let M₁ : Matrix (Fin 3) (Fin 3) ℤ :=
      !![a, -β, 0;
         b, α, 0;
         0, 0, 1]
    have hM1_det : M₁.det = 1 := by
      rw [Matrix.det_fin_three]; simp [M₁]; linarith
    have hg2_gcd : Int.gcd g (v 2) = 1 := by
      simpa [Int.gcd, g] using hg
    have hbez2 : g * Int.gcdA g (v 2) + v 2 * Int.gcdB g (v 2) = 1 := by
      have h := Int.gcd_eq_gcd_ab g (v 2)
      rw [hg2_gcd] at h; simpa using h.symm
    let γ := Int.gcdA g (v 2)
    let δ := Int.gcdB g (v 2)
    let M₂ : Matrix (Fin 3) (Fin 3) ℤ :=
      !![g, 0, -δ;
         0, 1, 0;
         v 2, 0, γ]
    have hM2_det : M₂.det = 1 := by
      rw [Matrix.det_fin_three]; simp [M₂]; linarith
    refine ⟨M₁ * M₂, by rw [Matrix.det_mul, hM1_det, hM2_det, mul_one], ?_⟩
    intro i
    fin_cases i <;>
      simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_three, ha, hb] <;> ring

/-- Every positive-definite integral ternary quadratic form attains its positive minimum
at a primitive vector `v : Fin 3 → ℤ`. -/
lemma exists_min_quad_val (G : Matrix (Fin 3) (Fin 3) ℤ)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v) :
    ∃ (m : ℕ) (v : Fin 3 → ℤ), 0 < m ∧ v ≠ 0 ∧
      v ⬝ᵥ G.mulVec v = (m : ℤ) ∧
      (∀ w : Fin 3 → ℤ, w ≠ 0 → (m : ℤ) ≤ w ⬝ᵥ G.mulVec w) ∧
      Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs = 1 := by
  classical
  let P : ℕ → Prop := fun m => 0 < m ∧ ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ v ⬝ᵥ G.mulVec v = (m : ℤ)
  have hEx : ∃ m, P m := by
    have he0 : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := fun h => by
      have := congr_fun h 0; norm_num at this
    have hp := hpos ![1, 0, 0] he0
    refine ⟨(![1, 0, 0] ⬝ᵥ G.mulVec ![1, 0, 0]).toNat, by omega, ![1, 0, 0], he0, by omega⟩
  let m := Nat.find hEx
  obtain ⟨hm_pos, v, hv_ne, hv_eq⟩ := Nat.find_spec hEx
  have hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → (m : ℤ) ≤ w ⬝ᵥ G.mulVec w := by
    intro w hw
    have hp := hpos w hw
    have hPm : P (w ⬝ᵥ G.mulVec w).toNat := ⟨by omega, w, hw, by omega⟩
    have := Nat.find_min' hEx hPm
    omega
  have hprim : Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs = 1 := by
    set d := Nat.gcd (Nat.gcd (v 0).natAbs (v 1).natAbs) (v 2).natAbs
    have hd_pos : 0 < d := by
      by_contra h0
      have hdz : d = 0 := by omega
      have h01 : Nat.gcd (v 0).natAbs (v 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hdz
      have hv2 : (v 2).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hdz
      have hv0 : v 0 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h01)
      have hv1 : v 1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h01)
      have hv2 : v 2 = 0 := Int.natAbs_eq_zero.mp hv2
      apply hv_ne; ext i; fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
    by_contra hne1
    have hd2 : 2 ≤ d := by omega
    have hd0 : (d : ℤ) ∣ v 0 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    have hd1 : (d : ℤ) ∣ v 1 :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    have hd2' : (d : ℤ) ∣ v 2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    obtain ⟨w0, hw0⟩ := hd0
    obtain ⟨w1, hw1⟩ := hd1
    obtain ⟨w2, hw2⟩ := hd2'
    let w : Fin 3 → ℤ := ![w0, w1, w2]
    have hv_smul : v = (d : ℤ) • w := by
      ext i; fin_cases i <;> simp [w, hw0, hw1, hw2]
    have hw_ne : w ≠ 0 := fun h0 => hv_ne (by rw [hv_smul, h0, smul_zero])
    have hw_ge := hmin w hw_ne
    have hq_eq : (m : ℤ) = (d : ℤ) ^ 2 * (w ⬝ᵥ G.mulVec w) := by
      rw [← hv_eq, hv_smul, quad_smul_three]
    have hd2_ge : (4 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨m, v, hm_pos, hv_ne, hv_eq, hmin, hprim⟩

/-- **Elementary 3D Hermite Bound** (pure integer proof via 2D Gauss reduction on the
scaled Schur complement): if `H` is a symmetric `3 × 3` integer matrix with `H 0 0 > 0`,
`det H > 0`, and `H 0 0` minimal among nonzero vectors, then `27 * (H 0 0)³ ≤ 64 * det H`. -/
theorem hermite_three_bound (H : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Hᵀ = H) (hm_pos : 0 < H 0 0) (hdet_pos : 0 < H.det)
    (hmin : ∀ w : Fin 3 → ℤ, w ≠ 0 → H 0 0 ≤ w ⬝ᵥ H.mulVec w) :
    27 * (H 0 0) ^ 3 ≤ 64 * H.det := by
  set m := H 0 0
  set b := H 0 1
  set c := H 0 2
  set d := H 1 1
  set e := H 1 2
  set f := H 2 2
  have h10 : H 1 0 = b := by
    have := congr_fun (congr_fun hsym 1) 0; simpa [b, Matrix.transpose_apply] using this.symm
  have h20 : H 2 0 = c := by
    have := congr_fun (congr_fun hsym 2) 0; simpa [c, Matrix.transpose_apply] using this.symm
  have h21 : H 2 1 = e := by
    have := congr_fun (congr_fun hsym 2) 1; simpa [e, Matrix.transpose_apply] using this.symm
  let S : Matrix (Fin 2) (Fin 2) ℤ :=
    !![m * d - b ^ 2, m * e - b * c;
       m * e - b * c, m * f - c ^ 2]
  have hS_sym : Sᵀ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_det : S.det = m * H.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_three]
    simp only [S, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      m, b, c, d, e, f, h10, h20, h21]
    ring
  have hS_det_pos : 0 < S.det := by rw [hS_det]; positivity
  have hschur : ∀ x y z : ℤ,
      m * ((![x, y, z] : Fin 3 → ℤ) ⬝ᵥ H.mulVec ![x, y, z]) =
      (m * x + b * y + c * z) ^ 2 + ((![y, z] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![y, z]) := by
    intro x y z
    simp only [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, m, b, c, d, e, f, h10, h20, h21]
    ring
  have hS00_pos : 0 < S 0 0 := by
    have hw_ne : (![-b, m, 0] : Fin 3 → ℤ) ≠ 0 := fun h => by
      have := congr_fun h 1; simp at this; omega
    have hge := hmin ![-b, m, 0] hw_ne
    have hq := hschur (-b) m 0
    have hS00 : (![m, 0] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![m, 0] = m ^ 2 * S 0 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    nlinarith
  have hS11_pos : 0 < S 1 1 := by
    have hw_ne : (![-c, 0, m] : Fin 3 → ℤ) ≠ 0 := fun h => by
      have := congr_fun h 2; simp at this; omega
    have hge := hmin ![-c, 0, m] hw_ne
    have hq := hschur (-c) 0 m
    have hS11 : (![0, m] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![0, m] = m ^ 2 * S 1 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    nlinarith
  obtain ⟨V, hVdet, hp_pos, _, _, _, _, hp_bound⟩ :=
    binary_gauss_reduce S hS_sym hS00_pos hS11_pos hS_det_pos
  set y := V 0 0
  set z := V 1 0
  set p := (Vᵀ * S * V) 0 0
  have hyz_ne : y ≠ 0 ∨ z ≠ 0 := by
    by_contra h0; push Not at h0
    have : V.det = 0 := by rw [Matrix.det_fin_two]; simp [y, z] at h0; simp [h0.1, h0.2]
    simp [this] at hVdet
  have hp_eq : (![y, z] : Fin 2 → ℤ) ⬝ᵥ S.mulVec ![y, z] = p := by
    have : (fun i : Fin 2 => V i 0) = ![y, z] := by ext i; fin_cases i <;> rfl
    rw [← this, quad_col0_two]
  set t := b * y + c * z
  let x : ℤ := if 2 * (t % m) ≤ m then -(t / m) else -(t / m + 1)
  have hrem_bd : 4 * (m * x + t) ^ 2 ≤ m ^ 2 := by
    have hdiv : t % m + m * (t / m) = t := Int.emod_add_mul_ediv t m
    have hr0 : 0 ≤ t % m := Int.emod_nonneg t (by omega)
    have hr1 : t % m < m := Int.emod_lt_of_pos t hm_pos
    by_cases hle : 2 * (t % m) ≤ m
    · have : m * x + t = t % m := by dsimp [x]; simp [hle]; linarith
      rw [this]; nlinarith
    · have : m * x + t = t % m - m := by dsimp [x]; simp [hle]; linarith
      rw [this]; nlinarith
  have hw_ne : (![x, y, z] : Fin 3 → ℤ) ≠ 0 := by
    intro h0
    rcases hyz_ne with hy | hz
    · exact hy (by simpa using congr_fun h0 1)
    · exact hz (by simpa using congr_fun h0 2)
  have hge := hmin ![x, y, z] hw_ne
  have hq := hschur x y z
  rw [hp_eq] at hq
  have h3m2 : 3 * m ^ 2 ≤ 4 * p := by nlinarith
  have h9m4 : 9 * m ^ 4 ≤ 16 * p ^ 2 := by nlinarith
  rw [hS_det] at hp_bound
  nlinarith

/-- **Real-Free 3D Unimodular Orthonormalization**: every positive-definite symmetric
`3 × 3` integer matrix of determinant `1` is unimodularly congruent over `ℤ` to `1`. -/
theorem unimodular_three_exists_orthonormal
    (G : Matrix (Fin 3) (Fin 3) ℤ) (hsym : Gᵀ = G)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hdet : G.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det.natAbs = 1 ∧ Pᵀ * G * P = 1 := by
  obtain ⟨m, v₁, hm_pos, _hv₁_ne, hv₁_eq, hmin_G, hv₁_prim⟩ := exists_min_quad_val G hpos
  obtain ⟨U, hU_det, hU_col0⟩ := primitive_vec_extend_sl3 v₁ hv₁_prim
  have hU_unit : IsUnit U.det := by rw [hU_det]; exact isUnit_one
  let H : Matrix (Fin 3) (Fin 3) ℤ := Uᵀ * G * U
  have hH_sym : Hᵀ = H := by simp [H, Matrix.transpose_mul, Matrix.mul_assoc, hsym]
  have hH_det : H.det = 1 := by
    rw [show H = Uᵀ * G * U from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hU_det, hdet]; norm_num
  have hH00 : H 0 0 = (m : ℤ) := by
    rw [show H = Uᵀ * G * U from rfl, quad_col0_three,
      show (fun i => U i 0) = v₁ from funext hU_col0, hv₁_eq]
  have hmin_H : ∀ w : Fin 3 → ℤ, w ≠ 0 → H 0 0 ≤ w ⬝ᵥ H.mulVec w := by
    intro w hw
    have hUw_ne : U.mulVec w ≠ 0 := by
      intro h0
      apply hw
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU_unit] using congr_arg U⁻¹.mulVec h0
    rw [hH00, show H = Uᵀ * G * U from rfl, quad_cong_vec]
    exact hmin_G _ hUw_ne
  have hherm := hermite_three_bound H hH_sym (by rw [hH00]; exact_mod_cast hm_pos)
    (by rw [hH_det]; norm_num) hmin_H
  rw [hH00, hH_det] at hherm
  have hm1 : m = 1 := by
    by_contra hne
    have h2 : (2 : ℤ) ≤ (m : ℤ) := by omega
    have hsq : (4 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
    have hcb : (8 : ℤ) ≤ (m : ℤ) ^ 3 := by nlinarith
    linarith
  have hH00_one : H 0 0 = 1 := by rw [hH00, hm1]; norm_num
  let E : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, -(H 0 1), -(H 0 2);
       0, 1, 0;
       0, 0, 1]
  have hE_det : E.det = 1 := by rw [Matrix.det_fin_three]; simp [E]
  have hE_unit : IsUnit E.det := by rw [hE_det]; exact isUnit_one
  let H' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * H * E
  have hH'_sym : H'ᵀ = H' := by simp [H', Matrix.transpose_mul, Matrix.mul_assoc, hH_sym]
  have hH10 : H 1 0 = H 0 1 := by
    have := congr_fun (congr_fun hH_sym 0) 1; simpa [Matrix.transpose_apply] using this
  have hH20 : H 2 0 = H 0 2 := by
    have := congr_fun (congr_fun hH_sym 0) 2; simpa [Matrix.transpose_apply] using this
  have hH'00 : H' 0 0 = 1 := by
    simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_one]
  have hH'01 : H' 0 1 = 0 := by
    simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_one]
  have hH'02 : H' 0 2 = 0 := by
    simp [H', E, Matrix.mul_apply, Fin.sum_univ_three, hH00_one]
  have hH'10 : H' 1 0 = 0 := by
    have := congr_fun (congr_fun hH'_sym 0) 1; simpa [hH'01] using this
  have hH'20 : H' 2 0 = 0 := by
    have := congr_fun (congr_fun hH'_sym 0) 2; simpa [hH'02] using this
  have hH'_det : H'.det = 1 := by
    rw [show H' = Eᵀ * H * E from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hE_det, hH_det]; norm_num
  have hpos_H : ∀ w : Fin 3 → ℤ, w ≠ 0 → 0 < w ⬝ᵥ H.mulVec w := by
    intro w hw
    have : 0 < H 0 0 := by rw [hH00_one]; norm_num
    linarith [hmin_H w hw]
  have hpos_H' : ∀ w : Fin 3 → ℤ, w ≠ 0 → 0 < w ⬝ᵥ H'.mulVec w := by
    intro w hw
    have hEw_ne : E.mulVec w ≠ 0 := by
      intro h0
      apply hw
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE_unit] using congr_arg E⁻¹.mulVec h0
    rw [show H' = Eᵀ * H * E from rfl, quad_cong_vec]
    exact hpos_H _ hEw_ne
  let B : Matrix (Fin 2) (Fin 2) ℤ := fun i j => H' i.succ j.succ
  have hB_sym : Bᵀ = B := by
    ext i j
    change H' j.succ i.succ = H' i.succ j.succ
    have := congr_fun (congr_fun hH'_sym i.succ) j.succ
    simpa [Matrix.transpose_apply] using this
  have hB_det : B.det = 1 := by
    have hdet_eq : H'.det = B.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [B, hH'00, hH'01, hH'02, hH'10, hH'20]
    linarith
  have hB00_pos : 0 < B 0 0 := by
    have hp := hpos_H' ![0, 1, 0] (fun h => by have := congr_fun h 1; norm_num at this)
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hp
  have hB11_pos : 0 < B 1 1 := by
    have hp := hpos_H' ![0, 0, 1] (fun h => by have := congr_fun h 2; norm_num at this)
    simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hp
  obtain ⟨V, hV_det, hV_eq⟩ := unimodular_two_exists_orthonormal B hB_sym hB00_pos hB11_pos hB_det
  let U₁ : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0;
       0, V 0 0, V 0 1;
       0, V 1 0, V 1 1]
  have hU1_det : U₁.det.natAbs = 1 := by
    have : U₁.det = V.det := by rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp [U₁]
    rw [this]; exact hV_det
  refine ⟨U * E * U₁, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul, hU_det, hE_det, hU1_det]
    norm_num
  · have hassoc : (U * E * U₁)ᵀ * G * (U * E * U₁) = U₁ᵀ * H' * U₁ := by
      simp [H', H, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc]
    have h00 : (Vᵀ * B * V) 0 0 = 1 := congr_fun (congr_fun hV_eq 0) 0
    have h01 : (Vᵀ * B * V) 0 1 = 0 := congr_fun (congr_fun hV_eq 0) 1
    have h10 : (Vᵀ * B * V) 1 0 = 0 := congr_fun (congr_fun hV_eq 1) 0
    have h11 : (Vᵀ * B * V) 1 1 = 1 := congr_fun (congr_fun hV_eq 1) 1
    have exp : ∀ r c : Fin 2, (Vᵀ * B * V) r c =
        (V 0 r * B 0 0 + V 1 r * B 1 0) * V 0 c +
        (V 0 r * B 0 1 + V 1 r * B 1 1) * V 1 c := fun r c => by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    rw [exp 0 0] at h00; rw [exp 0 1] at h01; rw [exp 1 0] at h10; rw [exp 1 1] at h11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₁, Matrix.mul_apply, Fin.sum_univ_three,
        hH'00, hH'01, hH'02, hH'10, hH'20]
    · exact h00
    · exact h01
    · exact h10
    · exact h11

/-- Every value attained by a positive-definite unimodular symmetric `3 × 3` integer
matrix is a sum of three integer squares. -/
theorem unimodular_three_represents_sq
    (G : Matrix (Fin 3) (Fin 3) ℤ) (hsym : Gᵀ = G)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hdet : G.det = 1) (w : Fin 3 → ℤ) :
    ∃ x y z : ℤ, w ⬝ᵥ G.mulVec w = x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨P, hP_det, hP_orth⟩ := unimodular_three_exists_orthonormal G hsym hpos hdet
  have hP_unit : IsUnit P.det := by
    have : P.det = 1 ∨ P.det = -1 := by omega
    exact Int.isUnit_iff.mpr this
  let y : Fin 3 → ℤ := P⁻¹.mulVec w
  have hw_eq : P.mulVec y = w := by
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_unit]
  refine ⟨y 0, y 1, y 2, ?_⟩
  calc
    w ⬝ᵥ G.mulVec w = (P.mulVec y) ⬝ᵥ G.mulVec (P.mulVec y) := by rw [hw_eq]
    _ = y ⬝ᵥ (Pᵀ * G * P).mulVec y := (quad_cong_vec G P y).symm
    _ = y ⬝ᵥ y := by rw [hP_orth, Matrix.one_mulVec]
    _ = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]

end ClassicalNumberTheory
