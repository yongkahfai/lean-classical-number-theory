module

public import ClassicalNumberTheory.SumThreeSquares
public import Mathlib.NumberTheory.SumFourSquares

/-!
# Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`)

Zero-`sorry`, zero-`native_decide`, pure-integer proof of the
**Fermat–Cauchy Polygonal Number Theorem** (1638 / 1813) for the standard
0-indexed polygonal numbers `polygonalNumber k x = (k - 2) * (x * (x - 1) / 2) + x`:

- `cauchy_triangular`: every `n : ℕ` is a sum of 3 triangular numbers (`k = 3`,
  via `ClassicalNumberTheory.gauss_eureka`).
- `cauchy_square`: every `n : ℕ` is a sum of 4 squares (`k = 4`, via
  `Nat.sum_four_squares`).
- `nathanson_cauchy_lemma`: pure-integer Nathanson (1987) lemma solving
  `tri x1 + tri x2 + tri x3 + tri x4 = a` and `x1 + x2 + x3 + x4 = B` for odd `B`
  satisfying `B² < 8a + 4B` and `6a < B² - B + 4`.
- `cauchy_strong_large`: `∀ m ≥ 3, ∀ n ≥ 141 * m`, 4 `(m + 2)`-gonal numbers plus
  `r ≤ m - 2` (avoiding `r = m - 1` via two consecutive odd `B` candidates).
- `cauchy_strong_small`: `∀ m ≥ 3, ∀ n ≤ 145 * m`, universal 291-node step-`≤ 2`
  overlap chain verified by pure kernel `decide`.
- `cauchy_polygonal_strong`: strong 4-summand form for all `k ≥ 5` and all `n : ℕ`.
- `cauchy_polygonal_number_theorem`: full theorem for all `k ≥ 3` and all `n : ℕ`.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-! ### Part 0: Triangular and `k`-gonal number definitions -/

/-- The `x`-th triangular number `T(x) = x * (x - 1) / 2`. -/
def tri (x : ℕ) : ℕ := x * (x - 1) / 2

/-- `x * (x - 1)` is always even for natural numbers `x`. -/
lemma even_mul_pred (x : ℕ) : 2 ∣ x * (x - 1) := by
  induction x with
  | zero => simp
  | succ n ih =>
    rcases n with _ | k
    · simp
    · have : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [Nat.add_sub_cancel, this]
      exact dvd_add ih ⟨k + 1, rfl⟩

/-- Twice the `x`-th triangular number equals `x * (x - 1)`. -/
lemma two_mul_tri (x : ℕ) : 2 * tri x = x * (x - 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (even_mul_pred x)

/-- The `x`-th `k`-gonal number `p_k(x) = (k - 2) * x * (x - 1) / 2 + x` (0-indexed). -/
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

/-- Definition unfolding of `polygonalNumber` in terms of `tri`. -/
lemma polygonalNumber_eq_tri (k x : ℕ) :
    polygonalNumber k x = (k - 2) * tri x + x := rfl

@[simp] lemma polygonalNumber_zero (k : ℕ) : polygonalNumber k 0 = 0 := by
  simp [polygonalNumber]

@[simp] lemma polygonalNumber_one (k : ℕ) : polygonalNumber k 1 = 1 := by
  simp [polygonalNumber]

@[simp] lemma polygonalNumber_two (k : ℕ) (hk : 2 ≤ k) : polygonalNumber k 2 = k := by
  unfold polygonalNumber
  omega

/-! ### Part 1: Exact 0-indexed base cases (`k = 3` and `k = 4`) -/

/-- Exact 0-indexed shift: `polygonalNumber 3 x = tri (x + 1)`. -/
lemma polygonalNumber_three_eq_tri_succ (x : ℕ) :
    polygonalNumber 3 x = tri (x + 1) := by
  have h1 := two_mul_tri (x + 1)
  have h2 := two_mul_tri x
  have hp : polygonalNumber 3 x = tri x + x := by
    simp [polygonalNumber_eq_tri]
  rw [hp]
  cases x with
  | zero => simp [tri]
  | succ k =>
    simp only [Nat.add_sub_cancel] at h1 h2
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    have heq : 2 * tri (k + 1 + 1) = 2 * (tri (k + 1) + (k + 1)) := by
      calc 2 * tri (k + 1 + 1) = (k + 2) * (k + 1) := h1
        _ = (k + 1) * k + 2 * (k + 1) := hmul
        _ = 2 * tri (k + 1) + 2 * (k + 1) := by rw [← h2]
        _ = 2 * (tri (k + 1) + (k + 1)) := by ring
    exact (Nat.mul_left_cancel (by omega : 0 < 2) heq).symm

/-- `tri a = polygonalNumber 3 (a - 1)` for every `a : ℕ` (since `tri 0 = 0 = tri 1`). -/
lemma tri_eq_polygonalNumber_three_pred (a : ℕ) :
    tri a = polygonalNumber 3 (a - 1) := by
  cases a with
  | zero => simp [tri]
  | succ k =>
    simpa [Nat.add_sub_cancel] using (polygonalNumber_three_eq_tri_succ k).symm

/-- Exact identity: `polygonalNumber 4 x = x ^ 2`. -/
lemma polygonalNumber_four_eq_sq (x : ℕ) :
    polygonalNumber 4 x = x ^ 2 := by
  have h := two_mul_tri x
  have hp : polygonalNumber 4 x = 2 * tri x + x := by
    simp [polygonalNumber_eq_tri]
  rw [hp, h]
  cases x with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- **Cauchy's Theorem at `k = 3`**: every natural number is a sum of 3 triangular numbers. -/
theorem cauchy_triangular (n : ℕ) :
    ∃ x : Fin 3 → ℕ, n = ∑ i : Fin 3, polygonalNumber 3 (x i) := by
  obtain ⟨a, b, c, h⟩ := gauss_eureka n
  refine ⟨![a - 1, b - 1, c - 1], ?_⟩
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← tri_eq_polygonalNumber_three_pred a,
      ← tri_eq_polygonalNumber_three_pred b,
      ← tri_eq_polygonalNumber_three_pred c]
  exact h

/-- **Cauchy's Theorem at `k = 4`**: every natural number is a sum of 4 squares. -/
theorem cauchy_square (n : ℕ) :
    ∃ x : Fin 4 → ℕ, n = ∑ i : Fin 4, polygonalNumber 4 (x i) := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, c, d], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    polygonalNumber_four_eq_sq]
  linarith

/-! ### Part 2: Pure-integer Nathanson (1987) lemma -/

private lemma nat_odd_sq_mod8 (B : ℕ) (hB : B % 2 = 1) : B ^ 2 % 8 = 1 := by
  have h8 : B % 8 = 1 ∨ B % 8 = 3 ∨ B % 8 = 5 ∨ B % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> (rw [sq, Nat.mul_mod, h])

private lemma four_dvd_aligned (B t1 t2 t3 : ℤ)
    (hB : B % 2 = 1) (h1 : t1 % 2 = 1) (h2 : t2 % 2 = 1) (h3 : t3 % 2 = 1) :
    ∃ s1 s2 s3 : ℤ,
      s1 ^ 2 = t1 ^ 2 ∧ s2 ^ 2 = t2 ^ 2 ∧ s3 ^ 2 = t3 ^ 2 ∧
      (4 : ℤ) ∣ (B + s1 + s2 + s3) ∧
      (4 : ℤ) ∣ (B + s1 - s2 - s3) ∧
      (4 : ℤ) ∣ (B - s1 + s2 - s3) ∧
      (4 : ℤ) ∣ (B - s1 - s2 + s3) := by
  let s2 : ℤ := t2
  let s3 : ℤ := t3
  let s1 : ℤ := if (B + t1 + t2 + t3) % 4 = 0 then t1 else -t1
  have hs1_sq : s1 ^ 2 = t1 ^ 2 := by dsimp only [s1]; split_ifs <;> ring
  have hs1_odd : s1 % 2 = 1 := by dsimp only [s1]; split_ifs <;> omega
  have hsum : (B + s1 + s2 + s3) % 4 = 0 := by
    dsimp only [s1, s2, s3]
    split_ifs with h
    · exact h
    · have : (B + t1 + t2 + t3) % 4 = 2 := by omega
      omega
  refine ⟨s1, s2, s3, hs1_sq, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Nathanson's (1987) Cauchy Lemma**: for odd `B ≥ 1` and `a : ℕ` with
`B² < 8a + 4B` and `6a < B² - B + 4`, there exist `x1, x2, x3, x4 : ℕ` with
`tri x1 + tri x2 + tri x3 + tri x4 = a` and `x1 + x2 + x3 + x4 = B`. -/
theorem nathanson_cauchy_lemma (a B : ℕ) (hB_odd : B % 2 = 1)
    (hlo : B ^ 2 < 8 * a + 4 * B) (hhi : 6 * a < B ^ 2 - B + 4) :
    ∃ x1 x2 x3 x4 : ℕ,
      tri x1 + tri x2 + tri x3 + tri x4 = a ∧ x1 + x2 + x3 + x4 = B := by
  have hB2_mod8 : B ^ 2 % 8 = 1 := nat_odd_sq_mod8 B hB_odd
  let M : ℕ := 8 * a + 4 * B - B ^ 2
  have hle_B2 : B ^ 2 ≤ 8 * a + 4 * B := Nat.le_of_lt hlo
  have hMz : (M : ℤ) = 8 * (a : ℤ) + 4 * (B : ℤ) - (B : ℤ) ^ 2 := by
    dsimp only [M]; zify [hle_B2]
  have hM_mod8 : M % 8 = 3 := by
    have hBz : (B : ℤ) % 2 = 1 := by exact_mod_cast hB_odd
    have hB2z : (B : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast hB2_mod8
    have hM8z : (M : ℤ) % 8 = 3 := by omega
    exact_mod_cast hM8z
  obtain ⟨t1, t2, t3, hM_eq⟩ := sum_three_squares_of_mod_eight_eq_three M hM_mod8
  have hsum_sq : t1 ^ 2 + t2 ^ 2 + t3 ^ 2 = 8 * (a : ℤ) + 4 * (B : ℤ) - (B : ℤ) ^ 2 := by
    linarith
  have hsq_mod4 : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := fun t => by
    have h := (show t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 by omega)
    rcases h with h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)
  have ht1_odd : t1 % 2 = 1 := by
    have h1 := hsq_mod4 t1; have h2 := hsq_mod4 t2; have h3 := hsq_mod4 t3
    have ht1_sq : t1 ^ 2 % 4 = 1 := by omega
    by_contra hne
    have : t1 % 4 = 0 ∨ t1 % 4 = 2 := by omega
    rcases this with h | h <;> (rw [sq, Int.mul_emod, h] at ht1_sq; norm_num at ht1_sq)
  have ht2_odd : t2 % 2 = 1 := by
    have h1 := hsq_mod4 t1; have h2 := hsq_mod4 t2; have h3 := hsq_mod4 t3
    have ht2_sq : t2 ^ 2 % 4 = 1 := by omega
    by_contra hne
    have : t2 % 4 = 0 ∨ t2 % 4 = 2 := by omega
    rcases this with h | h <;> (rw [sq, Int.mul_emod, h] at ht2_sq; norm_num at ht2_sq)
  have ht3_odd : t3 % 2 = 1 := by
    have h1 := hsq_mod4 t1; have h2 := hsq_mod4 t2; have h3 := hsq_mod4 t3
    have ht3_sq : t3 ^ 2 % 4 = 1 := by omega
    by_contra hne
    have : t3 % 4 = 0 ∨ t3 % 4 = 2 := by omega
    rcases this with h | h <;> (rw [sq, Int.mul_emod, h] at ht3_sq; norm_num at ht3_sq)
  obtain ⟨s1, s2, s3, hs1, hs2, hs3, hd1, hd2, hd3, hd4⟩ :=
    four_dvd_aligned (B : ℤ) t1 t2 t3 (by omega) ht1_odd ht2_odd ht3_odd
  obtain ⟨y1, hy1⟩ := hd1
  obtain ⟨y2, hy2⟩ := hd2
  obtain ⟨y3, hy3⟩ := hd3
  obtain ⟨y4, hy4⟩ := hd4
  have hcs : (|s1| + |s2| + |s3|) ^ 2 ≤ 3 * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2) := by
    nlinarith [sq_nonneg (|s1| - |s2|), sq_nonneg (|s2| - |s3|), sq_nonneg (|s3| - |s1|),
      sq_abs s1, sq_abs s2, sq_abs s3]
  have hhi_z : 6 * (a : ℤ) < (B : ℤ) ^ 2 - (B : ℤ) + 4 := by
    have hB_le : B ≤ B ^ 2 := by
      rw [sq]; exact Nat.le_mul_self B
    have hc : ((6 * a : ℕ) : ℤ) < ((B ^ 2 - B + 4 : ℕ) : ℤ) := by exact_mod_cast hhi
    push_cast [Nat.cast_sub hB_le] at hc
    exact hc
  have hlt_sq : (|s1| + |s2| + |s3|) ^ 2 < ((B : ℤ) + 4) ^ 2 := by
    have hs_eq : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = t1 ^ 2 + t2 ^ 2 + t3 ^ 2 := by rw [hs1, hs2, hs3]
    linarith
  have habs_lt : |s1| + |s2| + |s3| < (B : ℤ) + 4 := by
    have hnn1 : 0 ≤ |s1| + |s2| + |s3| := by positivity
    have hnn2 : 0 ≤ (B : ℤ) + 4 := by omega
    nlinarith only [hlt_sq, hnn1, hnn2]
  have habs1 := abs_le.mp (le_refl |s1|)
  have habs2 := abs_le.mp (le_refl |s2|)
  have habs3 := abs_le.mp (le_refl |s3|)
  have hy1_nn : 0 ≤ y1 := by linarith
  have hy2_nn : 0 ≤ y2 := by linarith
  have hy3_nn : 0 ≤ y3 := by linarith
  have hy4_nn : 0 ≤ y4 := by linarith
  let x1 := y1.toNat
  let x2 := y2.toNat
  let x3 := y3.toNat
  let x4 := y4.toNat
  have hx1 : (x1 : ℤ) = y1 := Int.toNat_of_nonneg hy1_nn
  have hx2 : (x2 : ℤ) = y2 := Int.toNat_of_nonneg hy2_nn
  have hx3 : (x3 : ℤ) = y3 := Int.toNat_of_nonneg hy3_nn
  have hx4 : (x4 : ℤ) = y4 := Int.toNat_of_nonneg hy4_nn
  have hsum_x_z : (x1 : ℤ) + (x2 : ℤ) + (x3 : ℤ) + (x4 : ℤ) = (B : ℤ) := by linarith
  have hsum_sq_x_z :
      (x1 : ℤ) ^ 2 + (x2 : ℤ) ^ 2 + (x3 : ℤ) ^ 2 + (x4 : ℤ) ^ 2 = 2 * (a : ℤ) + (B : ℤ) := by
    have h16 : (4 * y1) ^ 2 + (4 * y2) ^ 2 + (4 * y3) ^ 2 + (4 * y4) ^ 2 =
        4 * ((B : ℤ) ^ 2 + (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)) := by
      rw [← hy1, ← hy2, ← hy3, ← hy4]; ring
    have hs_eq : s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = t1 ^ 2 + t2 ^ 2 + t3 ^ 2 := by rw [hs1, hs2, hs3]
    rw [hx1, hx2, hx3, hx4]; linarith
  have htri_z : (tri x1 : ℤ) + (tri x2 : ℤ) + (tri x3 : ℤ) + (tri x4 : ℤ) = (a : ℤ) := by
    have ht : ∀ x : ℕ, 2 * (tri x : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) := fun x => by
      have hn := two_mul_tri x
      cases x with
      | zero => simp [tri]
      | succ k =>
        have hc : ((2 * tri (k + 1) : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by exact_mod_cast hn
        push_cast at hc ⊢; linarith
    linarith [ht x1, ht x2, ht x3, ht x4]
  refine ⟨x1, x2, x3, x4, ?_, ?_⟩ <;> omega

/-! ### Part 3: Pure-integer large-`n` theorem (`n ≥ 141 * m`, `m = k - 2 ≥ 3`) -/

/-- For all `m ≥ 3` and `n ≥ 141 * m`, `n` is a sum of 4 `(m + 2)`-gonal numbers plus `r ≤ m - 2`. -/
theorem cauchy_strong_large (m n : ℕ) (hm : 3 ≤ m) (hn : 141 * m ≤ n) :
    ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
      n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
          polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
  let q : ℕ := n / m
  have hq_ge : 141 ≤ q := by
    have := Nat.div_le_div_right hn (c := m)
    simpa [Nat.mul_div_cancel _ (show 0 < m by omega)] using this
  let s : ℕ := Nat.sqrt (6 * q)
  have hs_lo : s * s ≤ 6 * q := Nat.sqrt_le (6 * q)
  have hs_hi : 6 * q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (6 * q)
  have hs_ge : 29 ≤ s := by
    by_contra hlt; push Not at hlt
    have : (s + 1) * (s + 1) ≤ 29 * 29 := Nat.mul_le_mul (by omega) (by omega)
    omega
  let B1 : ℕ := if (s + 2) % 2 = 1 then s + 2 else s + 3
  let B : ℕ := if (n - B1) % m = m - 1 then B1 + 2 else B1
  have hB_odd : B % 2 = 1 := by dsimp only [B, B1]; split_ifs <;> omega
  have hB_lo : s + 2 ≤ B := by dsimp only [B, B1]; split_ifs <;> omega
  have hB_hi : B ≤ s + 5 := by dsimp only [B, B1]; split_ifs <;> omega
  have hB_le_n : B ≤ n := by
    have hq_mul : m * q ≤ n := Nat.mul_div_le n m
    have hB_le_q : B ≤ 3 * q := by nlinarith only [hs_lo, hs_ge, hB_hi]
    nlinarith only [hm, hq_mul, hB_le_q]
  let r : ℕ := (n - B) % m
  have hr_le : r ≤ m - 2 := by
    have hr_lt : r < m := Nat.mod_lt _ (by omega)
    have hr_ne : r ≠ m - 1 := by
      dsimp only [r, B]
      split_ifs with h
      · intro h2
        have hB12 : B1 + 2 ≤ n := by
          dsimp only [B] at hB_le_n; rw [ite_eq_left h] at hB_le_n; exact hB_le_n
        have hsub : n - B1 = (n - (B1 + 2)) + 2 := by omega
        have hmod : (n - B1) % m = ((n - (B1 + 2)) % m + 2) % m := by
          rw [hsub, Nat.add_mod]; simp [Nat.mod_eq_of_lt (show 2 < m by omega)]
        rw [h, h2] at hmod
        have h1eq : (m - 1 + 2) % m = 1 := by
          have : m - 1 + 2 = m + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (show 1 < m by omega)]
        rw [h1eq] at hmod
        omega
      · exact h
    omega
  let a : ℕ := (n - B) / m
  have hdiv : m * a + r = n - B := Nat.div_add_mod (n - B) m
  have ha_hi : a ≤ q := Nat.div_le_div_right (Nat.sub_le n B)
  have h6a_lt : 6 * a < B ^ 2 - B + 4 := by
    have h1 : (s + 1) * (s + 1) ≤ (B - 1) * (B - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B - 1) * (B - 1) ≤ B ^ 2 - B + 4 := by
      have hsq : (B : ℤ) ^ 2 = ((B : ℤ) - 1) ^ 2 + 2 * ((B : ℤ) - 1) + 1 := by ring
      have hle : B ≤ B ^ 2 := by rw [sq]; exact Nat.le_mul_self B
      zify [hle, show 1 ≤ B by omega]
      nlinarith only [hsq]
    omega
  have hlo : B ^ 2 < 8 * a + 4 * B := by
    have hmq_le_n : m * q ≤ n := Nat.mul_div_le n m
    have h24a_ge : 24 * q ≤ 24 * a + 8 * B + 24 := by
      have hma : (m : ℤ) * (q : ℤ) ≤ (m : ℤ) * (a : ℤ) + (B : ℤ) + (m : ℤ) := by
        have hr_le_m : r ≤ m := by omega
        have hn_eq : (m : ℤ) * (a : ℤ) + (r : ℤ) + (B : ℤ) = (n : ℤ) := by
          have : m * a + r + B = n := by omega
          exact_mod_cast this
        have hmqz : (m : ℤ) * (q : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmq_le_n
        have hrz : (r : ℤ) ≤ (m : ℤ) := by exact_mod_cast hr_le_m
        linarith
      have hm3z : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      have hBz : (0 : ℤ) ≤ (B : ℤ) := by positivity
      have hmul : (m : ℤ) * (24 * (q : ℤ)) ≤ (m : ℤ) * (24 * (a : ℤ) + 8 * (B : ℤ) + 24) := by
        nlinarith only [hma, hm3z, hBz]
      have hcancel : 24 * (q : ℤ) ≤ 24 * (a : ℤ) + 8 * (B : ℤ) + 24 :=
        le_of_mul_le_mul_left hmul (by linarith)
      exact_mod_cast hcancel
    have hquad : 3 * ((B : ℤ) ^ 2 - 4 * (B : ℤ)) < 4 * ((s : ℤ) ^ 2) - 8 * (B : ℤ) - 24 := by
      have hsz : (29 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_ge
      have hBhiz : (B : ℤ) ≤ (s : ℤ) + 5 := by exact_mod_cast hB_hi
      have hBloz : (s : ℤ) + 2 ≤ (B : ℤ) := by exact_mod_cast hB_lo
      have h1 : 3 * ((B : ℤ) ^ 2 - 4 * (B : ℤ)) ≤ 3 * (((s : ℤ) + 5) ^ 2 - 4 * ((s : ℤ) + 5)) := by
        nlinarith only [hBhiz, hBloz, hsz]
      have h2 : 8 * (B : ℤ) ≤ 8 * ((s : ℤ) + 5) := by linarith
      have h3 : (0 : ℤ) < ((s : ℤ) - 29) ^ 2 + 32 * ((s : ℤ) - 29) + 8 := by nlinarith only [hsz]
      linarith
    have hsloz : (s : ℤ) ^ 2 ≤ 6 * (q : ℤ) := by
      rw [sq]; exact_mod_cast hs_lo
    have h24z : 24 * (q : ℤ) ≤ 24 * (a : ℤ) + 8 * (B : ℤ) + 24 := by exact_mod_cast h24a_ge
    have hfin : (B : ℤ) ^ 2 < 8 * (a : ℤ) + 4 * (B : ℤ) := by linarith
    exact_mod_cast hfin
  obtain ⟨x1, x2, x3, x4, htri, hsum⟩ := nathanson_cauchy_lemma a B hB_odd hlo h6a_lt
  refine ⟨x1, x2, x3, x4, r, hr_le, ?_⟩
  simp only [polygonalNumber_eq_tri, show m + 2 - 2 = m by omega]
  have hcalc :
      (m * tri x1 + x1) + (m * tri x2 + x2) + (m * tri x3 + x3) + (m * tri x4 + x4) + r =
        m * (tri x1 + tri x2 + tri x3 + tri x4) + (x1 + x2 + x3 + x4) + r := by ring
  rw [hcalc, htri, hsum]
  omega

/-! ### Part 4: Universal 291-node small-`n` overlap chain (`n ≤ 145 * m`, all `m ≥ 3`) -/

private def cChunk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 0, 0, 0, 0, 0), (0, 2, 0, 0, 1, 1), (0, 4, 1, 1, 1, 1), (1, 3, 0, 0, 1, 2),
  (1, 5, 1, 1, 1, 2), (2, 4, 0, 0, 2, 2), (2, 6, 1, 1, 2, 2), (3, 5, 0, 1, 1, 3),
  (3, 7, 1, 2, 2, 2), (4, 6, 0, 1, 2, 3), (4, 8, 2, 2, 2, 2), (5, 7, 0, 2, 2, 3),
  (5, 8, 1, 2, 2, 3), (6, 7, 0, 1, 3, 3), (6, 9, 2, 2, 2, 3), (7, 8, 0, 2, 3, 3),
  (7, 9, 1, 2, 3, 3), (8, 8, 0, 2, 2, 4), (8, 10, 2, 2, 3, 3), (9, 9, 0, 3, 3, 3),
  (9, 10, 1, 3, 3, 3), (10, 9, 0, 2, 3, 4), (10, 11, 2, 3, 3, 3), (11, 9, 1, 1, 2, 5),
  (11, 11, 2, 2, 3, 4), (12, 10, 0, 3, 3, 4), (12, 12, 3, 3, 3, 3), (13, 11, 1, 2, 4, 4),
  (13, 12, 2, 3, 3, 4), (14, 11, 1, 2, 3, 5), (14, 12, 2, 2, 4, 4), (15, 11, 0, 3, 4, 4),
  (15, 13, 3, 3, 3, 4), (16, 12, 1, 3, 3, 5), (16, 13, 2, 3, 4, 4), (17, 12, 1, 2, 4, 5),
  (17, 13, 2, 3, 3, 5), (18, 12, 0, 4, 4, 4), (18, 14, 3, 3, 4, 4), (19, 13, 1, 3, 4, 5),
  (19, 14, 2, 4, 4, 4), (20, 13, 2, 2, 3, 6), (20, 14, 2, 3, 4, 5), (21, 13, 1, 2, 5, 5),
  (21, 15, 3, 4, 4, 4), (22, 14, 1, 4, 4, 5), (22, 15, 3, 3, 4, 5), (23, 14, 1, 3, 5, 5),
  (23, 15, 2, 4, 4, 5)
]

private def cChunk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (24, 14, 1, 3, 4, 6), (24, 16, 4, 4, 4, 4), (25, 15, 2, 3, 4, 6), (25, 16, 3, 4, 4, 5),
  (26, 15, 1, 4, 5, 5), (26, 16, 3, 3, 5, 5), (27, 15, 1, 4, 4, 6), (27, 16, 2, 4, 5, 5),
  (28, 15, 1, 3, 5, 6), (28, 17, 4, 4, 4, 5), (29, 16, 2, 3, 5, 6), (29, 17, 3, 4, 5, 5),
  (30, 16, 1, 5, 5, 5), (30, 17, 3, 4, 4, 6), (31, 16, 1, 4, 5, 6), (31, 17, 2, 5, 5, 5),
  (32, 16, 2, 2, 6, 6), (32, 18, 4, 4, 5, 5), (33, 17, 3, 3, 4, 7), (33, 18, 3, 5, 5, 5),
  (34, 17, 2, 3, 6, 6), (34, 18, 3, 4, 5, 6), (35, 17, 1, 5, 5, 6), (36, 16, 0, 4, 6, 6),
  (36, 18, 2, 5, 5, 6), (36, 19, 4, 5, 5, 5), (37, 18, 2, 4, 6, 6), (37, 19, 4, 4, 5, 6),
  (38, 18, 2, 4, 5, 7), (38, 19, 3, 5, 5, 6), (39, 17, 1, 3, 6, 7), (39, 19, 3, 4, 6, 6),
  (40, 18, 1, 5, 6, 6), (40, 20, 5, 5, 5, 5), (41, 19, 2, 5, 6, 6), (41, 20, 4, 5, 5, 6),
  (42, 19, 2, 5, 5, 7), (42, 20, 4, 4, 6, 6), (43, 19, 2, 4, 6, 7), (43, 20, 3, 5, 6, 6),
  (44, 19, 3, 3, 5, 8), (44, 20, 3, 5, 5, 7), (45, 19, 1, 6, 6, 6), (45, 21, 5, 5, 5, 6),
  (46, 20, 2, 6, 6, 6), (46, 21, 4, 5, 6, 6), (47, 20, 2, 5, 6, 7), (47, 21, 4, 5, 5, 7),
  (48, 20, 3, 3, 7, 7)
]

private def cChunk3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (48, 21, 3, 6, 6, 6), (49, 20, 2, 4, 7, 7), (49, 21, 3, 5, 6, 7), (50, 20, 2, 4, 6, 8),
  (50, 22, 5, 5, 6, 6), (51, 21, 3, 4, 7, 7), (51, 22, 4, 6, 6, 6), (52, 21, 2, 6, 6, 7),
  (52, 22, 4, 5, 6, 7), (53, 21, 2, 5, 7, 7), (54, 19, 1, 3, 6, 9), (54, 21, 2, 5, 6, 8),
  (54, 22, 3, 6, 6, 7), (55, 21, 3, 3, 7, 8), (55, 23, 5, 6, 6, 6), (56, 22, 3, 5, 6, 8),
  (56, 23, 5, 5, 6, 7), (57, 21, 1, 6, 7, 7), (57, 23, 4, 6, 6, 7), (58, 22, 2, 6, 7, 7),
  (58, 23, 4, 5, 7, 7), (59, 22, 2, 6, 6, 8), (59, 23, 4, 5, 6, 8), (60, 22, 2, 5, 7, 8),
  (60, 24, 6, 6, 6, 6), (61, 23, 3, 6, 6, 8), (61, 24, 5, 6, 6, 7), (62, 23, 3, 5, 7, 8),
  (62, 24, 5, 5, 7, 7), (63, 23, 4, 4, 6, 9), (63, 24, 4, 6, 7, 7), (64, 23, 2, 7, 7, 7),
  (64, 24, 4, 6, 6, 8), (65, 23, 2, 6, 7, 8), (65, 24, 4, 5, 7, 8), (66, 23, 3, 4, 7, 9),
  (66, 25, 6, 6, 6, 7), (67, 24, 3, 6, 7, 8), (67, 25, 5, 6, 7, 7), (68, 24, 4, 4, 8, 8),
  (68, 25, 5, 6, 6, 8), (69, 24, 3, 5, 8, 8), (69, 25, 4, 7, 7, 7), (70, 24, 3, 5, 7, 9),
  (70, 25, 4, 6, 7, 8), (71, 24, 2, 7, 7, 8), (71, 25, 5, 5, 6, 9), (72, 24, 2, 6, 8, 8),
  (72, 26, 6, 6, 7, 7)
]

private def cChunk4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (73, 25, 3, 7, 7, 8), (73, 26, 5, 7, 7, 7), (74, 25, 3, 6, 8, 8), (74, 26, 5, 6, 7, 8),
  (75, 25, 3, 6, 7, 9), (76, 24, 2, 6, 6, 10), (76, 26, 4, 7, 7, 8), (77, 25, 3, 5, 8, 9),
  (77, 26, 4, 6, 8, 8), (78, 25, 2, 7, 8, 8), (78, 27, 6, 7, 7, 7), (79, 25, 2, 7, 7, 9),
  (79, 27, 6, 6, 7, 8), (80, 26, 3, 7, 8, 8), (80, 27, 5, 7, 7, 8), (81, 26, 3, 7, 7, 9),
  (81, 27, 5, 6, 8, 8), (82, 26, 3, 6, 8, 9), (82, 27, 5, 6, 7, 9), (83, 25, 2, 5, 9, 9),
  (83, 27, 4, 7, 8, 8), (84, 26, 3, 6, 7, 10), (84, 28, 7, 7, 7, 7), (85, 27, 4, 6, 8, 9),
  (85, 28, 6, 7, 7, 8), (86, 27, 5, 5, 7, 10), (86, 28, 6, 6, 8, 8), (87, 27, 3, 8, 8, 8),
  (87, 28, 5, 7, 8, 8), (88, 27, 3, 7, 8, 9), (88, 28, 5, 7, 7, 9), (89, 27, 4, 5, 8, 10),
  (89, 28, 5, 6, 8, 9), (90, 27, 3, 6, 9, 9), (90, 28, 4, 8, 8, 8), (91, 27, 3, 6, 8, 10),
  (91, 29, 7, 7, 7, 8), (92, 28, 5, 5, 9, 9), (92, 29, 6, 7, 8, 8), (93, 28, 4, 6, 9, 9),
  (93, 29, 6, 7, 7, 9), (94, 28, 4, 6, 8, 10), (94, 29, 5, 8, 8, 8), (95, 28, 3, 8, 8, 9),
  (95, 29, 5, 7, 8, 9), (96, 28, 3, 7, 9, 9), (96, 29, 6, 6, 7, 10), (97, 28, 3, 7, 8, 10),
  (97, 29, 5, 6, 9, 9)
]

private def cChunk5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (98, 27, 2, 7, 7, 11), (98, 29, 4, 8, 8, 9), (98, 30, 7, 7, 8, 8), (99, 29, 4, 7, 9, 9),
  (99, 30, 6, 8, 8, 8), (100, 29, 4, 7, 8, 10), (100, 30, 6, 7, 8, 9), (101, 29, 5, 5, 9, 10),
  (102, 28, 2, 8, 8, 10), (102, 30, 5, 8, 8, 9), (103, 29, 3, 8, 9, 9), (103, 30, 5, 7, 9, 9),
  (104, 29, 3, 8, 8, 10), (104, 30, 5, 7, 8, 10), (105, 29, 3, 7, 9, 10), (105, 31, 7, 8, 8, 8),
  (106, 30, 4, 8, 9, 9), (106, 31, 7, 7, 8, 9), (107, 30, 4, 8, 8, 10), (107, 31, 6, 8, 8, 9),
  (108, 30, 4, 7, 9, 10), (108, 31, 6, 7, 9, 9), (109, 29, 2, 9, 9, 9), (109, 31, 6, 7, 8, 10),
  (110, 30, 4, 7, 8, 11), (110, 31, 5, 8, 9, 9), (111, 30, 3, 9, 9, 9), (111, 31, 5, 8, 8, 10),
  (112, 30, 3, 8, 9, 10), (112, 32, 8, 8, 8, 8), (113, 31, 6, 6, 8, 11), (113, 32, 7, 8, 8, 9),
  (114, 31, 4, 9, 9, 9), (114, 32, 7, 7, 9, 9), (115, 31, 4, 8, 9, 10), (115, 32, 6, 8, 9, 9),
  (116, 31, 5, 6, 9, 11), (116, 32, 6, 8, 8, 10), (117, 31, 4, 7, 10, 10), (117, 32, 6, 7, 9, 10),
  (118, 31, 4, 7, 9, 11), (118, 32, 5, 9, 9, 9), (119, 31, 5, 6, 8, 12), (119, 32, 5, 8, 9, 10),
  (120, 31, 3, 9, 9, 10), (120, 33, 8, 8, 8, 9), (121, 32, 5, 7, 10, 10), (121, 33, 7, 8, 9, 9),
  (122, 32, 5, 7, 9, 11)
]

private def cChunk6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (122, 33, 7, 8, 8, 10), (123, 32, 4, 9, 9, 10), (123, 33, 6, 9, 9, 9), (124, 32, 4, 8, 10, 10),
  (124, 33, 6, 8, 9, 10), (125, 32, 4, 8, 9, 11), (125, 33, 7, 7, 8, 11), (126, 31, 3, 7, 9, 12),
  (126, 33, 6, 7, 10, 10), (127, 32, 4, 7, 10, 11), (127, 33, 5, 9, 9, 10), (128, 32, 4, 8, 8, 12),
  (128, 34, 8, 8, 9, 9), (129, 33, 5, 8, 9, 11), (129, 34, 7, 9, 9, 9), (130, 33, 6, 6, 10, 11),
  (130, 34, 7, 8, 9, 10), (131, 33, 5, 7, 10, 11), (132, 32, 4, 6, 10, 12), (132, 34, 6, 9, 9, 10),
  (133, 33, 4, 9, 9, 11), (133, 34, 6, 8, 10, 10), (134, 33, 4, 8, 10, 11), (134, 34, 6, 8, 9, 11),
  (135, 33, 5, 6, 11, 11), (136, 32, 2, 10, 10, 10), (136, 34, 5, 9, 10, 10), (136, 35, 8, 9, 9, 9),
  (137, 34, 5, 9, 9, 11), (137, 35, 8, 8, 9, 10), (138, 34, 5, 8, 10, 11), (138, 35, 7, 9, 9, 10),
  (139, 33, 3, 9, 10, 11), (139, 35, 7, 8, 10, 10), (140, 34, 5, 8, 9, 12), (140, 35, 7, 8, 9, 11),
  (141, 34, 4, 10, 10, 10), (141, 35, 6, 9, 10, 10), (142, 34, 4, 9, 10, 11), (142, 35, 6, 9, 9, 11),
  (143, 33, 5, 5, 10, 13), (143, 35, 6, 8, 10, 11), (144, 34, 4, 8, 11, 11), (144, 36, 9, 9, 9, 9),
  (145, 35, 5, 10, 10, 10), (145, 36, 8, 9, 9, 10)
]

private def cauchySmallChain : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  cChunk1 ++ (cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))))

private def nodeOk (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, s, x1, x2, x3, x4) := e
  (tri x1 + tri x2 + tri x3 + tri x4 == a) && (x1 + x2 + x3 + x4 == s)

private def stepOk (p q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (pa, ps, _, _, _, _) := p
  let (a, s, _, _, _, _) := q
  ((a == pa) && (ps < s) && (s ≤ ps + 2)) || ((a == pa + 1) && (s + 1 ≤ ps))

private def chainOk : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [x] => nodeOk x
  | x :: y :: rest => nodeOk x && stepOk x y && chainOk (y :: rest)

private lemma chainOk_append {L1 L2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (ho1 : chainOk L1 = true) (ho2 : chainOk L2 = true)
    (hstep : stepOk (L1.getLast h1) (L2.head h2) = true) :
    chainOk (L1 ++ L2) = true := by
  induction L1 with
  | nil => contradiction
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases L2 with
      | nil => contradiction
      | cons y ys =>
        simp only [List.singleton_append, chainOk, Bool.and_eq_true] at ho1 ho2 hstep ⊢
        exact ⟨⟨ho1, hstep⟩, ho2⟩
    | cons z zs =>
      simp only [List.cons_append, chainOk, Bool.and_eq_true] at ho1 ⊢
      refine ⟨ho1.1, ih (List.cons_ne_nil z zs) ho1.2 ?_⟩
      simpa [List.getLast_cons (List.cons_ne_nil z zs)] using hstep

private lemma c1_ne : cChunk1 ≠ [] := by decide
private lemma c2_ne : cChunk2 ≠ [] := by decide
private lemma c3_ne : cChunk3 ≠ [] := by decide
private lemma c4_ne : cChunk4 ≠ [] := by decide
private lemma c5_ne : cChunk5 ≠ [] := by decide
private lemma c6_ne : cChunk6 ≠ [] := by decide

private lemma cauchySmallChain_ok : chainOk cauchySmallChain = true := by
  have ho1 : chainOk cChunk1 = true := by decide
  have ho2 : chainOk cChunk2 = true := by decide
  have ho3 : chainOk cChunk3 = true := by decide
  have ho4 : chainOk cChunk4 = true := by decide
  have ho5 : chainOk cChunk5 = true := by decide
  have ho6 : chainOk cChunk6 = true := by decide
  have hs56 : stepOk (cChunk5.getLast c5_ne) (cChunk6.head c6_ne) = true := by decide
  have ho56 : chainOk (cChunk5 ++ cChunk6) = true := chainOk_append c5_ne c6_ne ho5 ho6 hs56
  have h56ne : cChunk5 ++ cChunk6 ≠ [] := List.append_ne_nil_of_left_ne_nil c5_ne _
  have hs45 : stepOk (cChunk4.getLast c4_ne) ((cChunk5 ++ cChunk6).head h56ne) = true := by
    rw [List.head_append_of_ne_nil c5_ne]; decide
  have ho456 : chainOk (cChunk4 ++ (cChunk5 ++ cChunk6)) = true :=
    chainOk_append c4_ne h56ne ho4 ho56 hs45
  have h456ne : cChunk4 ++ (cChunk5 ++ cChunk6) ≠ [] := List.append_ne_nil_of_left_ne_nil c4_ne _
  have hs34 : stepOk (cChunk3.getLast c3_ne)
      ((cChunk4 ++ (cChunk5 ++ cChunk6)).head h456ne) = true := by
    rw [List.head_append_of_ne_nil c4_ne]; decide
  have ho3456 : chainOk (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))) = true :=
    chainOk_append c3_ne h456ne ho3 ho456 hs34
  have h3456ne : cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6)) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil c3_ne _
  have hs23 : stepOk (cChunk2.getLast c2_ne)
      ((cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))).head h3456ne) = true := by
    rw [List.head_append_of_ne_nil c3_ne]; decide
  have ho23456 : chainOk (cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6)))) = true :=
    chainOk_append c2_ne h3456ne ho2 ho3456 hs23
  have h23456ne : cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6))) ≠ [] :=
    List.append_ne_nil_of_left_ne_nil c2_ne _
  have hs12 : stepOk (cChunk1.getLast c1_ne)
      ((cChunk2 ++ (cChunk3 ++ (cChunk4 ++ (cChunk5 ++ cChunk6)))).head h23456ne) = true := by
    rw [List.head_append_of_ne_nil c2_ne]; decide
  exact chainOk_append c1_ne h23456ne ho1 ho23456 hs12

private lemma chain_covers_aux (m : ℕ) (hm : 3 ≤ m) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
      (aEnd sEnd : ℕ),
      chainOk (x :: L) = true →
      (x :: L).getLast (List.cons_ne_nil _ _) =
        (aEnd, sEnd, ((x :: L).getLast (List.cons_ne_nil _ _)).2.2) →
      ∀ n : ℕ, m * x.1 + x.2.1 ≤ n → n ≤ m * aEnd + sEnd + (m - 2) →
        ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
          n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
              polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
  intro L
  induction L with
  | nil =>
    intro x aEnd sEnd hok hlast n hlo hhi
    simp only [chainOk, nodeOk, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [List.getLast_singleton] at hlast
    rcases x with ⟨a, s, x1, x2, x3, x4⟩
    have ha_eq : a = aEnd := congrArg Prod.fst hlast
    have hs_eq : s = sEnd := congrArg (fun t => t.2.1) hlast
    subst ha_eq hs_eq
    dsimp only at hlo hok
    refine ⟨x1, x2, x3, x4, n - (m * a + s), by omega, ?_⟩
    simp only [polygonalNumber_eq_tri, show m + 2 - 2 = m by omega]
    have hcalc :
        (m * tri x1 + x1) + (m * tri x2 + x2) + (m * tri x3 + x3) + (m * tri x4 + x4) =
          m * (tri x1 + tri x2 + tri x3 + tri x4) + (x1 + x2 + x3 + x4) := by ring
    rw [hcalc, hok.1, hok.2]
    omega
  | cons y rest ih =>
    intro x aEnd sEnd hok hlast n hlo hhi
    simp only [chainOk, nodeOk, stepOk, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨hxnode, hstep⟩, hrest⟩
    rcases x with ⟨xa, xs, x1, x2, x3, x4⟩
    rcases y with ⟨ya, ys, y1, y2, y3, y4⟩
    dsimp only at hstep hlo hhi hlast ⊢
    have hstep_le : m * ya + ys ≤ m * xa + xs + (m - 1) := by
      rcases hstep with ⟨⟨ha, _⟩, hs⟩ | ⟨ha, hs⟩
      · rw [ha]; omega
      · rw [ha]
        have : m * (xa + 1) = m * xa + m := by ring
        omega
    by_cases hcur : n ≤ m * xa + xs + (m - 2)
    · dsimp only at hxnode
      refine ⟨x1, x2, x3, x4, n - (m * xa + xs), by omega, ?_⟩
      simp only [polygonalNumber_eq_tri, show m + 2 - 2 = m by omega]
      have hcalc :
          (m * tri x1 + x1) + (m * tri x2 + x2) + (m * tri x3 + x3) + (m * tri x4 + x4) =
            m * (tri x1 + tri x2 + tri x3 + tri x4) + (x1 + x2 + x3 + x4) := by ring
      rw [hcalc, hxnode.1, hxnode.2]
      omega
    · have hlast' : ((ya, ys, y1, y2, y3, y4) :: rest).getLast (List.cons_ne_nil _ _) =
          (aEnd, sEnd,
            (((ya, ys, y1, y2, y3, y4) :: rest).getLast (List.cons_ne_nil _ _)).2.2) := by
        simpa [List.getLast_cons (List.cons_ne_nil _ rest)] using hlast
      exact ih (ya, ys, y1, y2, y3, y4) aEnd sEnd hrest hlast' n (by dsimp only; omega) hhi

/-- For all `m ≥ 3` and `n ≤ 145 * m`, `n` is a sum of 4 `(m + 2)`-gonal numbers plus `r ≤ m - 2`. -/
theorem cauchy_strong_small (m n : ℕ) (hm : 3 ≤ m) (hn : n ≤ 145 * m) :
    ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
      n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
          polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
  have h1ne : cChunk1 ≠ [] := by decide
  have h2ne : cChunk2 ≠ [] := by decide
  have h3ne : cChunk3 ≠ [] := by decide
  have h4ne : cChunk4 ≠ [] := by decide
  have h5ne : cChunk5 ≠ [] := by decide
  have h6ne : cChunk6 ≠ [] := by decide
  have hhd_all : cauchySmallChain.head? = some (0, 0, 0, 0, 0, 0) := by
    dsimp only [cauchySmallChain]
    rw [List.head?_append_of_ne_nil _ h1ne]
    decide
  have hgl_all : cauchySmallChain.getLast? = some (145, 36, 8, 9, 9, 10) := by
    dsimp only [cauchySmallChain]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h2ne _)]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h3ne _)]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h4ne _)]
    rw [List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_left_ne_nil h5ne _)]
    rw [List.getLast?_append_of_ne_nil _ h6ne]
    decide
  cases hc : cauchySmallChain with
  | nil =>
    rw [hc] at hhd_all; simp at hhd_all
  | cons x rest =>
    have hok : chainOk (x :: rest) = true := hc ▸ cauchySmallChain_ok
    have hx_start : x.1 = 0 ∧ x.2.1 = 0 := by
      rw [hc] at hhd_all
      have hx_eq : x = (0, 0, 0, 0, 0, 0) := Option.some.inj hhd_all
      rw [hx_eq]; exact ⟨rfl, rfl⟩
    have hlast_eq : (x :: rest).getLast (List.cons_ne_nil _ _) = (145, 36, 8, 9, 9, 10) := by
      rw [hc, List.getLast?_eq_some_getLast (List.cons_ne_nil x rest)] at hgl_all
      exact Option.some.inj hgl_all
    refine chain_covers_aux m hm rest x 145 36 hok ?_ n (by rw [hx_start.1, hx_start.2]; omega) ?_
    · rw [hlast_eq]
    · have : m * 145 = 145 * m := by ring
      omega

/-! ### Part 5: Main Theorems -/

/-- **Strong Fermat–Cauchy Polygonal Number Theorem (`k ≥ 5`)**:
Every natural number `n` is a sum of four `k`-gonal numbers plus a remainder `r ≤ k - 4`. -/
theorem cauchy_polygonal_strong (k n : ℕ) (hk : 5 ≤ k) :
    ∃ x1 x2 x3 x4 r : ℕ, r ≤ k - 4 ∧
      n = polygonalNumber k x1 + polygonalNumber k x2 +
          polygonalNumber k x3 + polygonalNumber k x4 + r := by
  let m : ℕ := k - 2
  have hm : 3 ≤ m := by omega
  have hk_eq : m + 2 = k := by omega
  have hres : ∃ x1 x2 x3 x4 r : ℕ, r ≤ m - 2 ∧
      n = polygonalNumber (m + 2) x1 + polygonalNumber (m + 2) x2 +
          polygonalNumber (m + 2) x3 + polygonalNumber (m + 2) x4 + r := by
    by_cases h : n ≤ 145 * m
    · exact cauchy_strong_small m n hm h
    · exact cauchy_strong_large m n hm (by omega)
  obtain ⟨x1, x2, x3, x4, r, hr, hn⟩ := hres
  rw [hk_eq] at hn
  exact ⟨x1, x2, x3, x4, r, by omega, hn⟩

/-- **Fermat–Cauchy Polygonal Number Theorem (`∀ k ≥ 3, ∀ n : ℕ`)**:
For every integer `k ≥ 3` and every natural number `n`, there exist `k` natural numbers
whose `k`-gonal numbers sum to `n`. -/
theorem cauchy_polygonal_number_theorem (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin k → ℕ, n = ∑ i : Fin k, polygonalNumber k (x i) := by
  by_cases h3 : k = 3
  · subst h3; exact cauchy_triangular n
  by_cases h4 : k = 4
  · subst h4; exact cauchy_square n
  have h5 : 5 ≤ k := by omega
  obtain ⟨x1, x2, x3, x4, r, hr, hn⟩ := cauchy_polygonal_strong k n h5
  let x : Fin k → ℕ := fun i =>
    if (i : ℕ) = 0 then x1
    else if (i : ℕ) = 1 then x2
    else if (i : ℕ) = 2 then x3
    else if (i : ℕ) = 3 then x4
    else if (i : ℕ) < 4 + r then 1
    else 0
  refine ⟨x, ?_⟩
  have hsum_eq :
      ∑ i : Fin k, polygonalNumber k (x i) =
        polygonalNumber k x1 + polygonalNumber k x2 +
        polygonalNumber k x3 + polygonalNumber k x4 + r := by
    have hsplit :
        ∀ (f : Fin k → ℕ),
          ∑ i : Fin k, f i = ∑ j ∈ Finset.range k, if h : j < k then f ⟨j, h⟩ else 0 := by
      intro f
      refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i _ => Finset.mem_range.mpr i.isLt)
        (fun i j _ _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [i.isLt])
    rw [hsplit]
    have hrange : Finset.range k =
        Finset.range 4 ∪ (Finset.Ico 4 (4 + r) ∪ Finset.Ico (4 + r) k) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range 4) (Finset.Ico 4 (4 + r) ∪ Finset.Ico (4 + r) k) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hj1 hj2; omega
    have hdisj2 : Disjoint (Finset.Ico 4 (4 + r)) (Finset.Ico (4 + r) k) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Ico] at hj1 hj2; omega
    rw [hrange, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hs4 : ∑ j ∈ Finset.range 4, (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) =
        polygonalNumber k x1 + polygonalNumber k x2 +
        polygonalNumber k x3 + polygonalNumber k x4 := by
      simp [Finset.sum_range_succ, x, show 0 < k by omega, show 1 < k by omega,
        show 2 < k by omega, show 3 < k by omega]
    have hsr : ∑ j ∈ Finset.Ico 4 (4 + r),
        (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) = r := by
      have : ∀ j ∈ Finset.Ico 4 (4 + r),
          (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) = 1 := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        have hjk : j < k := by omega
        simp [hjk, x, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
          show j ≠ 3 by omega, hj.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico]; simp
    have hsz : ∑ j ∈ Finset.Ico (4 + r) k,
        (if h : j < k then polygonalNumber k (x ⟨j, h⟩) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have hjk : j < k := hj.2
      simp [hjk, x, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show ¬(j < 4 + r) by omega]
    rw [hs4, hsr, hsz]; omega
  rw [hsum_eq]; exact hn

end ClassicalNumberTheory
