module

public import ClassicalNumberTheory.CubeAscent
public import ClassicalNumberTheory.GaussEureka

/-!
# Watson's identity and Siksek's single-modulus criterion

S. Siksek, Algebra & Number Theory 10 (2016), pp. 2095–2097,
Theorem 2, equation (4) and Lemma 2.1. We work directly with a candidate
root t and clear the denominators in the two inequalities. No factorization
conditions on the modulus are needed once the root is given.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- Gauss's theorem in the doubled triangular-number normalization. -/
theorem exists_three_pronic (k : ℕ) (hk : k % 2 = 0) :
    ∃ x y z : ℕ, k = x * (x + 1) + y * (y + 1) + z * (z + 1) := by
  have tri (a : ℕ) : 2 * (a * (a - 1) / 2) = (a - 1) * (a - 1 + 1) := by
    rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self a))]
    cases a <;> simp [Nat.mul_comm]
  obtain ⟨a, b, c, h⟩ := gauss_eureka (k / 2)
  exact ⟨a - 1, b - 1, c - 1, by rw [← tri, ← tri, ← tri]; omega⟩

/-- Equation (4) with the bounds needed for natural subtraction. -/
theorem watson_siksek_identity (r x y z : ℕ) (hx : x ≤ r) (hy : y ≤ r) (hz : z ≤ r) :
    (r + 1 + x)^3 + (r - x)^3 + (r + 1 + y)^3 + (r - y)^3 +
      (r + 1 + z)^3 + (r - z)^3 =
    (6*r + 3) * (r^2 + r + 1 + (x*(x+1) + y*(y+1) + z*(z+1))) := by
  zify [hx, hy, hz]
  ring

theorem isSumCubes_watson_cube (r t k : ℕ) (he : k % 2 = 0) (hk : k ≤ r^2 + r) :
    IsSumCubes 7 ((6*r + 3) * (r^2 + r + 1 + k) + t^3) := by
  obtain ⟨x, y, z, h⟩ := exists_three_pronic k he
  have bound (a : ℕ) (ha : a * (a + 1) ≤ k) : a ≤ r := by
    by_contra! hlt
    nlinarith
  rw [h, ← watson_siksek_identity r x y z (bound x (by omega))
    (bound y (by omega)) (bound z (by omega))]
  exact ((((((isSumCubes_one_cube _).add (isSumCubes_one_cube _)).add (isSumCubes_one_cube _)).add
    (isSumCubes_one_cube _)).add (isSumCubes_one_cube _)).add (isSumCubes_one_cube _)).add
    (isSumCubes_one_cube _)

theorem isSumCubes_watson (r t k : ℕ) (he : k % 2 = 0) (hk : k ≤ r^2 + r) :
    IsSumCubes 7 ((6*r + 3) * (r^2 + r + 1 + k) + 8*t^3) := by
  simpa only [mul_pow, show (2:ℕ)^3 = 8 by rfl] using isSumCubes_watson_cube r (2*t) k he hk

/-- With a seventh cube of opposite parity the Watson construction also
applies to even targets. -/
theorem isSumCubes_seven_of_opposite_cube {n m t : ℕ} (hn : n % 2 ≠ t^3 % 2) (hm : m % 6 = 3)
    (ht : n ≡ t^3 [MOD m])
    (lo : m^3 + 27*m + 36*t^3 ≤ 36*n)
    (hi : 18*n ≤ m^3 + 9*m + 18*t^3) : IsSumCubes 7 n := by
  let r := m / 6
  have hr : m = 6*r + 3 := by unfold r; omega
  have mp : 0 < m := by omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega : t^3 ≤ n)).mp ht.symm
  have eq : n = m*q + t^3 := by omega
  have low : r^2 + r + 1 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ mp
    rw [hr] at lo eq ⊢
    linarith
  have high : q ≤ r^2 + r + 1 + (r^2 + r) := by
    apply Nat.le_of_mul_le_mul_left _ mp
    rw [hr] at hi eq ⊢
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le low
  have odd : q % 2 = 1 := by
    have h : m*q % 2 = 1 := by omega
    rw [Nat.mul_mod, show m % 2 = 1 by omega] at h
    simpa using h
  have even : k % 2 = 0 := by
    have h : r^2 % 2 = r % 2 := by
      rw [sq, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one r with hr' | hr' <;> rw [hr']
    omega
  rw [eq, hr, hk]
  exact isSumCubes_watson_cube r t k even (by omega)

/-- Integer version of Siksek's Lemma 2.1, allowing equality at both endpoints. -/
theorem isSumCubes_seven_of_root {n m t : ℕ} (hn : n % 2 = 1) (hm : m % 6 = 3)
    (ht : n ≡ 8*t^3 [MOD m])
    (lo : m^3 + 27*m + 288*t^3 ≤ 36*n)
    (hi : 18*n ≤ m^3 + 9*m + 144*t^3) : IsSumCubes 7 n := by
  apply isSumCubes_seven_of_opposite_cube (m := m) (t := 2*t) _ hm
  all_goals rw [mul_pow, show (2:ℕ)^3 = 8 by rfl]
  · exact ht
  · linarith
  · linarith
  · omega

end ClassicalNumberTheory
