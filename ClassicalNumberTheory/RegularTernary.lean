module

public import ClassicalNumberTheory.SumThreeSquares

/-!
# The Regular Ternary Forms `X² + Y² + 2Z²` and `X² + 2Y² + 3Z²`

Complete characterizations of the natural numbers represented over `ℤ` by two regular diagonal
ternary forms, both deduced from Legendre's three-square theorem:

- `regular_1_1_2_iff`: `n = X² + Y² + 2Z²` iff `n` is not of the form `4 ^ a * (16 * b + 14)`.
- `regular_1_2_3_iff`: `n = X² + 2Y² + 3Z²` iff `n` is not of the form `4 ^ a * (16 * b + 10)`.

## Method

For `X² + Y² + 2Z²`, the identity `2(x² + y² + 2z²) = (x + y)² + (x - y)² + (2z)²` reduces the
question to whether `2n` is a sum of three squares.

For `X² + 2Y² + 3Z²`, the identity
`6(x² + 2y² + 3z²) = (x + 2y - 3z)² + (x + 2y + 3z)² + (2x - 2y)²` shows that `6n` is a sum of
three squares whenever `n` is represented. Conversely, if `3 ∤ n`, the three squares can be
reordered and their signs chosen so that the identity can be inverted. If `n = 3u`, then
`3(x² + y² + 2z²) = (y + 2z)² + 2(y - z)² + 3x²` reduces the question to `X² + Y² + 2Z²`.

## Credit and prior work

The reduction of `X² + 2Y² + 3Z²` to three squares through `6n`, and the step for multiples of
`3`, follow Kenta Kitamura's earlier Lean 4 proof in
<https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen> (August 2026, Apache-2.0).
Both characterizations are classical (see Dickson, *Modern Elementary Theory of Numbers*, and
Jones and Pall, Acta Math. 70) and were formalized in Lean 4 before this module; the README
lists the earlier formalizations.

## Dependencies

This module adds no new use of Dirichlet's theorem, but it uses
`legendre_sum_three_squares_int_iff`. Both theorems therefore depend on Mathlib's Dirichlet
theorem on primes in arithmetic progressions, and through it on real and complex analysis.
-/

@[expose] public section

namespace ClassicalNumberTheory

private lemma int_sq_emod_two (t : ℤ) : t ^ 2 % 2 = t % 2 := by
  rcases Int.emod_two_eq_zero_or_one t with h | h <;> simp [pow_two, Int.mul_emod, h]

/-- Either `3 ∣ t` and `9 ∣ t²`, or `3 ∤ t` and `t² ≡ 1 (mod 3)`. -/
private lemma int_sq_three_cases (t : ℤ) :
    (t % 3 = 0 ∧ t ^ 2 % 9 = 0) ∨ (t % 3 ≠ 0 ∧ t ^ 2 % 3 = 1) := by
  have h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h with h | h | h
  · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero h
    exact Or.inl ⟨h, Int.emod_eq_zero_of_dvd ⟨k ^ 2, by ring⟩⟩
  · exact Or.inr ⟨by omega, by rw [sq, Int.mul_emod, h]; norm_num⟩
  · exact Or.inr ⟨by omega, by rw [sq, Int.mul_emod, h]; norm_num⟩

/-- Three squares with an even sum can be reordered so that the last root is even and the first
two roots have the same parity. -/
private lemma exists_reorder_parity {m a b c : ℤ} (h : 2 * m = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ A B C : ℤ, 2 * m = A ^ 2 + B ^ 2 + C ^ 2 ∧ A % 2 = B % 2 ∧ C % 2 = 0 := by
  have ha := int_sq_emod_two a
  have hb := int_sq_emod_two b
  have hc := int_sq_emod_two c
  by_cases hc0 : c % 2 = 0
  · exact ⟨a, b, c, h, by omega, hc0⟩
  by_cases hb0 : b % 2 = 0
  · exact ⟨a, c, b, by linarith, by omega, hb0⟩
  · exact ⟨b, c, a, by linarith, by omega, by omega⟩

/-- The sign of an integer prime to `3` can be chosen to make it `≡ 1 (mod 3)`. -/
private lemma exists_sign_mod_three {t : ℤ} (ht : t % 3 ≠ 0) :
    ∃ s : ℤ, s ^ 2 = t ^ 2 ∧ s % 3 = 1 ∧ s % 2 = t % 2 := by
  have h : t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h with h | h
  · exact ⟨t, rfl, h, rfl⟩
  · exact ⟨-t, by ring, by omega, by omega⟩

/-- `X² + Y² + 2Z²` represents `n` iff `2n` is a sum of three squares. -/
private lemma represents_1_1_2_iff_two_mul (n : ℤ) :
    (∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + 2 * Z ^ 2 = n) ↔
      ∃ x y z : ℤ, 2 * n = x ^ 2 + y ^ 2 + z ^ 2 := by
  constructor
  · rintro ⟨X, Y, Z, rfl⟩
    exact ⟨X + Y, X - Y, 2 * Z, by ring⟩
  · rintro ⟨x, y, z, h⟩
    obtain ⟨A, B, C, hABC, hAB, hC⟩ := exists_reorder_parity h
    obtain ⟨s, hs⟩ : (2 : ℤ) ∣ A - B := by omega
    obtain ⟨t, rfl⟩ : (2 : ℤ) ∣ C := by omega
    obtain rfl : A = B + 2 * s := by linarith
    exact ⟨B + s, s, t, by linarith⟩

/-- If `X² + 2Y² + 3Z²` represents `n`, then `6n` is a sum of three squares. -/
private lemma six_mul_of_represents_1_2_3 {n : ℤ}
    (h : ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = n) :
    ∃ x y z : ℤ, 6 * n = x ^ 2 + y ^ 2 + z ^ 2 := by
  obtain ⟨X, Y, Z, rfl⟩ := h
  exact ⟨X + 2 * Y - 3 * Z, X + 2 * Y + 3 * Z, 2 * X - 2 * Y, by ring⟩

/-- If `3 ∤ n` and `6n` is a sum of three squares, then `X² + 2Y² + 3Z²` represents `n`
(Kitamura's reduction). -/
private lemma represents_1_2_3_of_six_mul {n : ℤ} (hn : n % 3 ≠ 0)
    (h : ∃ x y z : ℤ, 6 * n = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = n := by
  obtain ⟨x, y, z, h⟩ := h
  obtain ⟨a, b, c, habc, hab, hc⟩ :=
    exists_reorder_parity (m := 3 * n) (a := x) (b := y) (c := z) (by linarith)
  have ha3 := int_sq_three_cases a
  have hb3 := int_sq_three_cases b
  have hc3 := int_sq_three_cases c
  -- The squares sum to `0` modulo `3` but not modulo `9`, so no root is divisible by `3`.
  obtain ⟨A, hA, hA3, hA2⟩ := exists_sign_mod_three (t := a) (by omega)
  obtain ⟨B, hB, hB3, hB2⟩ := exists_sign_mod_three (t := b) (by omega)
  obtain ⟨C, hC, hC3, hC2⟩ := exists_sign_mod_three (t := c) (by omega)
  obtain ⟨Z, hZ⟩ : (6 : ℤ) ∣ B - A := by omega
  obtain ⟨Y, hY⟩ : (6 : ℤ) ∣ A + B + C := by omega
  obtain rfl : B = A + 6 * Z := by linarith
  obtain rfl : C = 6 * Y - 2 * A - 6 * Z := by linarith
  refine ⟨A + 3 * Z - 2 * Y, Y, Z, ?_⟩
  rw [← hA, ← hB, ← hC] at habc
  linarith

/-- If `X² + Y² + 2Z²` represents `u`, then `X² + 2Y² + 3Z²` represents `3u`. -/
private lemma represents_1_2_3_three_mul {u : ℤ}
    (h : ∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + 2 * Z ^ 2 = u) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = 3 * u := by
  obtain ⟨X, Y, Z, rfl⟩ := h
  exact ⟨Y + 2 * Z, Y - Z, X, by ring⟩

private lemma two_mul_exceptional_iff (n : ℕ) :
    (∃ a b : ℕ, 2 * n = 4 ^ a * (8 * b + 7)) ↔ ∃ a b : ℕ, n = 4 ^ a * (16 * b + 14) := by
  constructor
  · rintro ⟨a, b, h⟩
    cases a with
    | zero => rw [pow_zero, one_mul] at h; omega
    | succ a =>
      have h' : 2 * n = 2 * (4 ^ a * (16 * b + 14)) := by rw [h]; ring
      exact ⟨a, b, by omega⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a + 1, b, by ring⟩

private lemma six_mul_exceptional_iff (n : ℕ) :
    (∃ a b : ℕ, 6 * n = 4 ^ a * (8 * b + 7)) ↔ ∃ a b : ℕ, n = 4 ^ a * (16 * b + 10) := by
  constructor
  · rintro ⟨a, b, h⟩
    have h3 : 3 ∣ 8 * b + 7 := by
      have hcop : Nat.Coprime 3 (4 ^ a) := Nat.Coprime.pow_right a (by norm_num)
      exact hcop.dvd_of_dvd_mul_left ⟨2 * n, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, b = 3 * k + 1 := ⟨b / 3, by omega⟩
    cases a with
    | zero => rw [pow_zero, one_mul] at h; omega
    | succ a =>
      have h' : 6 * n = 6 * (4 ^ a * (16 * k + 10)) := by rw [h]; ring
      exact ⟨a, k, by omega⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a + 1, 3 * b + 1, by ring⟩

/-- **Characterization of `X² + Y² + 2Z²`**: a natural number `n` is represented over `ℤ` by
`X² + Y² + 2Z²` iff it is not of the form `4 ^ a * (16 * b + 14)`. -/
theorem regular_1_1_2_iff (n : ℕ) :
    (∃ X Y Z : ℤ, X ^ 2 + Y ^ 2 + 2 * Z ^ 2 = (n : ℤ)) ↔
      ¬ ∃ a b : ℕ, n = 4 ^ a * (16 * b + 14) := by
  have hL := legendre_sum_three_squares_int_iff (2 * n)
  rw [two_mul_exceptional_iff] at hL
  push_cast at hL
  exact (represents_1_1_2_iff_two_mul n).trans hL

/-- **Characterization of `X² + 2Y² + 3Z²`**: a natural number `n` is represented over `ℤ` by
`X² + 2Y² + 3Z²` iff it is not of the form `4 ^ a * (16 * b + 10)`. -/
theorem regular_1_2_3_iff (n : ℕ) :
    (∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = (n : ℤ)) ↔
      ¬ ∃ a b : ℕ, n = 4 ^ a * (16 * b + 10) := by
  have hL := legendre_sum_three_squares_int_iff (6 * n)
  rw [six_mul_exceptional_iff] at hL
  push_cast at hL
  refine ⟨fun h => hL.mp (six_mul_of_represents_1_2_3 h), fun hnot => ?_⟩
  by_cases h3 : 3 ∣ n
  · obtain ⟨u, rfl⟩ := h3
    have hu : ¬ ∃ a b : ℕ, u = 4 ^ a * (16 * b + 14) := by
      rintro ⟨a, b, rfl⟩
      exact hnot ⟨a, 3 * b + 2, by ring⟩
    push_cast
    exact represents_1_2_3_three_mul ((regular_1_1_2_iff u).mpr hu)
  · exact represents_1_2_3_of_six_mul (by omega) (hL.mpr hnot)

end ClassicalNumberTheory
