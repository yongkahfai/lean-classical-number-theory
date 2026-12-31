module

public import ClassicalNumberTheory.CubeIdentity
public import ClassicalNumberTheory.CubeRootMod
public import ClassicalNumberTheory.EightCubesFill

/-!
# Eight cubes for every `n ≥ 12 · 83 ^ 3 · 101 ^ 6`

- `eight_cubes_of_ge_B`: every `n ≥ 7283561068220327844 = 12 · 83 ^ 3 · 101 ^ 6` is a sum of
  eight cubes.

Let `g` be the least class prime (prime `≡ 5 (mod 6)`) not dividing `n`, and let `j = 3` if
`g < 23` and `j = 2` otherwise. The sieve bound gives `12 · 83 ^ 3 · g ^ (3 j) ≤ n`. Let `x` be
the largest number with `12 g ^ (3 j) x ^ 3 ≤ n`, so `x ≥ 83`, and take a product `Q` of distinct
class primes with `x < Q ≤ 23 x / 20` (fill lemma). Put `A = g ^ j Q` and `E = g ^ (3 - j) Q ^ 2`,
so `A E = (g Q) ^ 3`, and `E` is prime to `6`.

- A cube root `δ < A` of `n` modulo `A` exists, since cubing is a bijection modulo every class
  prime power and `g ∤ n` (Chinese remainder theorem over the primes of `A`).
- Then `n = δ ^ 3 + A (6 A ^ 2 + N)` with `22 ^ 3 E ≤ N < 6 A ^ 2`, by the choice of `x` and the
  window inequality `(7 + 22 ^ 3 / g ^ (3 j - 3)) (23 / 20) ^ 3 ≤ 12`.
- `N = E γ ^ 3 + 6 (u ^ 2 + v ^ 2 + w ^ 2)` with `γ ≤ 22` (residues modulo `96` and the
  three-square theorem), and `u ^ 2 + v ^ 2 + w ^ 2 < A ^ 2`.
- So `n = δ ^ 3 + (g Q γ) ^ 3 + 6 A (A ^ 2 + u ^ 2 + v ^ 2 + w ^ 2)`, and the last term is a sum
  of six cubes.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- Cube roots modulo `g ^ a Q` for a class prime `g ∤ n` and a product `Q` of distinct class
primes (which may divide `n`). -/
theorem exists_cube_root_mod_classProd {g n : ℕ} (hg : ClassPrime g) (hgn : ¬ g ∣ n) {Q : ℕ}
    (hQ : ClassProd Q) : ∀ a, ∃ d, d ^ 3 ≡ n [MOD g ^ a * Q] := by
  induction hQ with
  | one =>
    intro a
    obtain ⟨d, -, hd⟩ := exists_cube_root_mod_prime_pow hg.1 (by have := hg.2; omega) a hgn
    exact ⟨d, by simpa using hd⟩
  | @mul p Q hp hpQ _ ih =>
    intro a
    by_cases hpg : p = g
    · subst hpg
      obtain ⟨d, hd⟩ := ih (a + 1)
      exact ⟨d, by rwa [show p ^ a * (p * Q) = p ^ (a + 1) * Q by ring]⟩
    · obtain ⟨d1, hd1⟩ := ih a
      obtain ⟨d2, -, hd2⟩ := exists_cube_root_mod_prime hp.1 (by have := hp.2; omega) n
      have hcop : Nat.Coprime (g ^ a * Q) p := by
        refine ((Nat.Prime.coprime_iff_not_dvd hp.1).2 fun h => ?_).symm
        rcases (Nat.Prime.dvd_mul hp.1).1 h with h1 | h1
        · exact hpg ((Nat.prime_dvd_prime_iff_eq hp.1 hg.1).1 (hp.1.dvd_of_dvd_pow h1))
        · exact hpQ h1
      obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop d1 d2
      refine ⟨c, ?_⟩
      rw [show g ^ a * (p * Q) = (g ^ a * Q) * p by ring]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
        ⟨(hc1.pow 3).trans hd1, (hc2.pow 3).trans hd2⟩

theorem coprime_six_of_mod {m : ℕ} (h : m % 6 = 1 ∨ m % 6 = 5) : Nat.Coprime 6 m := by
  rw [Nat.Coprime, Nat.gcd_rec]
  rcases h with h | h <;> rw [h] <;> norm_num

theorem mod_two_three_of_coprime_six {E : ℕ} (h : Nat.Coprime 6 E) : E % 2 = 1 ∧ E % 3 ≠ 0 := by
  constructor
  · by_contra h2
    have h1 : 2 ∣ Nat.gcd 6 E := Nat.dvd_gcd (by norm_num) (Nat.dvd_of_mod_eq_zero (by omega))
    rw [Nat.Coprime.gcd_eq_one h] at h1
    norm_num at h1
  · intro h3
    have h1 : 3 ∣ Nat.gcd 6 E := Nat.dvd_gcd (by norm_num) (Nat.dvd_of_mod_eq_zero h3)
    rw [Nat.Coprime.gcd_eq_one h] at h1
    norm_num at h1

/-- The main construction, for a given class prime `g ∤ n` and exponent `j ≤ 3`. -/
theorem eight_cubes_core (n g j : ℕ) (hg : ClassPrime g) (hgn : ¬ g ∣ n) (hj : j ≤ 3)
    (hC : 129554216 * g ^ 3 ≤ 10831 * g ^ (3 * j)) (hn : 12 * 83 ^ 3 * g ^ (3 * j) ≤ n) :
    IsSumCubes 8 n := by
  classical
  have hg0 : 0 < g := hg.1.pos
  set G := g ^ j with hG
  have hG3 : G ^ 3 = g ^ (3 * j) := by rw [hG, ← pow_mul, mul_comm]
  have hG0 : 0 < G := pow_pos hg0 j
  -- the largest `x` with `12 G ^ 3 x ^ 3 ≤ n`
  have hex : ∃ x, n < 12 * G ^ 3 * (x + 1) ^ 3 := ⟨n, by
    have h1 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 12 * G ^ 3 := by have := pow_pos hG0 3; omega
    nlinarith⟩
  set x := Nat.find hex with hxdef
  have hx1 : n < 12 * G ^ 3 * (x + 1) ^ 3 := Nat.find_spec hex
  have hx2 : 12 * G ^ 3 * x ^ 3 ≤ n := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0]; simp
    · have := Nat.find_min hex (show x - 1 < x by omega)
      rw [show x - 1 + 1 = x by omega] at this
      omega
  have hx83 : 83 ≤ x := by
    by_contra hlt
    have h1 : (x + 1) ^ 3 ≤ 83 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 12 * G ^ 3 * (x + 1) ^ 3 ≤ 12 * 83 ^ 3 * g ^ (3 * j) := by
      rw [← hG3]
      calc 12 * G ^ 3 * (x + 1) ^ 3 ≤ 12 * G ^ 3 * 83 ^ 3 := Nat.mul_le_mul_left _ h1
        _ = 12 * 83 ^ 3 * G ^ 3 := by ring
    omega
  obtain ⟨Q, hQ, hxQ, hQx⟩ := exists_classProd_fill x hx83
  have hQ0 : 0 < Q := hQ.pos
  set A := G * Q with hA
  set E := g ^ (3 - j) * Q ^ 2 with hE
  have hA0 : 0 < A := Nat.mul_pos hG0 hQ0
  have hAE : A * E = (g * Q) ^ 3 := by
    have : g ^ j * g ^ (3 - j) = g ^ 3 := by rw [← pow_add, Nat.add_sub_cancel' hj]
    calc A * E = (g ^ j * g ^ (3 - j)) * Q ^ 3 := by rw [hA, hE, hG]; ring
      _ = (g * Q) ^ 3 := by rw [this]; ring
  have hE6 : Nat.Coprime 6 E :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (coprime_six_of_mod (Or.inr hg.2)))
      (Nat.Coprime.pow_right _ (coprime_six_of_mod hQ.mod_six))
  obtain ⟨hE2, hE3⟩ := mod_two_three_of_coprime_six hE6
  -- the cube root of `n` modulo `A`
  obtain ⟨d0, hd0⟩ := exists_cube_root_mod_classProd hg hgn hQ j
  set δ := d0 % A with hδ
  have hδA : δ < A := Nat.mod_lt _ hA0
  have hδn : δ ^ 3 ≡ n [MOD A] := ((Nat.mod_modEq d0 A).pow 3).trans hd0
  -- the size estimates
  have hQX : 8000 * Q ^ 3 ≤ 12167 * x ^ 3 := by
    have := Nat.pow_le_pow_left hQx 3
    calc 8000 * Q ^ 3 = (20 * Q) ^ 3 := by ring
      _ ≤ (23 * x) ^ 3 := this
      _ = 12167 * x ^ 3 := by ring
  have hC' : 129554216 * g ^ 3 ≤ 10831 * G ^ 3 := by rw [hG3]; exact hC
  have hwin : Q ^ 3 * (7 * G ^ 3 + 10648 * g ^ 3) ≤ 12 * G ^ 3 * x ^ 3 := by
    have e1 := Nat.mul_le_mul_right (7 * G ^ 3 + 10648 * g ^ 3) hQX
    have e2 := Nat.mul_le_mul_left (x ^ 3) hC'
    have : 8000 * (Q ^ 3 * (7 * G ^ 3 + 10648 * g ^ 3)) ≤ 8000 * (12 * G ^ 3 * x ^ 3) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  have hA3 : A ^ 3 = G ^ 3 * Q ^ 3 := by rw [hA]; ring
  have hgQ : (g * Q) ^ 3 = g ^ 3 * Q ^ 3 := by ring
  have hlow : 7 * A ^ 3 + 10648 * (g * Q) ^ 3 ≤ n := by
    rw [hA3, hgQ]
    nlinarith
  have hδ3 : δ ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hδA.le 3
  have hδle : δ ^ 3 ≤ n := by nlinarith
  have hup : n < 12 * A ^ 3 := by
    have h1 : (x + 1) ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hxQ 3
    have h2 : 12 * G ^ 3 * (x + 1) ^ 3 ≤ 12 * A ^ 3 := by
      rw [hA3]
      calc 12 * G ^ 3 * (x + 1) ^ 3 ≤ 12 * G ^ 3 * Q ^ 3 := Nat.mul_le_mul_left _ h1
        _ = 12 * (G ^ 3 * Q ^ 3) := by ring
    omega
  -- `n = δ ^ 3 + A M`
  obtain ⟨M, hM⟩ : A ∣ n - δ ^ 3 := (Nat.modEq_iff_dvd' hδle).1 hδn
  have hnM : n = δ ^ 3 + A * M := by omega
  have hMlow : A * (6 * A ^ 2 + 22 ^ 3 * E) ≤ A * M := by
    have : A * (6 * A ^ 2 + 22 ^ 3 * E) = 6 * A ^ 3 + 10648 * (A * E) := by ring
    rw [this, hAE]
    omega
  have hMlow' : 6 * A ^ 2 + 22 ^ 3 * E ≤ M := Nat.le_of_mul_le_mul_left hMlow hA0
  have hMup : M < 12 * A ^ 2 := by
    have : A * M < A * (12 * A ^ 2) := by
      have : A * (12 * A ^ 2) = 12 * A ^ 3 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  -- `N = M - 6 A ^ 2`
  obtain ⟨γ, -, u, v, w, hN⟩ :=
    exists_cube_add_six_mul_sum_three_sq E (M - 6 * A ^ 2) hE2 hE3 (by omega)
  have hk : u ^ 2 + v ^ 2 + w ^ 2 ≤ A ^ 2 := by omega
  have h6 := isSumCubes_six_of_sum_sq A u v w hk
  have hsum : n = δ ^ 3 + ((g * Q * γ) ^ 3 + 6 * A * (A ^ 2 + (u ^ 2 + v ^ 2 + w ^ 2))) := by
    have hM' : M = 6 * A ^ 2 + (E * γ ^ 3 + 6 * (u ^ 2 + v ^ 2 + w ^ 2)) := by omega
    have hc : (g * Q * γ) ^ 3 = A * E * γ ^ 3 := by rw [hAE]; ring
    rw [hnM, hM', hc]
    ring
  rw [hsum]
  exact (isSumCubes_one_cube δ).add ((isSumCubes_one_cube (g * Q * γ)).add h6)

/-- **Large `n`.** Every `n ≥ 12 · 83 ^ 3 · 101 ^ 6 = 7283561068220327844` is a sum of eight
cubes. -/
theorem eight_cubes_of_ge_B (n : ℕ) (hn : 7283561068220327844 ≤ n) : IsSumCubes 8 n := by
  classical
  have hex : ∃ g, ClassPrime g ∧ ¬ g ∣ n := exists_classPrime_not_dvd n (by omega)
  have hg := Nat.find_spec hex
  have hmin : ∀ p, ClassPrime p → p < Nat.find hex → p ∣ n := fun p hp hpg => by
    by_contra h
    exact Nat.find_min hex hpg ⟨hp, h⟩
  obtain ⟨hs1, hs2⟩ := sieve_bound n hn (Nat.find hex) hg.1 hmin
  have hg5 : 5 ≤ Nat.find hex := by have := hg.1.2; omega
  by_cases h23 : Nat.find hex < 23
  · refine eight_cubes_core n (Nat.find hex) 3 hg.1 hg.2 le_rfl ?_ (hs1 h23)
    have h6 : 5 ^ 6 ≤ (Nat.find hex) ^ 6 := Nat.pow_le_pow_left hg5 6
    calc 129554216 * Nat.find hex ^ 3 ≤ (10831 * 5 ^ 6) * Nat.find hex ^ 3 :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (10831 * Nat.find hex ^ 6) * Nat.find hex ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6)
      _ = 10831 * Nat.find hex ^ (3 * 3) := by ring
  · refine eight_cubes_core n (Nat.find hex) 2 hg.1 hg.2 (by norm_num) ?_ (hs2 (by omega))
    have h3 : 23 ^ 3 ≤ (Nat.find hex) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc 129554216 * Nat.find hex ^ 3 ≤ (10831 * 23 ^ 3) * Nat.find hex ^ 3 :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (10831 * Nat.find hex ^ 3) * Nat.find hex ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
      _ = 10831 * Nat.find hex ^ (3 * 2) := by ring

end ClassicalNumberTheory
