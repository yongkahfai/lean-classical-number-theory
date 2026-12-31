module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Cube roots modulo prime powers for primes `p ≡ 2 (mod 3)`

If `3` does not divide `φ M`, cubing is a bijection on the units modulo `M`, so every `n`
coprime to `M` is a cube modulo `M`. The cube root is given explicitly as `n ^ e % M` with
`3 e ≡ 1 (mod φ M)`, using Euler's theorem `Nat.ModEq.pow_totient` (the argument of
Dickson 1928, Lemma 1, in exponent form).

- `exists_cube_root_mod_of_totient`: the general statement for any modulus `M`.
- `not_three_dvd_totient_prime_pow`: `3 ∤ φ (p ^ k)` for every prime `p ≡ 2 (mod 3)`.
- `exists_cube_root_mod_prime_pow`: every `n` with `p ∤ n` is a cube modulo `p ^ k`.
- `exists_cube_root_mod_prime`: every `n` is a cube modulo `p`.

Products of distinct prime powers can be handled through `exists_cube_root_mod_of_totient`,
since `φ` is multiplicative. This module does not depend on the Dirichlet theorem on primes
in arithmetic progressions.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- If `3 ∤ φ M`, every `n` coprime to `M` is congruent to a cube `d ^ 3` with `d < M`. -/
theorem exists_cube_root_mod_of_totient {M n : ℕ} (hM : 0 < M) (hφ : ¬ 3 ∣ Nat.totient M)
    (hn : n.Coprime M) : ∃ d < M, d ^ 3 ≡ n [MOD M] := by
  have hpow : n ^ Nat.totient M ≡ 1 [MOD M] := Nat.ModEq.pow_totient hn
  obtain ⟨e, he⟩ : ∃ e, 3 * e = Nat.totient M + 1 ∨ 3 * e = 2 * Nat.totient M + 1 := by
    rcases (by omega : Nat.totient M % 3 = 1 ∨ Nat.totient M % 3 = 2) with h | h
    · exact ⟨(2 * Nat.totient M + 1) / 3, Or.inr (by omega)⟩
    · exact ⟨(Nat.totient M + 1) / 3, Or.inl (by omega)⟩
  refine ⟨n ^ e % M, Nat.mod_lt _ hM, ?_⟩
  refine ((Nat.mod_modEq _ _).pow 3).trans ?_
  rw [← pow_mul, mul_comm e 3]
  rcases he with he | he
  · rw [he, pow_succ]
    simpa using hpow.mul_right n
  · rw [he, pow_succ, show 2 * Nat.totient M = Nat.totient M * 2 by ring, pow_mul]
    simpa using (hpow.pow 2).mul_right n

/-- `3 ∤ φ (p ^ k)` for every prime `p ≡ 2 (mod 3)`. -/
theorem not_three_dvd_totient_prime_pow {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (k : ℕ) :
    ¬ 3 ∣ Nat.totient (p ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [Nat.totient_prime_pow hp hk]
  intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
  · have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  · omega

/-- For a prime `p ≡ 2 (mod 3)` and `p ∤ n`, `n` is a cube modulo `p ^ k`. -/
theorem exists_cube_root_mod_prime_pow {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (k : ℕ) {n : ℕ}
    (hn : ¬ p ∣ n) : ∃ d < p ^ k, d ^ 3 ≡ n [MOD p ^ k] :=
  exists_cube_root_mod_of_totient (pow_pos hp.pos k) (not_three_dvd_totient_prime_pow hp h3 k)
    (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.2 hn)).symm

/-- For a prime `p ≡ 2 (mod 3)`, every `n` is a cube modulo `p`. -/
theorem exists_cube_root_mod_prime {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (n : ℕ) :
    ∃ d < p, d ^ 3 ≡ n [MOD p] := by
  by_cases hn : p ∣ n
  · exact ⟨0, hp.pos, by simpa using (Nat.modEq_zero_iff_dvd.2 hn).symm⟩
  · simpa using exists_cube_root_mod_prime_pow hp h3 1 hn

end ClassicalNumberTheory
