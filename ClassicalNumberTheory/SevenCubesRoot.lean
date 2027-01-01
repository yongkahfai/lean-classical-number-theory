module

public import ClassicalNumberTheory.CubeRootMod
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Squarefree

/-!
# The root in Siksek's seven-cube criterion

The common modulus can have any number of distinct prime factors congruent
to 5 modulo 6, with or without the prime 3. CRT works even when the target
shares a prime factor with the modulus.
-/

@[expose] public section

namespace ClassicalNumberTheory

private theorem cube_root_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p = 3 ∨ p % 6 = 5)) (n : ℕ) :
    ∃ x, x^3 ≡ n [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [Nat.ModEq, Nat.mod_one]⟩
  | @insert p s hp ih =>
    obtain ⟨pp, hclass⟩ := hs p (Finset.mem_insert_self _ _)
    have sub := fun q (hq : q ∈ s) => hs q (Finset.mem_insert_of_mem hq)
    have cop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes pp (sub q hq).1).mpr fun e => hp (e ▸ hq)
    obtain ⟨a, ha⟩ : ∃ a, a^3 ≡ n [MOD p] := by
      rcases hclass with rfl | h
      · refine ⟨n, ?_⟩
        change n^3 % 3 = n % 3
        rw [Nat.pow_mod]
        have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases h with e | e | e <;> rw [e]
      · obtain ⟨a, _, ha⟩ := exists_cube_root_mod_prime pp (by omega) n
        exact ⟨a, ha⟩
    obtain ⟨b, hb⟩ := ih sub
    obtain ⟨x, hx, hy⟩ := Nat.chineseRemainder cop a b
    rw [Finset.prod_insert hp]
    exact ⟨x, (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨(hx.pow 3).trans ha, (hy.pow 3).trans hb⟩⟩

/-- The hypotheses on prime factors imply that multiplication by two is invertible. -/
theorem existsUnique_siksek_root {M : ℕ} (hs : Squarefree M)
    (hp : ∀ p : ℕ, p.Prime → p ∣ M → p = 3 ∨ p % 6 = 5) (n : ℕ) :
    ∃! t : ℕ, t < M ∧ n ≡ 8*t^3 [MOD M] := by
  have pos := Nat.pos_of_ne_zero hs.ne_zero
  have odd : M % 2 = 1 := by
    by_contra h
    have := hp 2 Nat.prime_two (by omega)
    omega
  let f : Fin M → Fin M := fun t => ⟨8*t.val^3 % M, Nat.mod_lt _ pos⟩
  have surj : Function.Surjective f := by
    intro y
    have good (p : ℕ) (h : p ∈ M.primeFactors) :=
      And.intro (Nat.prime_of_mem_primeFactors h)
        (hp p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h))
    obtain ⟨x, hx⟩ := cube_root_product M.primeFactors good y.val
    rw [Nat.prod_primeFactors_of_squarefree hs] at hx
    obtain ⟨d, hd⟩ : ∃ d, 2*d ≡ x [MOD M] := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · exact ⟨x/2, by rw [show 2*(x/2) = x by omega]⟩
      · refine ⟨(x+M)/2, ?_⟩
        rw [show 2*((x+M)/2) = x+M by omega]
        simp [Nat.ModEq]
    refine ⟨⟨d % M, Nat.mod_lt _ pos⟩, Fin.ext ?_⟩
    have he := (((Nat.mod_modEq d M).mul_left 2).trans hd).pow 3
    rw [mul_pow, show (2:ℕ)^3 = 8 by rfl] at he
    exact Eq.trans (he.trans hx) (Nat.mod_eq_of_lt y.isLt)
  obtain ⟨t, ht⟩ := surj ⟨n % M, Nat.mod_lt _ pos⟩
  refine ⟨t.val, ⟨t.isLt, congrArg Fin.val ht.symm⟩, ?_⟩
  rintro u ⟨hu, he⟩
  have eq : f ⟨u, hu⟩ = f t := by rw [ht]; exact Fin.ext he.symm
  exact congrArg Fin.val (Finite.injective_iff_surjective.mpr surj eq)

/-- Reduce a common root to any divisor of the common modulus. -/
theorem siksek_root_of_dvd {n M t m : ℕ} (ht : n ≡ 8*t^3 [MOD M]) (hd : m ∣ M) :
    n ≡ 8*(t % m)^3 [MOD m] :=
  (ht.of_dvd hd).trans (((Nat.mod_modEq t m).pow 3).mul_left 8).symm

end ClassicalNumberTheory
