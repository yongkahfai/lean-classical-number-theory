module

public import ClassicalNumberTheory.SevenCubesThreeStep
public import ClassicalNumberTheory.SevenCubesIdentity

/-!
# Descent for the unbounded seven-cube problem

A least counterexample above 454 either has no prime cube divisor or is
a prime cube times one of the 17 exceptions. The second case matters:
scaling gives a representation of the product only if the quotient is
representable. The verified initial interval forces that prime above 83273.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- An integer with no prime cube divisor. -/
def SevenCubeFree (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p^3 ∣ n

/-- The two remaining types of targets for a proof by descent. -/
def SevenTailCase (n : ℕ) : Prop :=
  SevenCubeFree n ∨
    ∃ p e : ℕ, p.Prime ∧ 83274 ≤ p ∧ e ∈ sevenCubeExceptions ∧ n = p^3 * e

private theorem exception_bound {e : ℕ} (he : e ∈ sevenCubeExceptions) : e ≤ 454 := by
  simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton] at he
  omega

/-- A proper cube factor reduces a least failure to an actual small exception. -/
theorem seven_least_failure {n : ℕ} (hn : 455 ≤ n) (bad : ¬ IsSumCubes 7 n)
    (before : ∀ m < n, 455 ≤ m → IsSumCubes 7 m) :
    262167127748627784 < n ∧ SevenTailCase n := by
  have large : 262167127748627784 < n := by
    by_contra! h
    exact bad (isSumCubes_seven_three_step n hn h)
  refine ⟨large, ?_⟩
  by_cases free : SevenCubeFree n
  · exact .inl free
  unfold SevenCubeFree at free
  push Not at free
  obtain ⟨p, hp, e, rfl⟩ := free
  have pos : 0 < e := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have smaller : e < p^3 * e := by
    simpa using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow (by decide : 3 ≠ 0) hp.one_lt) pos
  have fail : ¬ IsSumCubes 7 e := fun h => bad (h.scale p)
  have small : e ≤ 454 := by
    by_contra! h
    exact fail (before e smaller h)
  have he : e ∈ sevenCubeExceptions := by
    by_contra h
    exact fail ((isSumCubes_seven_iff_le_454 e small).mpr h)
  refine .inr ⟨p, e, hp, ?_, he, rfl⟩
  by_contra! h
  have := Nat.mul_le_mul (Nat.pow_le_pow_left (show p ≤ 83273 by omega) 3) small
  omega

/-- The complete classification is equivalent to covering just the two
tail cases beyond the computed interval. -/
theorem seven_classification_iff_tail :
    (∀ n, IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions) ↔
    (∀ n, 262167127748627784 < n → SevenTailCase n → IsSumCubes 7 n) := by
  constructor
  · intro all n large _
    exact (all n).mpr fun he => by have := exception_bound he; omega
  intro tail n
  by_cases small : n ≤ 454
  · exact isSumCubes_seven_iff_le_454 n small
  refine iff_of_true ?_ (fun he => small (exception_bound he))
  have hn : 455 ≤ n := by omega
  clear small
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra bad
    obtain ⟨large, kind⟩ := seven_least_failure hn bad ih
    exact bad (tail n large kind)

/-- Every exception becomes representable when scaled by the cube of
a number with a divisor in [2,83273]. There is no bound on the multiplier. -/
theorem isSumCubes_seven_exception_scale {e a d : ℕ} (he : e ∈ sevenCubeExceptions)
    (hd : d ∣ a) (low : 2 ≤ d) (high : d ≤ 83273) : IsSumCubes 7 (a^3 * e) := by
  have upper := Nat.mul_le_mul (Nat.pow_le_pow_left high 3) (exception_bound he)
  have good : IsSumCubes 7 (d^3 * e) := by
    apply (isSumCubes_seven_iff_three_step _ (by omega)).mpr
    by_cases big : 4 ≤ d
    · have emin : 15 ≤ e := by
        simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton] at he
        omega
      have bound := Nat.mul_le_mul (Nat.pow_le_pow_left big 3) emin
      exact fun h => by have := exception_bound h; omega
    have check : ∀ x ∈ sevenCubeExceptions, 2^3*x ∉ sevenCubeExceptions ∧
        3^3*x ∉ sevenCubeExceptions := by decide +kernel
    rcases show d = 2 ∨ d = 3 by omega with rfl | rfl
    · exact (check e he).1
    · exact (check e he).2
  obtain ⟨c, rfl⟩ := hd
  rw [mul_comm d c, mul_pow, mul_assoc]
  exact good.scale c

/-- A Watson window excludes a target without requiring a common sieve modulus. -/
def HasSevenWindow (n : ℕ) : Prop :=
  ∃ m t : ℕ, n % 2 ≠ t^3 % 2 ∧ m % 6 = 3 ∧ n ≡ t^3 [MOD m] ∧
    m^3 + 27*m + 36*t^3 ≤ 36*n ∧ 18*n ≤ m^3 + 9*m + 18*t^3

/-- It suffices to treat the two tail cases missed by every Watson window. -/
theorem seven_classification_iff_remaining :
    (∀ n, IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions) ↔
    (∀ n, 262167127748627784 < n → SevenTailCase n → ¬ HasSevenWindow n →
      IsSumCubes 7 n) := by
  rw [seven_classification_iff_tail]
  constructor
  · exact fun all n large kind _ => all n large kind
  intro remaining n large kind
  by_cases hw : HasSevenWindow n
  · obtain ⟨m, t, hn, hm, ht, lo, hi⟩ := hw
    exact isSumCubes_seven_of_opposite_cube hn hm ht lo hi
  exact remaining n large kind hw

end ClassicalNumberTheory
