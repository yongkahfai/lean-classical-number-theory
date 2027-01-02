module

public import ClassicalNumberTheory.SevenCubesShiftTable
public import ClassicalNumberTheory.SevenCubesScaledTable

/-! Reduction to cube-free targets and large prime multiples of exceptions. -/

@[expose] public section

namespace ClassicalNumberTheory

/-- Join the 59 and 71 tests through the checked multiplier ranges. -/
theorem isSumCubes_seven_scaled {e a : ℕ} (he : e ∈ sevenCubeExceptions)
    (ha : 2 ≤ a) (hi : a^3*e ≤ 1319475050511000000) : IsSumCubes 7 (a^3*e) := by
  by_cases low : a^3*e ≤ 757150426779000000
  · exact isSumCubes_seven_exception_lift he ha low
  by_cases mid : a^3*e < 1016900674689518834
  · exact SevenScaled.gap he (by omega) mid
  by_contra bad
  have nd : ∀ x ∈ sevenCubeExceptions, ¬ 71 ∣ x := by decide +kernel
  obtain ⟨_,_,_,_,_,_,last⟩ := seven_lift_obstructions (by omega : 455 ≤ a^3*e) bad
  have prime : Nat.Prime 71 := by decide
  have dv := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp (last (by omega) hi)).resolve_right (nd e he))
  exact bad (isSumCubes_seven_exception_divisor he dv (by decide) (by decide))

private theorem small_exception {e : ℕ} (he : e ∈ sevenCubeExceptions) : e ≤ 454 := by
  simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton] at he
  omega

/-- There is no upper bound on a itself. -/
theorem isSumCubes_seven_scaled_divisor {e a d : ℕ} (he : e ∈ sevenCubeExceptions)
    (hd : d ∣ a) (lo : 2 ≤ d) (hi : d ≤ 142708) : IsSumCubes 7 (a^3*e) := by
  have bound := Nat.mul_le_mul (Nat.pow_le_pow_left hi 3) (small_exception he)
  have h := isSumCubes_seven_scaled he lo (by omega)
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm d c, mul_pow, mul_assoc]
  exact h.scale c

def SevenRemaining (n : ℕ) : Prop :=
  575930368001290740 < n ∧ SevenLiftObstructions n ∧ ¬ HasSevenWindow n ∧
    (SevenCubeFree n ∨ (1319475050511000000 < n ∧
      ∃ p e : ℕ, p.Prime ∧ 142709 ≤ p ∧ e ∈ sevenCubeExceptions ∧ n = p^3*e))

theorem seven_least_failure_scaled {n : ℕ} (hn : 455 ≤ n) (bad : ¬ IsSumCubes 7 n)
    (before : ∀ m < n, 455 ≤ m → IsSumCubes 7 m) : SevenRemaining n := by
  obtain ⟨_,obs,miss,kind⟩ := seven_least_failure_lift hn bad before
  refine ⟨?_,obs,miss,?_⟩
  · by_contra! small
    exact bad (isSumCubes_seven_shift_table n hn small)
  rcases kind with free | ⟨_,p,e,prime,lo,he,rfl⟩
  · exact .inl free
  refine .inr ⟨?_,p,e,prime,?_,he,rfl⟩
  · by_contra! hi
    exact bad (isSumCubes_seven_scaled he prime.two_le hi)
  · by_contra! hi
    exact bad (isSumCubes_seven_scaled_divisor he (dvd_refl p) prime.two_le (by omega))

/-- A proof on just the surviving targets suffices for the full classification. -/
theorem seven_classification_iff_scaled :
    (∀ n, IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions) ↔
    (∀ n, SevenRemaining n → IsSumCubes 7 n) := by
  constructor
  · intro all n h
    exact (all n).mpr fun he => h.1.not_ge ((small_exception he).trans (by decide))
  rw [seven_classification_iff_tail]
  intro tail n large _
  suffices ∀ a, 455 ≤ a → IsSumCubes 7 a from this n (by omega)
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha
    by_contra bad
    exact bad (tail a (seven_least_failure_scaled ha bad ih))

end ClassicalNumberTheory
