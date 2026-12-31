module

public import Mathlib.Tactic

/-!
# Sums of cubes and the greedy cube ascent

Elementary natural-number infrastructure for representations by sums of cubes, used for
the nine-cube theorem and intended for reuse in an eight-cube development.

- `IsSumCubes k n`: `n` is a sum of `k` cubes of natural numbers (structural recursion on `k`).
- `IsSumCubes.add`, `IsSumCubes.mono`, `isSumCubes_eight_iff`, `isSumCubes_nine_iff`.
- `IsSumCubes.ascent`: if every integer in `[lo, hi]` is a sum of `k` cubes and every gap
  `(i + 1) ^ 3 - i ^ 3` with `i < c` is at most `hi + 1 - lo`, then every integer in
  `[lo, c ^ 3 + hi]` is a sum of `k + 1` cubes (Dickson 1928, Lemma 3, in integer form).
- `exists_cube_bracket`: every `D ≥ 1` satisfies `(i + 1) ^ 3 ≤ D < (i + 2) ^ 3` for some `i`.

This module does not depend on the Dirichlet theorem on primes in arithmetic progressions.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- `IsSumCubes k n` holds when `n` is a sum of `k` cubes of natural numbers. -/
def IsSumCubes : ℕ → ℕ → Prop
  | 0, n => n = 0
  | k + 1, n => ∃ a m, n = a ^ 3 + m ∧ IsSumCubes k m

theorem isSumCubes_zero_iff (n : ℕ) : IsSumCubes 0 n ↔ n = 0 := Iff.rfl

theorem isSumCubes_succ_iff (k n : ℕ) :
    IsSumCubes (k + 1) n ↔ ∃ a m, n = a ^ 3 + m ∧ IsSumCubes k m := Iff.rfl

theorem isSumCubes_one_cube (a : ℕ) : IsSumCubes 1 (a ^ 3) :=
  (isSumCubes_succ_iff 0 _).2 ⟨a, 0, by simp, rfl⟩

theorem IsSumCubes.succ {k n : ℕ} (h : IsSumCubes k n) : IsSumCubes (k + 1) n :=
  (isSumCubes_succ_iff k n).2 ⟨0, n, by simp, h⟩

theorem IsSumCubes.mono {k l n : ℕ} (h : IsSumCubes k n) (hkl : k ≤ l) : IsSumCubes l n := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem IsSumCubes.add {k l m n : ℕ} (hm : IsSumCubes k m) (hn : IsSumCubes l n) :
    IsSumCubes (k + l) (m + n) := by
  induction k generalizing m with
  | zero =>
    rw [isSumCubes_zero_iff] at hm
    subst hm
    simpa using hn
  | succ k ih =>
    obtain ⟨a, m', rfl, hm'⟩ := (isSumCubes_succ_iff k m).1 hm
    rw [show k + 1 + l = (k + l) + 1 by omega]
    exact (isSumCubes_succ_iff _ _).2 ⟨a, m' + n, by ring, ih hm'⟩

theorem isSumCubes_eight_iff (n : ℕ) :
    IsSumCubes 8 n ↔ ∃ a1 a2 a3 a4 a5 a6 a7 a8 : ℕ,
      n = a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 + a5 ^ 3 + a6 ^ 3 + a7 ^ 3 + a8 ^ 3 := by
  constructor
  · intro h
    simp only [isSumCubes_succ_iff, isSumCubes_zero_iff] at h
    obtain ⟨a1, m1, rfl, a2, m2, rfl, a3, m3, rfl, a4, m4, rfl, a5, m5, rfl, a6, m6, rfl,
      a7, m7, rfl, a8, m8, rfl, rfl⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, by ring⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, rfl⟩
    exact (((((((isSumCubes_one_cube a1).add (isSumCubes_one_cube a2)).add
      (isSumCubes_one_cube a3)).add (isSumCubes_one_cube a4)).add (isSumCubes_one_cube a5)).add
      (isSumCubes_one_cube a6)).add (isSumCubes_one_cube a7)).add (isSumCubes_one_cube a8)

theorem isSumCubes_nine_iff (n : ℕ) :
    IsSumCubes 9 n ↔ ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ,
      n = a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 + a5 ^ 3 + a6 ^ 3 + a7 ^ 3 + a8 ^ 3 + a9 ^ 3 := by
  constructor
  · intro h
    simp only [isSumCubes_succ_iff, isSumCubes_zero_iff] at h
    obtain ⟨a1, m1, rfl, a2, m2, rfl, a3, m3, rfl, a4, m4, rfl, a5, m5, rfl, a6, m6, rfl,
      a7, m7, rfl, a8, m8, rfl, a9, m9, rfl, rfl⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, by ring⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩
    exact ((((((((isSumCubes_one_cube a1).add (isSumCubes_one_cube a2)).add
      (isSumCubes_one_cube a3)).add (isSumCubes_one_cube a4)).add (isSumCubes_one_cube a5)).add
      (isSumCubes_one_cube a6)).add (isSumCubes_one_cube a7)).add (isSumCubes_one_cube a8)).add
      (isSumCubes_one_cube a9)

/-- **Greedy cube ascent** (Dickson 1928, Lemma 3, integer form). If every integer in
`[lo, hi]` is a sum of `k` cubes and each gap `3 i ^ 2 + 3 i + 1` with `i < c` is at most
`hi + 1 - lo`, then every integer in `[lo, c ^ 3 + hi]` is a sum of `k + 1` cubes. -/
theorem IsSumCubes.ascent {k lo hi : ℕ} (h : ∀ n, lo ≤ n → n ≤ hi → IsSumCubes k n) :
    ∀ c : ℕ, (∀ i < c, 3 * i ^ 2 + 3 * i + 1 + lo ≤ hi + 1) →
      ∀ n, lo ≤ n → n ≤ c ^ 3 + hi → IsSumCubes (k + 1) n := by
  intro c
  induction c with
  | zero =>
    intro _ n hlo hhi
    exact (h n hlo (by simpa using hhi)).succ
  | succ c ih =>
    intro hc n hlo hhi
    by_cases hle : n ≤ c ^ 3 + hi
    · exact ih (fun i hi' => hc i (by omega)) n hlo hle
    · have hstep := hc c (by omega)
      have hcube : (c + 1) ^ 3 = c ^ 3 + (3 * c ^ 2 + 3 * c + 1) := by ring
      exact (isSumCubes_succ_iff k n).2
        ⟨c + 1, n - (c + 1) ^ 3, by omega, h _ (by omega) (by omega)⟩

/-- The greedy ascent with the gap condition checked only at the top step `c - 1`. -/
theorem IsSumCubes.ascent_of_le {k lo hi c : ℕ} (h : ∀ n, lo ≤ n → n ≤ hi → IsSumCubes k n)
    (hc : 3 * c ^ 2 + lo + 1 ≤ hi + 1 + 3 * c) :
    ∀ n, lo ≤ n → n ≤ c ^ 3 + hi → IsSumCubes (k + 1) n :=
  IsSumCubes.ascent h c fun i hi' => by
    have h1 : i + 1 ≤ c := hi'
    nlinarith [Nat.mul_le_mul_right (c + i) h1]

/-- Every `D ≥ 1` lies between two consecutive positive cubes: `(i + 1) ^ 3 ≤ D < (i + 2) ^ 3`. -/
theorem exists_cube_bracket {D : ℕ} (hD : 1 ≤ D) : ∃ i, (i + 1) ^ 3 ≤ D ∧ D < (i + 2) ^ 3 := by
  classical
  have hex : ∃ j, D < (j + 1) ^ 3 :=
    ⟨D, Nat.lt_of_lt_of_le (Nat.lt_succ_self D) (Nat.le_self_pow (by norm_num) _)⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, D < (j + 1) ^ 3 ∧ ∀ m < j, ¬ D < (m + 1) ^ 3 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  rcases j with _ | i
  · simp at hj
    omega
  · exact ⟨i, by simpa using hmin i (by omega), by simpa [add_assoc] using hj⟩

end ClassicalNumberTheory
