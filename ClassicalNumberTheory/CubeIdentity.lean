module

public import ClassicalNumberTheory.CubeAscent
public import ClassicalNumberTheory.SumThreeSquares

/-!
# The six-cube identity and Dickson's residue lemma

- `cube_add_cube_sub`: `(A + x) ^ 3 + (A - x) ^ 3 = 2 A ^ 3 + 6 A x ^ 2` for `x ≤ A`.
- `six_mul_cube_identity`: `6 m (m ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)` is the sum of the six cubes
  `(m ± x) ^ 3, (m ± y) ^ 3, (m ± z) ^ 3` when `x, y, z ≤ m`.
- `isSumCubes_six_of_sum_sq`, `exists_six_cubes_of_six_mul`: `6 A (A ^ 2 + k)` is a sum of six
  cubes when `k ≤ A ^ 2` is a sum of three squares, using Legendre's theorem
  `legendre_sum_three_squares_iff` from `ClassicalNumberTheory.SumThreeSquares`.
- `exists_cube_add_six_mul_sum_three_sq` (Dickson 1928, Lemma 2 and Theorem III, with
  `0 ≤ γ ≤ 22`): for `E` coprime to `6`, every `N ≥ 22 ^ 3 E` is
  `E γ ^ 3 + 6 (x ^ 2 + y ^ 2 + z ^ 2)`. The residue step modulo `96` is a finite check
  evaluated by the kernel (`decide +kernel`).

Through `SumThreeSquares`, this module depends on Mathlib's Dirichlet theorem on primes in
arithmetic progressions.
-/

@[expose] public section

namespace ClassicalNumberTheory

theorem cube_add_cube_sub (A x : ℕ) (hx : x ≤ A) :
    (A + x) ^ 3 + (A - x) ^ 3 = 2 * A ^ 3 + 6 * A * x ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [Nat.add_sub_cancel_left]
  ring

/-- **Six-cube identity.** -/
theorem six_mul_cube_identity (m x y z : ℕ) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) :
    6 * m * (m ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) =
      (m + x) ^ 3 + (m - x) ^ 3 + (m + y) ^ 3 + (m - y) ^ 3 + (m + z) ^ 3 + (m - z) ^ 3 := by
  rw [show (m + x) ^ 3 + (m - x) ^ 3 + (m + y) ^ 3 + (m - y) ^ 3 + (m + z) ^ 3 + (m - z) ^ 3 =
      ((m + x) ^ 3 + (m - x) ^ 3) + ((m + y) ^ 3 + (m - y) ^ 3) + ((m + z) ^ 3 + (m - z) ^ 3) by
    ring, cube_add_cube_sub m x hx, cube_add_cube_sub m y hy, cube_add_cube_sub m z hz]
  ring

theorem isSumCubes_six_of_sum_sq (A x y z : ℕ) (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ A ^ 2) :
    IsSumCubes 6 (6 * A * (A ^ 2 + (x ^ 2 + y ^ 2 + z ^ 2))) := by
  have two : (2 : ℕ) ≠ 0 := by norm_num
  have hx : x ≤ A := (Nat.pow_le_pow_iff_left two).1 (by
    have := Nat.zero_le (y ^ 2 + z ^ 2); omega)
  have hy : y ≤ A := (Nat.pow_le_pow_iff_left two).1 (by
    have := Nat.zero_le (x ^ 2 + z ^ 2); omega)
  have hz : z ≤ A := (Nat.pow_le_pow_iff_left two).1 (by
    have := Nat.zero_le (x ^ 2 + y ^ 2); omega)
  rw [show A ^ 2 + (x ^ 2 + y ^ 2 + z ^ 2) = A ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 by ring,
    six_mul_cube_identity A x y z hx hy hz]
  exact (((((isSumCubes_one_cube _).add (isSumCubes_one_cube _)).add (isSumCubes_one_cube _)).add
    (isSumCubes_one_cube _)).add (isSumCubes_one_cube _)).add (isSumCubes_one_cube _)

/-- If `k ≤ A ^ 2` is not of the form `4 ^ a (8 b + 7)`, then `6 A (A ^ 2 + k)` is a sum of six
cubes of natural numbers. -/
theorem exists_six_cubes_of_six_mul (A k : ℕ) (hk : k ≤ A ^ 2)
    (h : ¬ ∃ a b : ℕ, k = 4 ^ a * (8 * b + 7)) :
    ∃ a1 a2 a3 a4 a5 a6 : ℕ,
      6 * A * (A ^ 2 + k) = a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 + a5 ^ 3 + a6 ^ 3 := by
  obtain ⟨x, y, z, rfl⟩ := (legendre_sum_three_squares_iff k).2 h
  have hx : x ≤ A := (Nat.pow_le_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 (by
    have := Nat.zero_le (y ^ 2 + z ^ 2); omega)
  have hy : y ≤ A := (Nat.pow_le_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 (by
    have := Nat.zero_le (x ^ 2 + z ^ 2); omega)
  have hz : z ≤ A := (Nat.pow_le_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 (by
    have := Nat.zero_le (x ^ 2 + y ^ 2); omega)
  refine ⟨A + x, A - x, A + y, A - y, A + z, A - z, ?_⟩
  rw [← six_mul_cube_identity A x y z hx hy hz]
  ring

/-- Residues modulo `16` of numbers that are never of the form `4 ^ a (8 b + 7)`
(Dickson 1928, list (1)). -/
def goodRes16 (s : ℕ) : Bool :=
  s == 1 || s == 2 || s == 3 || s == 4 || s == 5 || s == 6 || s == 8 || s == 9 || s == 10 ||
    s == 11 || s == 13 || s == 14

theorem not_four_pow_mul_of_goodRes16 {m : ℕ} (h : goodRes16 (m % 16) = true) :
    ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
  rintro ⟨a, b, rfl⟩
  simp only [goodRes16, Bool.or_eq_true, beq_iff_eq] at h
  rcases a with _ | _ | a
  · simp at h
    omega
  · simp at h
    omega
  · have h16 : 4 ^ (a + 1 + 1) * (8 * b + 7) = 16 * (4 ^ a * (8 * b + 7)) := by ring
    rw [h16] at h
    generalize 4 ^ a * (8 * b + 7) = X at h
    omega

/-- One residue class modulo `96`: some `γ ≤ 22` makes `r - e γ ^ 3` six times a good
residue modulo `16`. -/
def resOK (e r : ℕ) : Bool :=
  (List.range 23).any fun g =>
    (r + 96 - e * g ^ 3 % 96) % 96 % 6 == 0 && goodRes16 ((r + 96 - e * g ^ 3 % 96) % 96 / 6)

/-- All residue pairs `(e, r)` modulo `96` with `e` coprime to `6`. -/
def resTable : Bool :=
  (List.range 96).all fun e => (e % 2 == 0 || e % 3 == 0) || (List.range 96).all fun r => resOK e r

theorem resTable_eq_true : resTable = true := by
  decide +kernel

theorem exists_res {e r : ℕ} (he : e < 96) (h2 : e % 2 = 1) (h3 : e % 3 ≠ 0) (hr : r < 96) :
    ∃ g, g ≤ 22 ∧ ∃ t, t < 96 ∧ t % 6 = 0 ∧ goodRes16 (t / 6) = true ∧
      (e * g ^ 3 % 96 + t) % 96 = r := by
  have h := resTable_eq_true
  simp only [resTable, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  rcases h e he with (h0 | h0) | h0
  · omega
  · omega
  have h1 := h0 r hr
  simp only [resOK, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨g, hg, ht6, htg⟩ := h1
  refine ⟨g, by omega, (r + 96 - e * g ^ 3 % 96) % 96, Nat.mod_lt _ (by norm_num), ht6, htg, ?_⟩
  have hY : e * g ^ 3 % 96 < 96 := Nat.mod_lt _ (by norm_num)
  generalize e * g ^ 3 % 96 = Y at hY ⊢
  omega

/-- **Dickson's residue lemma** (1928, Lemma 2 and Theorem III, with `0 ≤ γ ≤ 22`): for `E`
coprime to `6`, every `N ≥ 22 ^ 3 E` is `E γ ^ 3 + 6 (x ^ 2 + y ^ 2 + z ^ 2)`. -/
theorem exists_cube_add_six_mul_sum_three_sq (E N : ℕ) (hE2 : E % 2 = 1) (hE3 : E % 3 ≠ 0)
    (hN : 22 ^ 3 * E ≤ N) :
    ∃ γ, γ ≤ 22 ∧ ∃ x y z : ℕ, N = E * γ ^ 3 + 6 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  obtain ⟨g, hg, t, ht, ht6, htg, hmod⟩ :=
    exists_res (Nat.mod_lt E (by norm_num : 0 < 96)) (by omega) (by omega)
      (Nat.mod_lt N (by norm_num : 0 < 96))
  have hcube : E * g ^ 3 ≤ N := by
    have : g ^ 3 ≤ 22 ^ 3 := Nat.pow_le_pow_left hg 3
    calc E * g ^ 3 ≤ E * 22 ^ 3 := Nat.mul_le_mul_left _ this
      _ = 22 ^ 3 * E := by ring
      _ ≤ N := hN
  have hcong : E % 96 * g ^ 3 % 96 = E * g ^ 3 % 96 := (Nat.mod_modEq E 96).mul_right (g ^ 3)
  rw [hcong] at hmod
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hcube
  have hu : u % 96 = t := by
    generalize E * g ^ 3 = X at hmod
    omega
  have hm : goodRes16 (u / 6 % 16) = true := by
    rwa [show u / 6 % 16 = t / 6 by omega]
  obtain ⟨x, y, z, hxyz⟩ :=
    (legendre_sum_three_squares_iff (u / 6)).2 (not_four_pow_mul_of_goodRes16 hm)
  exact ⟨g, hg, x, y, z, by rw [← hxyz]; omega⟩

end ClassicalNumberTheory
