module

public import ClassicalNumberTheory.CubeIdentity
public import ClassicalNumberTheory.CubeRootMod
public import ClassicalNumberTheory.CubeTables

/-!
# The Wieferich–Kempner theorem: every natural number is a sum of nine cubes

Follows L. E. Dickson, *Simpler proofs of Waring's theorem on cubes, with various
generalizations*, Trans. Amer. Math. Soc. 30 (1928), 1–18, §3, with the fixed prime `5`.
No result on primes in short intervals is used.

- `isSumCubes_nine_of_large` (Dickson §3): every `s > 9 · 5 ^ 12` is a sum of nine cubes.
  With `A = 5 ^ n` and `9 A ^ 3 < s ≤ 9 · 125 A ^ 3`, one of two consecutive cubes `a ^ 3`
  leaves `x = s - a ^ 3` in `[9 A ^ 3, 12 A ^ 3)` with `5 ∤ x`; a cube root modulo `A` gives
  `x = b ^ 3 + A M`; Dickson's residue lemma writes `M - 6 A ^ 2 = 5 ^ e γ ^ 3 + 6 k` with
  `n + e ≡ 0 (mod 3)`; and the six-cube identity finishes. Dickson's real-valued Lemma 3 is
  replaced by an integer cube bracket.
- `isSumCubes_nine_of_le`: every `n ≤ 9 · 5 ^ 12` is a sum of nine cubes, from the kernel
  tables up to `40000` and three greedy ascent steps.
- `wieferich_kempner_nine_cubes`: every natural number is a sum of nine cubes.
- `waring_g_three`: `9` is the least `k` such that every natural number is a sum of `k`
  cubes (`g(3) = 9`), using `not_sum_eight_cubes_23`.
-/

@[expose] public section

namespace ClassicalNumberTheory

theorem not_five_dvd_three_sq_add_three_add_one (i : ℕ) : ¬ 5 ∣ 3 * i ^ 2 + 3 * i + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (3 * i ^ 2 + 3 * i + 1) 5).2 h
  push_cast at h'
  generalize (i : ZMod 5) = x at h'
  revert x
  decide

/-- **Dickson 1928, §3**: every `s > 9 · 5 ^ 12` is a sum of nine cubes. -/
theorem isSumCubes_nine_of_large (s : ℕ) (hs : 9 * 5 ^ 12 < s) : IsSumCubes 9 s := by
  classical
  -- Scale: `9 · 125 ^ n < s ≤ 9 · 125 ^ (n + 1)` with `n ≥ 4`.
  have hex : ∃ n, s ≤ 9 * 125 ^ (n + 1) := ⟨s, by
    have h1 : s < 125 ^ s := Nat.lt_pow_self (by norm_num)
    have h2 : 125 ^ s ≤ 125 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩
  obtain ⟨n, hn1, hmin⟩ : ∃ n, s ≤ 9 * 125 ^ (n + 1) ∧ ∀ m < n, ¬ s ≤ 9 * 125 ^ (m + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hn4 : 4 ≤ n := by
    by_contra h
    have h1 : 125 ^ (n + 1) ≤ 125 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (9 : ℕ) * 5 ^ 12 = 9 * 125 ^ 4 := by norm_num
    omega
  have hn0 : 9 * 125 ^ n < s := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have := hmin n' (by omega)
    omega
  set A := 5 ^ n with hA
  have h125 : 125 ^ n = A ^ 3 := by
    rw [hA, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h125] at hn0
  rw [pow_succ, h125] at hn1
  have hA625 : 625 ≤ A := by
    have : 5 ^ 4 ≤ 5 ^ n := Nat.pow_le_pow_right (by norm_num) hn4
    simpa [hA] using this
  have hAsq : 390625 ≤ A ^ 2 := by
    have := Nat.pow_le_pow_left hA625 2
    simpa using this
  have hA3 : 625 * A ^ 2 ≤ A ^ 3 := by
    have := Nat.mul_le_mul_right (A ^ 2) hA625
    calc 625 * A ^ 2 ≤ A * A ^ 2 := this
      _ = A ^ 3 := by ring
  -- Integer cube bracket for `s - 9 A ^ 3`.
  obtain ⟨i, hi1, hi2⟩ := exists_cube_bracket (D := s - 9 * A ^ 3) (by omega)
  have hi11 : i + 1 < 11 * A := by
    by_contra h
    have h1 : (11 * A) ^ 3 ≤ (i + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (11 * A) ^ 3 = 1331 * A ^ 3 := by ring
    omega
  have hsq : (i + 1) ^ 2 ≤ 121 * A ^ 2 := by
    have h1 : (i + 1) ^ 2 ≤ (11 * A) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (11 * A) ^ 2 = 121 * A ^ 2 := by ring
    omega
  have e1 : (i + 1) ^ 3 = i ^ 3 + (3 * i ^ 2 + 3 * i + 1) := by ring
  have e2 : (i + 2) ^ 3 = (i + 1) ^ 3 + 3 * (i + 1) ^ 2 + 3 * (i + 1) + 1 := by ring
  have e3 : (i + 1) ^ 2 = i ^ 2 + 2 * i + 1 := by ring
  -- Choose `a ∈ {i, i + 1}` with `5 ∤ s - a ^ 3`.
  obtain ⟨a, ha3, hx9, hx12, hx5⟩ : ∃ a, a ^ 3 ≤ s ∧ 9 * A ^ 3 ≤ s - a ^ 3 ∧
      s - a ^ 3 < 12 * A ^ 3 ∧ ¬ 5 ∣ s - a ^ 3 := by
    by_cases h5 : 5 ∣ s - (i + 1) ^ 3
    · refine ⟨i, by omega, by omega, by omega, fun h => ?_⟩
      have hd : s - i ^ 3 - (s - (i + 1) ^ 3) = 3 * i ^ 2 + 3 * i + 1 := by omega
      exact not_five_dvd_three_sq_add_three_add_one i (hd ▸ Nat.dvd_sub h h5)
    · exact ⟨i + 1, by omega, by omega, by omega, h5⟩
  -- Cube root modulo `A = 5 ^ n`.
  obtain ⟨b, hbA, hb⟩ :=
    exists_cube_root_mod_prime_pow Nat.prime_five (by norm_num) n hx5
  rw [← hA] at hbA hb
  have hb3 : b ^ 3 < A ^ 3 := Nat.pow_lt_pow_left hbA (by norm_num)
  obtain ⟨M, hM⟩ := (Nat.modEq_iff_dvd' (by omega)).1 hb
  have hM8 : 8 * A ^ 2 < M := by
    have h1 : A * (8 * A ^ 2) < A * M := by
      have : A * (8 * A ^ 2) = 8 * A ^ 3 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hM12 : M < 12 * A ^ 2 := by
    have h1 : A * M < A * (12 * A ^ 2) := by
      have : A * (12 * A ^ 2) = 12 * A ^ 3 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  -- Dickson's residue lemma for `N = M - 6 A ^ 2` with `E = 5 ^ e`, `n + e ≡ 0 (mod 3)`.
  set e := (3 - n % 3) % 3 with he
  have he2 : e ≤ 2 := by omega
  have hne : 3 ∣ n + e := by omega
  have hE2 : 5 ^ e % 2 = 1 := Nat.odd_iff.1 (Odd.pow (by decide))
  have hE3 : 5 ^ e % 3 ≠ 0 := by
    intro h
    have := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    omega
  have hE25 : 5 ^ e ≤ 25 := by
    have : 5 ^ e ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) he2
    simpa using this
  obtain ⟨γ, -, x, y, z, hN⟩ :=
    exists_cube_add_six_mul_sum_three_sq (5 ^ e) (M - 6 * A ^ 2) hE2 hE3 (by omega)
  have hk : x ^ 2 + y ^ 2 + z ^ 2 ≤ A ^ 2 := by
    have h1 : 5 ^ e * γ ^ 3 + 6 * (x ^ 2 + y ^ 2 + z ^ 2) < 6 * A ^ 2 := by omega
    omega
  -- `A · 5 ^ e = c0 ^ 3`.
  obtain ⟨q, hq⟩ := hne
  have hc0 : A * 5 ^ e = (5 ^ q) ^ 3 := by
    rw [hA, ← pow_add, hq, ← pow_mul, mul_comm]
  have key : s = a ^ 3 + b ^ 3 + (5 ^ q * γ) ^ 3 + 6 * A * (A ^ 2 + (x ^ 2 + y ^ 2 + z ^ 2)) := by
    have hs1 : s = a ^ 3 + (s - a ^ 3) := by omega
    have hs2 : s - a ^ 3 = b ^ 3 + A * M := by omega
    have hs3 : M = (M - 6 * A ^ 2) + 6 * A ^ 2 := by omega
    rw [hs1, hs2, hs3, hN]
    calc a ^ 3 + (b ^ 3 + A * (5 ^ e * γ ^ 3 + 6 * (x ^ 2 + y ^ 2 + z ^ 2) + 6 * A ^ 2))
        = a ^ 3 + b ^ 3 + (A * 5 ^ e) * γ ^ 3 +
            6 * A * (A ^ 2 + (x ^ 2 + y ^ 2 + z ^ 2)) := by ring
      _ = _ := by rw [hc0]; ring
  rw [key]
  exact (((isSumCubes_one_cube a).add (isSumCubes_one_cube b)).add
    (isSumCubes_one_cube _)).add (isSumCubes_six_of_sum_sq A x y z hk)

/-- Every `n ≤ 9 · 5 ^ 12` is a sum of nine cubes. -/
theorem isSumCubes_nine_of_le (n : ℕ) (hn : n ≤ 9 * 5 ^ 12) : IsSumCubes 9 n := by
  rcases Nat.lt_or_ge n 455 with h | h
  · exact isSumCubes_nine_le_454 n (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge n 8043 with h' | h'
  · exact (isSumCubes_seven_455_8042 n h (by omega)).mono (by norm_num)
  have h7 := IsSumCubes.ascent_of_le (c := 103) isSumCubes_six_8043_40000 (by norm_num)
  have h8 := IsSumCubes.ascent_of_le (c := 612) h7 (by norm_num)
  have h9 := IsSumCubes.ascent_of_le (c := 1300) h8 (by norm_num)
  exact h9 n h' (by norm_num at hn ⊢; omega)

/-- Every natural number is a sum of nine cubes of natural numbers. -/
theorem isSumCubes_nine (n : ℕ) : IsSumCubes 9 n := by
  rcases Nat.lt_or_ge (9 * 5 ^ 12) n with h | h
  · exact isSumCubes_nine_of_large n h
  · exact isSumCubes_nine_of_le n h

/-- **Wieferich–Kempner theorem**: every natural number is a sum of nine cubes of natural
numbers. -/
theorem wieferich_kempner_nine_cubes (n : ℕ) :
    ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ,
      n = a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 + a5 ^ 3 + a6 ^ 3 + a7 ^ 3 + a8 ^ 3 + a9 ^ 3 :=
  (isSumCubes_nine_iff n).1 (isSumCubes_nine n)

/-- **`g(3) = 9`**: nine is the least number of cubes that represents every natural number. -/
theorem waring_g_three : sInf {k : ℕ | ∀ n, IsSumCubes k n} = 9 := by
  apply le_antisymm
  · exact Nat.sInf_le isSumCubes_nine
  · refine le_csInf ⟨9, isSumCubes_nine⟩ fun k hk => ?_
    by_contra h
    exact not_isSumCubes_eight_23 ((hk 23).mono (by omega))

end ClassicalNumberTheory
