module

public import ClassicalNumberTheory.CubeAscent

/-!
# Kernel-checked tables of sums of cubes up to 40,000

A bitset verifier for small sums of cubes, evaluated by the Lean kernel with
`decide +kernel` (no `native_decide`).

Bits are stored in reversed order: bit `i` of `lev X m k` stands for the number `X - i`.
Adding a cube `c ^ 3` is then the right shift `r >>> c ^ 3`, which drops out-of-range bits by
itself, so no intermediate value is wider than `X + 1` bits and no masks are needed.

- `lev_sound`: a set bit is a genuine representation by `k` cubes.
- `lev_complete`: when `X < (m + 1) ^ 3`, every representation by `k` cubes sets its bit;
  this gives the lower bounds for `23` and `239`.
- Tables with `X = 40000`, `m = 34`: six cubes on `[8043, 40000]`, seven cubes on
  `[455, 8042]`, eight cubes on `[0, 454]` except `23` and `239`, nine cubes on `[0, 454]`.
- `not_sum_eight_cubes_23`, `not_sum_eight_cubes_239`: `23` and `239` are not sums of eight
  cubes of natural numbers.
-/

@[expose] public section

namespace ClassicalNumberTheory

namespace CubeTables

/-- Evaluates `s` before passing it on, so the kernel computes each table level once. -/
def forceN (s : ℕ) (f : ℕ → ℕ) : ℕ :=
  match s with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceN_eq (s : ℕ) (f : ℕ → ℕ) : forceN s f = f s := by
  cases s <;> rfl

/-- `orCubes r m acc = acc ||| r ||| (r >>> 1 ^ 3) ||| ... ||| (r >>> m ^ 3)`. -/
def orCubes (r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc ||| r
  | c + 1, acc => forceN (acc ||| (r >>> ((c + 1) ^ 3))) (orCubes r c)

theorem testBit_orCubes (r m acc i : ℕ) :
    (orCubes r m acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ c ≤ m, r.testBit (c ^ 3 + i) = true := by
  induction m generalizing acc with
  | zero => simp [orCubes, Nat.testBit_or]
  | succ m ih =>
    rw [orCubes, forceN_eq, ih]
    simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | ⟨c, hc, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m + 1, le_refl _, h⟩
      · exact Or.inr ⟨c, by omega, h⟩
    · rintro (h | ⟨c, hc, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_ge c (m + 1) with hlt | hge
        · exact Or.inr ⟨c, by omega, h⟩
        · obtain rfl : c = m + 1 := by omega
          exact Or.inl (Or.inr h)

/-- Level `k` of the reversed table: bit `i` set means `X - i` is a sum of `k` cubes. -/
def lev (X m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ X
  | k + 1 => forceN (lev X m k) fun r => orCubes r m 0

theorem lev_succ (X m k : ℕ) : lev X m (k + 1) = orCubes (lev X m k) m 0 := by
  rw [lev, forceN_eq]

theorem lev_sound (X m : ℕ) :
    ∀ k i, (lev X m k).testBit i = true → i ≤ X ∧ IsSumCubes k (X - i)
  | 0, i, h => by
    rw [lev, Nat.testBit_two_pow] at h
    have hXi : X = i := by simpa using h
    subst hXi
    exact ⟨le_refl _, by simp [isSumCubes_zero_iff]⟩
  | k + 1, i, h => by
    rw [lev_succ, testBit_orCubes] at h
    rcases h with h | ⟨c, _, hc⟩
    · simp at h
    · obtain ⟨hle, hs⟩ := lev_sound X m k (c ^ 3 + i) hc
      exact ⟨by omega, (isSumCubes_succ_iff k _).2 ⟨c, X - (c ^ 3 + i), by omega, hs⟩⟩

theorem lev_complete (X m : ℕ) (hm : X < (m + 1) ^ 3) :
    ∀ k n, n ≤ X → IsSumCubes k n → (lev X m k).testBit (X - n) = true
  | 0, n, _, h => by
    rw [isSumCubes_zero_iff] at h
    subst h
    rw [lev, Nat.sub_zero, Nat.testBit_two_pow_self]
  | k + 1, n, hn, h => by
    obtain ⟨a, n', rfl, h'⟩ := (isSumCubes_succ_iff k _).1 h
    rw [lev_succ, testBit_orCubes]
    have ha : a ≤ m := by
      have hlt : a ^ 3 < (m + 1) ^ 3 := by omega
      have := (Nat.pow_lt_pow_iff_left (by norm_num : (3 : ℕ) ≠ 0)).1 hlt
      omega
    refine Or.inr ⟨a, ha, ?_⟩
    have := lev_complete X m hm k n' (by omega) h'
    rwa [show a ^ 3 + (X - (a ^ 3 + n')) = X - n' by omega]

/-- `allOnes r lo len`: bits `lo, ..., lo + len - 1` of `r` are all set. -/
def allOnes (r lo len : ℕ) : Bool :=
  (r >>> lo) % 2 ^ len == 2 ^ len - 1

theorem testBit_of_allOnes {r lo len : ℕ} (h : allOnes r lo len = true) {j : ℕ} (hj : j < len) :
    r.testBit (lo + j) = true := by
  have h' : (r >>> lo) % 2 ^ len = 2 ^ len - 1 := by simpa [allOnes] using h
  have := congrArg (fun x => x.testBit j) h'
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at this
  simpa [hj] using this

theorem isSumCubes_of_allOnes {X m k lo hi : ℕ} (hhi : hi ≤ X)
    (h : allOnes (lev X m k) (X - hi) (hi + 1 - lo) = true) :
    ∀ n, lo ≤ n → n ≤ hi → IsSumCubes k n := by
  intro n hlo hn
  have hb := testBit_of_allOnes h (j := hi - n) (by omega)
  rw [show X - hi + (hi - n) = X - n by omega] at hb
  have := (lev_sound X m k (X - n) hb).2
  rwa [show X - (X - n) = n by omega] at this

theorem table_six : allOnes (lev 40000 34 6) (40000 - 40000) (40000 + 1 - 8043) = true := by
  decide +kernel

theorem table_seven : allOnes (lev 40000 34 7) (40000 - 8042) (8042 + 1 - 455) = true := by
  decide +kernel

theorem table_eight_a : allOnes (lev 40000 34 8) (40000 - 22) (22 + 1 - 0) = true := by
  decide +kernel

theorem table_eight_b : allOnes (lev 40000 34 8) (40000 - 238) (238 + 1 - 24) = true := by
  decide +kernel

theorem table_eight_c : allOnes (lev 40000 34 8) (40000 - 454) (454 + 1 - 240) = true := by
  decide +kernel

theorem table_nine : allOnes (lev 40000 34 9) (40000 - 454) (454 + 1 - 0) = true := by
  decide +kernel

theorem table_eight_23 : (lev 40000 34 8).testBit (40000 - 23) = false := by
  decide +kernel

theorem table_eight_239 : (lev 40000 34 8).testBit (40000 - 239) = false := by
  decide +kernel

end CubeTables

open CubeTables

/-- Every integer from `8043` to `40000` is a sum of six cubes. -/
theorem isSumCubes_six_8043_40000 : ∀ n, 8043 ≤ n → n ≤ 40000 → IsSumCubes 6 n :=
  isSumCubes_of_allOnes (by norm_num) table_six

/-- Every integer from `455` to `8042` is a sum of seven cubes. -/
theorem isSumCubes_seven_455_8042 : ∀ n, 455 ≤ n → n ≤ 8042 → IsSumCubes 7 n :=
  isSumCubes_of_allOnes (by norm_num) table_seven

/-- Every integer up to `454` other than `23` and `239` is a sum of eight cubes. -/
theorem isSumCubes_eight_le_454 (n : ℕ) (hn : n ≤ 454) (h23 : n ≠ 23) (h239 : n ≠ 239) :
    IsSumCubes 8 n := by
  rcases Nat.lt_or_ge n 23 with h | h
  · exact isSumCubes_of_allOnes (by norm_num) table_eight_a n (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge n 239 with h' | h'
  · exact isSumCubes_of_allOnes (by norm_num) table_eight_b n (by omega) (by omega)
  · exact isSumCubes_of_allOnes (by norm_num) table_eight_c n (by omega) hn

/-- Every integer up to `454` is a sum of nine cubes. -/
theorem isSumCubes_nine_le_454 : ∀ n, 0 ≤ n → n ≤ 454 → IsSumCubes 9 n :=
  isSumCubes_of_allOnes (by norm_num) table_nine

theorem not_isSumCubes_eight_23 : ¬ IsSumCubes 8 23 := by
  intro h
  have := lev_complete 40000 34 (by norm_num) 8 23 (by norm_num) h
  rw [table_eight_23] at this
  exact Bool.false_ne_true this

theorem not_isSumCubes_eight_239 : ¬ IsSumCubes 8 239 := by
  intro h
  have := lev_complete 40000 34 (by norm_num) 8 239 (by norm_num) h
  rw [table_eight_239] at this
  exact Bool.false_ne_true this

/-- `23` is not a sum of eight cubes of natural numbers. -/
theorem not_sum_eight_cubes_23 :
    ¬ ∃ a1 a2 a3 a4 a5 a6 a7 a8 : ℕ,
      23 = a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 + a5 ^ 3 + a6 ^ 3 + a7 ^ 3 + a8 ^ 3 :=
  fun h => not_isSumCubes_eight_23 ((isSumCubes_eight_iff 23).2 h)

/-- `239` is not a sum of eight cubes of natural numbers. -/
theorem not_sum_eight_cubes_239 :
    ¬ ∃ a1 a2 a3 a4 a5 a6 a7 a8 : ℕ,
      239 = a1 ^ 3 + a2 ^ 3 + a3 ^ 3 + a4 ^ 3 + a5 ^ 3 + a6 ^ 3 + a7 ^ 3 + a8 ^ 3 :=
  fun h => not_isSumCubes_eight_239 ((isSumCubes_eight_iff 239).2 h)

end ClassicalNumberTheory
