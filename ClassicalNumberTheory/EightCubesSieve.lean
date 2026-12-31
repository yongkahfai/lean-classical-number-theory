module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Associated

/-!
# A sieve bound for the least class prime that does not divide `n`

A *class prime* is a prime `p ≡ 5 (mod 6)`, that is, an odd prime `≡ 2 (mod 3)`.

- `classB`, `classB_iff`: a trial-division test for class primes that the kernel can evaluate.
- `exists_classPrime_dvd`: every `m ≡ 5 (mod 6)` has a class prime factor.
- `sieveCount_insert`, `sieveCount_bounds`: Legendre's sieve (inclusion–exclusion in recursive
  form) for the numbers `m ≤ Y`, `m ≡ r (mod 6)`, with no prime factor in a set `F` of class
  primes, with error at most `2 ^ |F|`.
- `four_mul_prod_le`: since the `i`-th smallest class prime is at least `3 i + 2`,
  `∏ (1 - 1 / p) ≥ 4 / (3 |F| + 4)`.
- `exists_classPrime_le_Yk`: outside any set of `k ≥ 1` class primes there is a class prime at
  most `Yk k = 3 (3 k + 4) 2 ^ (k - 1) + 1`.
- `sieve_bound`: if `n ≥ 7283561068220327844 = 12 · 83 ^ 3 · 101 ^ 6` and `g` is the least class
  prime not dividing `n`, then `12 · 83 ^ 3 · g ^ 9 ≤ n` when `g < 23` and
  `12 · 83 ^ 3 · g ^ 6 ≤ n` when `g ≥ 23`. For `g` between `101` and `521` this is a direct
  kernel check over the class primes below `522`; beyond that it follows from the sieve and the
  induction step `(3 k + 5) (3 k + 4) ^ 6 ≥ 64 (3 k + 7) ^ 6` from `k = 51` onward.

No result on primes in arithmetic progressions is used.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- A class prime: a prime `p ≡ 5 (mod 6)`, that is, an odd prime `≡ 2 (mod 3)`. -/
def ClassPrime (p : ℕ) : Prop := p.Prime ∧ p % 6 = 5

/-! ### Trial division -/

/-- Trial division of `p` by `d, d + 1, …` while `d * d ≤ p`, for at most `fuel` steps. -/
def trialDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if p < d * d then true else (p % d != 0) && trialDiv p fuel (d + 1)

/-- Primality by trial division. -/
def primeB (p : ℕ) : Bool := decide (2 ≤ p) && trialDiv p p 2

/-- Class primes by trial division. -/
def classB (p : ℕ) : Bool := primeB p && p % 6 == 5

theorem trialDiv_spec (p : ℕ) : ∀ fuel d, trialDiv p fuel d = true →
    p < (d + fuel) * (d + fuel) → ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hlt e hde hee _
    simp only [Nat.add_zero] at hlt
    have := Nat.mul_le_mul hde hde
    omega
  | succ fuel ih =>
    intro d h hlt e hde hee hdvd
    unfold trialDiv at h
    by_cases hpd : p < d * d
    · have := Nat.mul_le_mul hde hde
      omega
    · simp only [hpd, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hlt)
          e hlt' hee hdvd

theorem trialDiv_of_prime {p : ℕ} (hp : p.Prime) : ∀ fuel d, 2 ≤ d → trialDiv p fuel d = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    unfold trialDiv
    by_cases hpd : p < d * d
    · simp only [hpd, ↓reduceIte]
    · simp only [hpd, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun h0 => ?_, trialDiv_of_prime hp fuel (d + 1) (by omega)⟩
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1
        have := hp.two_le
        nlinarith

theorem primeB_iff (p : ℕ) : primeB p = true ↔ p.Prime := by
  unfold primeB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega) hnp
    have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
    exact trialDiv_spec p p 2 ht (by nlinarith) p.minFac hmp.two_le (by simpa [pow_two] using hm)
      (Nat.minFac_dvd p)
  · intro hp
    exact ⟨hp.two_le, trialDiv_of_prime hp p 2 le_rfl⟩

theorem classB_iff (p : ℕ) : classB p = true ↔ ClassPrime p := by
  simp [classB, ClassPrime, primeB_iff]

/-! ### Class prime factors -/

/-- Every `m ≡ 5 (mod 6)` has a class prime factor. -/
theorem exists_classPrime_dvd (m : ℕ) (hm : m % 6 = 5) : ∃ q, ClassPrime q ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hdvd := Nat.minFac_dvd m
    have h2 : ¬ 2 ∣ m.minFac := fun h => by
      have := Nat.dvd_trans h hdvd
      omega
    have h3 : ¬ 3 ∣ m.minFac := fun h => by
      have := Nat.dvd_trans h hdvd
      omega
    rcases (by omega : m.minFac % 6 = 1 ∨ m.minFac % 6 = 5) with h1 | h5
    · obtain ⟨m', hm'⟩ := hdvd
      have key : (m.minFac * m') % 6 = (m.minFac % 6) * (m' % 6) % 6 := Nat.mul_mod _ _ _
      rw [← hm', hm, h1] at key
      have hm'6 : m' % 6 = 5 := by omega
      have hlt : m' < m := by
        have := hp.two_le
        have : 0 < m' := by omega
        nlinarith
      obtain ⟨q, hq, hqd⟩ := ih m' hlt hm'6
      exact ⟨q, hq, hm' ▸ Dvd.dvd.mul_left hqd _⟩
    · exact ⟨m.minFac, ⟨hp, h5⟩, hdvd⟩

/-- Every positive `n` has a class prime that does not divide it. -/
theorem exists_classPrime_not_dvd (n : ℕ) (hn : 0 < n) : ∃ q, ClassPrime q ∧ ¬ q ∣ n := by
  obtain ⟨q, hq, hqd⟩ := exists_classPrime_dvd (6 * n - 1) (by omega)
  refine ⟨q, hq, fun h => ?_⟩
  have h6 : q ∣ 6 * n := Dvd.dvd.mul_left h 6
  have h1 : q ∣ 6 * n - (6 * n - 1) := Nat.dvd_sub h6 hqd
  rw [show 6 * n - (6 * n - 1) = 1 by omega] at h1
  exact hq.1.one_lt.ne' (Nat.dvd_one.1 h1)

/-! ### Legendre's sieve -/

/-- The number of `m ≤ Y` with `m ≡ r (mod 6)` and no prime factor in `F`. -/
def sieveCount (F : Finset ℕ) (r Y : ℕ) : ℕ :=
  ((Finset.range (Y + 1)).filter (fun m => m % 6 = r ∧ ∀ q ∈ F, ¬ q ∣ m)).card

theorem card_filter_mod_six (r Y : ℕ) (hr1 : 1 ≤ r) (hr6 : r < 6) :
    ((Finset.range (Y + 1)).filter (fun m => m % 6 = r)).card = (Y + 6 - r) / 6 := by
  induction Y with
  | zero =>
    rw [show (0 + 6 - r) / 6 = 0 by omega, Finset.card_eq_zero]
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    omega
  | succ Y ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : (Y + 1) % 6 = r
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · simp only [h, ↓reduceIte]
      rw [ih]
      omega

theorem sieveCount_empty (r Y : ℕ) (hr1 : 1 ≤ r) (hr6 : r < 6) :
    sieveCount ∅ r Y = (Y + 6 - r) / 6 := by
  rw [← card_filter_mod_six r Y hr1 hr6]
  unfold sieveCount
  congr 1
  ext m
  simp

/-- Legendre's identity: removing the multiples of one more class prime `p`. -/
theorem sieveCount_insert {F : Finset ℕ} {p : ℕ} (hp : ClassPrime p) (hF : ∀ q ∈ F, q.Prime)
    (hpF : p ∉ F) (r Y : ℕ) (hr : r < 6) :
    sieveCount F r Y = sieveCount (insert p F) r Y + sieveCount F (5 * r % 6) (Y / p) := by
  have hp0 : 0 < p := hp.1.pos
  unfold sieveCount
  rw [← Finset.card_filter_add_card_filter_not (fun m => ¬ p ∣ m)]
  congr 1
  · congr 1
    ext m
    simp only [Finset.mem_filter, Finset.forall_mem_insert]
    tauto
  · have hinj : Function.Injective (fun a => p * a) := fun a b h => Nat.eq_of_mul_eq_mul_left hp0 h
    symm
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, not_not]
    constructor
    swap
    · rintro ⟨⟨hmY, hmr, hmF⟩, hpm⟩
      obtain ⟨a, rfl⟩ := hpm
      refine ⟨a, ⟨?_, ?_, ?_⟩, rfl⟩
      · have : a ≤ Y / p := (Nat.le_div_iff_mul_le hp0).2 (by nlinarith)
        omega
      · have key := Nat.mul_mod p a 6
        rw [hmr, hp.2] at key
        omega
      · intro q hq hqa
        exact hmF q hq (Dvd.dvd.mul_left hqa p)
    · rintro ⟨a, ⟨haY, har, haF⟩, rfl⟩
      refine ⟨⟨?_, ?_, ?_⟩, dvd_mul_right p a⟩
      · have h1 : a ≤ Y / p := by omega
        have h2 := (Nat.le_div_iff_mul_le hp0).1 h1
        nlinarith
      · have key := Nat.mul_mod p a 6
        rw [hp.2, har] at key
        omega
      · intro q hq hqpa
        rcases (Nat.Prime.dvd_mul (hF q hq)).1 hqpa with h | h
        · exact hpF ((Nat.prime_dvd_prime_iff_eq (hF q hq) hp.1).1 h ▸ hq)
        · exact haF q hq h

/-- Legendre's sieve with error `2 ^ |F|`, in cross-multiplied integer form. -/
theorem sieveCount_bounds (F : Finset ℕ) (hF : ∀ p ∈ F, ClassPrime p) :
    ∀ r, (r = 1 ∨ r = 5) → ∀ Y : ℕ,
      ((Y : ℤ) + 1) * (∏ p ∈ F, ((p : ℤ) - 1)) ≤
          6 * (∏ p ∈ F, (p : ℤ)) * ((sieveCount F r Y : ℤ) + 2 ^ F.card) ∧
        6 * (∏ p ∈ F, (p : ℤ)) * (sieveCount F r Y : ℤ) ≤
          (Y : ℤ) * (∏ p ∈ F, ((p : ℤ) - 1)) + 6 * (∏ p ∈ F, (p : ℤ)) * 2 ^ F.card := by
  induction F using Finset.induction_on with
  | empty =>
    intro r hr Y
    rw [sieveCount_empty r Y (by omega) (by omega)]
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one]
    have h1 : Y + 1 ≤ 6 * ((Y + 6 - r) / 6 + 1) := by omega
    have h2 : 6 * ((Y + 6 - r) / 6) ≤ Y + 6 := by omega
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2
  | @insert p F hpF ih =>
    intro r hr Y
    have hpc := hF p (Finset.mem_insert_self p F)
    have hF' : ∀ q ∈ F, ClassPrime q := fun q hq => hF q (Finset.mem_insert_of_mem hq)
    have hr' : 5 * r % 6 = 1 ∨ 5 * r % 6 = 5 := by omega
    have hrec := sieveCount_insert hpc (fun q hq => (hF' q hq).1) hpF r Y (by omega)
    obtain ⟨l1, u1⟩ := ih hF' r hr Y
    obtain ⟨l2, u2⟩ := ih hF' (5 * r % 6) hr' (Y / p)
    rw [Finset.prod_insert hpF, Finset.prod_insert hpF, Finset.card_insert_of_notMem hpF]
    have hp0 : 0 < p := hpc.1.pos
    have hp5 : (5 : ℤ) ≤ p := by exact_mod_cast (show 5 ≤ p by have := hpc.2; omega)
    have hD : (0 : ℤ) ≤ ∏ q ∈ F, (q : ℤ) := Finset.prod_nonneg (fun q _ => by positivity)
    have hN : (0 : ℤ) ≤ ∏ q ∈ F, ((q : ℤ) - 1) := Finset.prod_nonneg (fun q hq => by
      have : 5 ≤ q := by have := (hF' q hq).2; omega
      have : (5 : ℤ) ≤ q := by exact_mod_cast this
      linarith)
    have habc : (sieveCount F r Y : ℤ) =
        (sieveCount (insert p F) r Y : ℤ) + (sieveCount F (5 * r % 6) (Y / p) : ℤ) := by
      exact_mod_cast hrec
    have hy1 : (p : ℤ) * ((Y / p : ℕ) : ℤ) ≤ Y := by exact_mod_cast Nat.mul_div_le Y p
    have hy2 : (Y : ℤ) ≤ p * (((Y / p : ℕ) : ℤ) + 1) := by
      have := Nat.lt_mul_div_succ Y hp0
      have : Y ≤ p * (Y / p + 1) := this.le
      exact_mod_cast this
    set D := ∏ q ∈ F, (q : ℤ)
    set N := ∏ q ∈ F, ((q : ℤ) - 1)
    set a := (sieveCount F r Y : ℤ)
    set b := (sieveCount F (5 * r % 6) (Y / p) : ℤ)
    set c := (sieveCount (insert p F) r Y : ℤ)
    set y := ((Y / p : ℕ) : ℤ)
    set t := (2 : ℤ) ^ F.card
    have hp0' : (0 : ℤ) ≤ p := by positivity
    have hm : 6 * ((p : ℤ) * D) * a = 6 * ((p : ℤ) * D) * c + 6 * ((p : ℤ) * D) * b := by
      rw [habc]; ring
    rw [pow_succ]
    constructor
    · have f1 := mul_le_mul_of_nonneg_left l1 hp0'
      have f2 := mul_le_mul_of_nonneg_left u2 hp0'
      have f3 := mul_le_mul_of_nonneg_right hy1 hN
      linarith
    · have g1 := mul_le_mul_of_nonneg_left u1 hp0'
      have g2 := mul_le_mul_of_nonneg_left l2 hp0'
      have g3 := mul_le_mul_of_nonneg_right hy2 hN
      linarith

/-! ### Counting class numbers -/

/-- At most `M / 3 - c` numbers `≡ 2 (mod 3)` lie in `[3 c + 5, M]`. -/
theorem card_le_of_mod_three (s : Finset ℕ) (c M : ℕ)
    (hs : ∀ x ∈ s, x % 3 = 2 ∧ 3 * c + 5 ≤ x ∧ x ≤ M) : s.card ≤ M / 3 - c := by
  have h : s.card ≤ (Finset.Icc (c + 1) (M / 3)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x / 3) ?_ ?_
    · intro x hx
      have := hs x (by simpa using hx)
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    · intro x hx y hy hxy
      have := hs x (by simpa using hx)
      have := hs y (by simpa using hy)
      simp only at hxy
      omega
  simp only [Nat.card_Icc] at h
  omega

/-- The largest of `|s| = m` numbers `≡ 2 (mod 3)`, all at least `3 c + 5`, is at least
`3 (c + m) + 2`. -/
theorem le_of_insert_max {a c : ℕ} {s : Finset ℕ} (ha : ∀ x ∈ s, x < a)
    (hs : ∀ x ∈ insert a s, x % 3 = 2 ∧ 3 * c + 5 ≤ x) : 3 * (c + s.card + 1) + 2 ≤ a := by
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  have h := card_le_of_mod_three (insert a s) c a (fun x hx => by
    refine ⟨(hs x hx).1, (hs x hx).2, ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact le_rfl
    · exact (ha x hx).le)
  rw [Finset.card_insert_of_notMem has] at h
  have := (hs a (Finset.mem_insert_self a s)).1
  omega

/-- `∏ (1 - 1 / p) ≥ 4 / (3 |s| + 4)` for distinct `p ≡ 5 (mod 6)`, cross-multiplied. -/
theorem four_mul_prod_le (s : Finset ℕ) (hs : ∀ x ∈ s, x % 6 = 5) :
    4 * ∏ x ∈ s, (x : ℤ) ≤ (3 * s.card + 4) * ∏ x ∈ s, ((x : ℤ) - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' : ∀ x ∈ s, x % 6 = 5 := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hbound := le_of_insert_max (c := 0) ha (fun x hx => by have := hs x hx; omega)
    have IH := ih hs'
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hN : (0 : ℤ) ≤ ∏ x ∈ s, ((x : ℤ) - 1) := Finset.prod_nonneg (fun q hq => by
      have : 5 ≤ q := by have := hs' q hq; omega
      have : (5 : ℤ) ≤ q := by exact_mod_cast this
      linarith)
    have hb : (3 : ℤ) * (s.card : ℤ) + 5 ≤ a := by exact_mod_cast (by omega : 3 * s.card + 5 ≤ a)
    have h1 := mul_le_mul_of_nonneg_left IH (by positivity : (0 : ℤ) ≤ a)
    have h2 := mul_nonneg (by linarith : (0 : ℤ) ≤ 3 * a - 3 * s.card - 7) hN
    push_cast
    nlinarith

/-- `fprod c m = ∏_{i = 1}^{m} (3 (c + i) + 2)`. -/
def fprod (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => fprod c m * (3 * (c + m + 1) + 2)

theorem fprod_le_prod (c : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, x % 3 = 2 ∧ 3 * c + 5 ≤ x) :
    fprod c s.card ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp [fprod]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' : ∀ x ∈ s, x % 3 = 2 ∧ 3 * c + 5 ≤ x := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hbound := le_of_insert_max ha hs
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, fprod]
    calc fprod c s.card * (3 * (c + s.card + 1) + 2) ≤ (∏ x ∈ s, x) * a :=
          Nat.mul_le_mul (ih hs') hbound
      _ = a * ∏ x ∈ s, x := mul_comm _ _

/-! ### The sieve bound -/

/-- `Yk k = 3 (3 k + 4) 2 ^ (k - 1) + 1`. -/
def Yk (k : ℕ) : ℕ := 3 * (3 * k + 4) * 2 ^ (k - 1) + 1

/-- Outside any set of `k ≥ 1` class primes there is a class prime at most `Yk k`. -/
theorem exists_classPrime_le_Yk (F : Finset ℕ) (hF : ∀ p ∈ F, ClassPrime p) (hk : 1 ≤ F.card) :
    ∃ q, ClassPrime q ∧ q ∉ F ∧ q ≤ Yk F.card := by
  obtain ⟨hlo, -⟩ := sieveCount_bounds F hF 5 (Or.inr rfl) (Yk F.card)
  have hρ := four_mul_prod_le F (fun x hx => (hF x hx).2)
  have hD : (0 : ℤ) < ∏ p ∈ F, (p : ℤ) := Finset.prod_pos (fun p hp => by
    have := (hF p hp).1.pos
    exact_mod_cast this)
  have hS : 0 < sieveCount F 5 (Yk F.card) := by
    by_contra h0
    have h0' : sieveCount F 5 (Yk F.card) = 0 := by omega
    rw [h0', Nat.cast_zero, zero_add] at hlo
    obtain ⟨j, hj⟩ : ∃ j, F.card = j + 1 := ⟨F.card - 1, by omega⟩
    have hYk : ((Yk F.card : ℕ) : ℤ) + 1 = 3 * (3 * (F.card : ℤ) + 4) * 2 ^ j + 2 := by
      simp only [Yk, hj, Nat.add_sub_cancel]
      push_cast
      ring
    have h2k : (2 : ℤ) ^ F.card = 2 * 2 ^ j := by rw [hj, pow_succ]; ring
    set D := ∏ p ∈ F, (p : ℤ)
    set N := ∏ p ∈ F, ((p : ℤ) - 1)
    have hY0 : (0 : ℤ) ≤ ((Yk F.card : ℕ) : ℤ) + 1 := by positivity
    have e1 := mul_le_mul_of_nonneg_right hρ hY0
    have e2 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℤ) ≤ 3 * F.card + 4)
    have e3 : D * (4 * (((Yk F.card : ℕ) : ℤ) + 1) - 6 * (3 * F.card + 4) * 2 ^ F.card) ≤ 0 := by
      linarith
    have e4 : 4 * (((Yk F.card : ℕ) : ℤ) + 1) - 6 * (3 * F.card + 4) * 2 ^ F.card = 8 := by
      rw [hYk, h2k]
      ring
    rw [e4] at e3
    linarith
  unfold sieveCount at hS
  obtain ⟨m, hm⟩ := Finset.card_pos.1 hS
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨q, hq, hqm⟩ := exists_classPrime_dvd m hm.2.1
  exact ⟨q, hq, fun hqF => hm.2.2 q hqF hqm, le_trans (Nat.le_of_dvd (by omega) hqm) (by omega)⟩

/-- The class primes below `g`. -/
def classBelow (g : ℕ) : Finset ℕ := (Finset.range g).filter (fun p => classB p = true)

theorem mem_classBelow {g p : ℕ} : p ∈ classBelow g ↔ p < g ∧ ClassPrime p := by
  simp [classBelow, classB_iff]

theorem prod_classBelow_succ (p : ℕ) :
    ∏ x ∈ classBelow (p + 1), x =
      if classB p = true then (∏ x ∈ classBelow p, x) * p else ∏ x ∈ classBelow p, x := by
  unfold classBelow
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

theorem prod_classBelow_dvd (n g : ℕ) (hmin : ∀ p, ClassPrime p → p < g → p ∣ n) :
    ∏ p ∈ classBelow g, p ∣ n :=
  Finset.prod_primes_dvd n (fun _ hp => (mem_classBelow.1 hp).2.1.prime)
    (fun p hp => hmin p (mem_classBelow.1 hp).2 (mem_classBelow.1 hp).1)

theorem le_Yk_of_least (g : ℕ) (hk : 1 ≤ (classBelow g).card) :
    g ≤ Yk (classBelow g).card := by
  obtain ⟨q, hq, hqF, hqY⟩ :=
    exists_classPrime_le_Yk (classBelow g) (fun p hp => (mem_classBelow.1 hp).2) hk
  have : g ≤ q := by
    by_contra h
    exact hqF (mem_classBelow.2 ⟨by omega, hq⟩)
  omega

/-- Evaluates s before passing it on (the kernel then computes each product once). -/
def forceB (s : ℕ) (f : ℕ → Bool) : Bool :=
  match s with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem forceB_eq (s : ℕ) (f : ℕ → Bool) : forceB s f = f s := by
  cases s <;> rfl

/-- A single pass over `p < 522` with a running product of the class primes below `p`: every
class prime `g` with `101 < g < 522` satisfies `12 · 83 ^ 3 · g ^ 6 ≤ ∏_{p < g} p`. -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, p, acc =>
    match classB p with
    | true => (decide (p ≤ 101) || decide (12 * 83 ^ 3 * p ^ 6 ≤ acc)) &&
        forceB (acc * p) (scan f (p + 1))
    | false => scan f (p + 1) acc

theorem scan_spec : ∀ f p, scan f p (∏ x ∈ classBelow p, x) = true → ∀ g, p ≤ g → g < p + f →
    classB g = true → g ≤ 101 ∨ 12 * 83 ^ 3 * g ^ 6 ≤ ∏ x ∈ classBelow g, x := by
  intro f
  induction f with
  | zero => intro _ _ _ h1 h2; omega
  | succ f ih =>
    intro p h g hpg hgf hg
    have hsucc := prod_classBelow_succ p
    cases hc : classB p with
    | true =>
      simp only [scan, hc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      rw [forceB_eq] at h2
      simp only [hc, ↓reduceIte] at hsucc
      rcases Nat.eq_or_lt_of_le hpg with rfl | hlt
      · exact h1
      · exact ih (p + 1) (by rw [hsucc]; exact h2) g hlt (by omega) hg
    | false =>
      simp only [scan, hc] at h
      simp only [hc, ↓reduceIte, Bool.false_eq_true] at hsucc
      rcases Nat.eq_or_lt_of_le hpg with rfl | hlt
      · rw [hc] at hg
        exact absurd hg (by decide)
      · exact ih (p + 1) (by rw [hsucc]; exact h) g hlt (by omega) hg

theorem scan_ok : scan 522 0 1 = true := by
  decide +kernel

theorem classBelow_522_card : (classBelow 522).card = 51 := by
  decide +kernel

theorem classBelow_522_prod : 12 * 83 ^ 3 * Yk 51 ^ 6 ≤ ∏ x ∈ classBelow 522, x := by
  decide +kernel

theorem scan_correct (g : ℕ) (hg : ClassPrime g) (h : g < 522) :
    g ≤ 101 ∨ 12 * 83 ^ 3 * g ^ 6 ≤ ∏ x ∈ classBelow g, x := by
  have h0 : ∏ x ∈ classBelow 0, x = 1 := by simp [classBelow]
  exact scan_spec 522 0 (by rw [h0]; exact scan_ok) g (Nat.zero_le g) (by omega) ((classB_iff g).2 hg)

/-- `64 (3 k + 7) ^ 6 ≤ (3 k + 5) (3 k + 4) ^ 6` for `k ≥ 51`. -/
theorem poly_step (k : ℕ) (hk : 51 ≤ k) : 64 * (3 * k + 7) ^ 6 ≤ (3 * k + 5) * (3 * k + 4) ^ 6 := by
  have h1 : 157 * (3 * k + 7) ≤ 160 * (3 * k + 4) := by omega
  have h2 : (157 * (3 * k + 7)) ^ 6 ≤ (160 * (3 * k + 4)) ^ 6 := Nat.pow_le_pow_left h1 6
  have h3 : 64 * 160 ^ 6 ≤ 158 * 157 ^ 6 := by norm_num
  have h4 : 158 ≤ 3 * k + 5 := by omega
  refine Nat.le_of_mul_le_mul_left (c := 157 ^ 6) ?_ (by norm_num)
  calc 157 ^ 6 * (64 * (3 * k + 7) ^ 6) = 64 * (157 * (3 * k + 7)) ^ 6 := by ring
    _ ≤ 64 * (160 * (3 * k + 4)) ^ 6 := Nat.mul_le_mul_left _ h2
    _ = (64 * 160 ^ 6) * (3 * k + 4) ^ 6 := by ring
    _ ≤ (158 * 157 ^ 6) * (3 * k + 4) ^ 6 := Nat.mul_le_mul_right _ h3
    _ ≤ ((3 * k + 5) * 157 ^ 6) * (3 * k + 4) ^ 6 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
    _ = 157 ^ 6 * ((3 * k + 5) * (3 * k + 4) ^ 6) := by ring

theorem Yk_step (k : ℕ) (hk : 51 ≤ k) : Yk (k + 1) ^ 6 ≤ (3 * k + 5) * Yk k ^ 6 := by
  have h1 : Yk (k + 1) * (3 * k + 4) ≤ 2 * (3 * k + 7) * Yk k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Yk, show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, pow_succ]
    have : 0 ≤ 2 ^ j := Nat.zero_le _
    nlinarith
  have h2 : Yk (k + 1) ^ 6 * (3 * k + 4) ^ 6 ≤ ((3 * k + 5) * Yk k ^ 6) * (3 * k + 4) ^ 6 :=
    calc Yk (k + 1) ^ 6 * (3 * k + 4) ^ 6 = (Yk (k + 1) * (3 * k + 4)) ^ 6 := by ring
      _ ≤ (2 * (3 * k + 7) * Yk k) ^ 6 := Nat.pow_le_pow_left h1 6
      _ = 64 * (3 * k + 7) ^ 6 * Yk k ^ 6 := by ring
      _ ≤ (3 * k + 5) * (3 * k + 4) ^ 6 * Yk k ^ 6 := Nat.mul_le_mul_right _ (poly_step k hk)
      _ = ((3 * k + 5) * Yk k ^ 6) * (3 * k + 4) ^ 6 := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

theorem K_Yk_le (t : ℕ) :
    12 * 83 ^ 3 * Yk (51 + t) ^ 6 ≤ (∏ x ∈ classBelow 522, x) * fprod 51 t := by
  induction t with
  | zero => simpa [fprod] using classBelow_522_prod
  | succ t ih =>
    have hs := Yk_step (51 + t) (by omega)
    calc 12 * 83 ^ 3 * Yk (51 + (t + 1)) ^ 6 = 12 * 83 ^ 3 * Yk (51 + t + 1) ^ 6 := by
          rw [Nat.add_assoc]
      _ ≤ 12 * 83 ^ 3 * ((3 * (51 + t) + 5) * Yk (51 + t) ^ 6) := Nat.mul_le_mul_left _ hs
      _ = (3 * (51 + t) + 5) * (12 * 83 ^ 3 * Yk (51 + t) ^ 6) := by ring
      _ ≤ (3 * (51 + t) + 5) * ((∏ x ∈ classBelow 522, x) * fprod 51 t) :=
          Nat.mul_le_mul_left _ ih
      _ = (∏ x ∈ classBelow 522, x) * fprod 51 (t + 1) := by
          rw [fprod, show 3 * (51 + t + 1) + 2 = 3 * (51 + t) + 5 by omega]
          ring

/-- **Sieve bound.** If `n ≥ 12 · 83 ^ 3 · 101 ^ 6` and `g` is the least class prime not
dividing `n`, then `n ≥ 12 · 83 ^ 3 · g ^ 9` (for `g < 23`) or `n ≥ 12 · 83 ^ 3 · g ^ 6`. -/
theorem sieve_bound (n : ℕ) (hn : 7283561068220327844 ≤ n) (g : ℕ) (hg : ClassPrime g)
    (hmin : ∀ p, ClassPrime p → p < g → p ∣ n) :
    (g < 23 → 12 * 83 ^ 3 * g ^ 9 ≤ n) ∧ (23 ≤ g → 12 * 83 ^ 3 * g ^ 6 ≤ n) := by
  have hn0 : 0 < n := by omega
  have hD : ∏ p ∈ classBelow g, p ≤ n := Nat.le_of_dvd hn0 (prod_classBelow_dvd n g hmin)
  constructor
  · intro h23
    have hg17 : g ≤ 17 := by have := hg.2; omega
    calc 12 * 83 ^ 3 * g ^ 9 ≤ 12 * 83 ^ 3 * 17 ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg17 9)
      _ ≤ 7283561068220327844 := by norm_num
      _ ≤ n := hn
  · intro _
    by_cases h101 : g ≤ 101
    · calc 12 * 83 ^ 3 * g ^ 6 ≤ 12 * 83 ^ 3 * 101 ^ 6 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h101 6)
        _ = 7283561068220327844 := by norm_num
        _ ≤ n := hn
    by_cases h522 : g < 522
    · rcases scan_correct g hg h522 with h | h
      · omega
      · exact le_trans h hD
    · have hsub : classBelow 522 ⊆ classBelow g := by
        intro x hx
        rw [mem_classBelow] at hx ⊢
        exact ⟨by omega, hx.2⟩
      have hcardF : 51 ≤ (classBelow g).card :=
        classBelow_522_card ▸ Finset.card_le_card hsub
      have hgY := le_Yk_of_least g (by omega)
      obtain ⟨t, ht⟩ : ∃ t, (classBelow g).card = 51 + t := ⟨(classBelow g).card - 51, by omega⟩
      have hsd := Finset.card_sdiff_add_card_eq_card hsub
      rw [classBelow_522_card] at hsd
      have hcard_sd : (classBelow g \ classBelow 522).card = t := by omega
      have hfp : fprod 51 t ≤ ∏ x ∈ classBelow g \ classBelow 522, x := by
        rw [← hcard_sd]
        apply fprod_le_prod
        intro x hx
        rw [Finset.mem_sdiff, mem_classBelow, mem_classBelow] at hx
        obtain ⟨⟨hxg, hxc⟩, hx2⟩ := hx
        have hx522 : 522 ≤ x := by
          by_contra h
          exact hx2 ⟨by omega, hxc⟩
        exact ⟨by have := hxc.2; omega, by omega⟩
      have hprod : (∏ x ∈ classBelow 522, x) * fprod 51 t ≤ ∏ p ∈ classBelow g, p := by
        rw [← Finset.prod_sdiff hsub, mul_comm]
        exact Nat.mul_le_mul_right _ hfp
      calc 12 * 83 ^ 3 * g ^ 6 ≤ 12 * 83 ^ 3 * Yk (51 + t) ^ 6 := by
            rw [← ht]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgY 6)
        _ ≤ (∏ x ∈ classBelow 522, x) * fprod 51 t := K_Yk_le t
        _ ≤ ∏ p ∈ classBelow g, p := hprod
        _ ≤ n := hD

end ClassicalNumberTheory
