module

public import ClassicalNumberTheory.EightCubesSieve

/-!
# The fill lemma: products of class primes in every window `(x, 23 x / 20]`

`ClassProd Q` says that `Q` is a product of distinct class primes (primes `≡ 5 (mod 6)`).

- `exists_classProd_fill`: for every `x ≥ 83` there is such a `Q` with `x < Q` and
  `20 Q ≤ 23 x`.

The proof has three parts.

1. A chain of 42 divisors of the product of the 19 class primes `5, …, 167`, each at most
   `23 / 20` times the previous one, covers every `x` in `[83, 14359]` (`14359 = 83 · 173`).
2. If every `x ∈ [83, Y]` is covered by divisors of `W`, and `83 q ≤ Y`, then every
   `x ∈ [83, q Y]` is covered by divisors of `q W`: use `q` times a divisor that covers `x / q`.
   This is applied with the 13 class primes `173, …, 293`.
3. With `V` the product of the 15 class primes `89, …, 239`, the number `6 (W / V) + V` is
   `≡ 5 (mod 6)`, so it has a class prime factor `q`, and `q ∤ W` by coprimality (Euclid's
   argument). The invariant `83 (6 (W / V) + V) ≤ Y` makes step 2 applicable with this `q` and
   is preserved, so the covered range can be extended without bound.

No result on primes in arithmetic progressions is used.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- `Q` is a product of distinct class primes. -/
inductive ClassProd : ℕ → Prop
  | one : ClassProd 1
  | mul {p Q : ℕ} : ClassPrime p → ¬ p ∣ Q → ClassProd Q → ClassProd (p * Q)

theorem ClassProd.pos {Q : ℕ} (h : ClassProd Q) : 0 < Q := by
  induction h with
  | one => exact Nat.one_pos
  | mul hp _ _ ih => exact Nat.mul_pos hp.1.pos ih

theorem ClassProd.mod_six {Q : ℕ} (h : ClassProd Q) : Q % 6 = 1 ∨ Q % 6 = 5 := by
  induction h with
  | one => left; rfl
  | @mul p Q hp _ _ ih =>
    have key := Nat.mul_mod p Q 6
    rw [hp.2] at key
    rcases ih with h | h <;> rw [h] at key <;> omega

theorem ClassProd.of_dvd {W : ℕ} (h : ClassProd W) : ∀ {d : ℕ}, d ∣ W → ClassProd d := by
  induction h with
  | one => intro d hd; rw [Nat.dvd_one.1 hd]; exact .one
  | @mul p Q hp hpQ _ ih =>
    intro d hd
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      have hd' : d' ∣ Q := (Nat.mul_dvd_mul_iff_left hp.1.pos).1 hd
      exact .mul hp (fun h => hpQ (Nat.dvd_trans h hd')) (ih hd')
    · have hcop : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp.1).2 hpd).symm
      exact ih (hcop.dvd_of_dvd_mul_left hd)

theorem ClassProd.coprime_div {W : ℕ} (h : ClassProd W) :
    ∀ {V : ℕ}, V ∣ W → Nat.Coprime V (W / V) := by
  induction h with
  | one => intro V hV; rw [Nat.dvd_one.1 hV]; exact Nat.coprime_one_left _
  | @mul p Q hp hpQ _ ih =>
    intro V hV
    by_cases hpV : p ∣ V
    · obtain ⟨V', rfl⟩ := hpV
      have hV' : V' ∣ Q := (Nat.mul_dvd_mul_iff_left hp.1.pos).1 hV
      rw [Nat.mul_div_mul_left _ _ hp.1.pos]
      have h1 : Nat.Coprime (Q / V') p :=
        ((Nat.Prime.coprime_iff_not_dvd hp.1).2
          (fun h => hpQ (Nat.dvd_trans h (Nat.div_dvd_of_dvd hV')))).symm
      exact (Nat.Coprime.mul_right h1 (ih hV').symm).symm
    · have hcop : Nat.Coprime V p := ((Nat.Prime.coprime_iff_not_dvd hp.1).2 hpV).symm
      have hVQ : V ∣ Q := hcop.dvd_of_dvd_mul_left hV
      rw [Nat.mul_div_assoc p hVQ]
      exact Nat.Coprime.mul_right hcop (ih hVQ)

theorem not_dvd_prod_of_primes {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, (∀ a ∈ l, a.Prime) → p ∉ l → ¬ p ∣ l.prod
  | [], _, _, h => hp.one_lt.ne' (Nat.dvd_one.1 h)
  | a :: l, hl, hpl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · exact hpl (by rw [(Nat.prime_dvd_prime_iff_eq hp (hl a (by simp))).1 h1]; simp)
    · exact not_dvd_prod_of_primes hp l (fun b hb => hl b (by simp [hb]))
        (fun h' => hpl (by simp [h'])) h1

theorem classProd_of_list : ∀ l : List ℕ, l.all classB = true → l.Nodup → ClassProd l.prod
  | [], _, _ => .one
  | a :: l, h, hn => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.nodup_cons] at hn
    rw [List.prod_cons]
    have ha : ClassPrime a := (classB_iff a).1 h.1
    have hl : ∀ b ∈ l, ClassPrime b := fun b hb => (classB_iff b).1 (List.all_eq_true.1 h.2 b hb)
    exact .mul ha (not_dvd_prod_of_primes ha.1 l (fun b hb => (hl b hb).1) hn.1)
      (classProd_of_list l h.2 hn.2)

/-! ### Covering by divisors -/

/-- Every `x ∈ [83, Y]` has a divisor `Q` of `W` with `x < Q` and `20 Q ≤ 23 x`. -/
def Cov (W Y : ℕ) : Prop := ∀ x, 83 ≤ x → x ≤ Y → ∃ Q, Q ∣ W ∧ x < Q ∧ 20 * Q ≤ 23 * x

/-- Checks a chain of divisors of `W`, each at most `23 / 20` times the previous one,
ending above `Y`. -/
def chainB (W Y : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => decide (Y < prev)
  | prev, Q :: l => decide (prev < Q) && decide (20 * Q ≤ 23 * prev) && W % Q == 0 &&
      chainB W Y Q l

theorem chainB_spec (W Y : ℕ) : ∀ (l : List ℕ) (prev : ℕ), chainB W Y prev l = true →
    ∀ x, prev ≤ x → x ≤ Y → ∃ Q, Q ∣ W ∧ x < Q ∧ 20 * Q ≤ 23 * x
  | [], prev, h, x, h1, h2 => by
    simp only [chainB, decide_eq_true_eq] at h
    omega
  | Q :: l, prev, h, x, h1, h2 => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨_, h20⟩, hdvd⟩, hrest⟩ := h
    by_cases hxQ : x < Q
    · exact ⟨Q, Nat.dvd_of_mod_eq_zero hdvd, hxQ, by omega⟩
    · exact chainB_spec W Y l Q hrest x (by omega) h2

theorem Cov.double {W Y q : ℕ} (h : Cov W Y) (hq : 0 < q) (hqY : 83 * q ≤ Y) :
    Cov (q * W) (q * Y) := by
  intro x hx hxY
  by_cases hxs : x ≤ Y
  · obtain ⟨Q, hQ, h1, h2⟩ := h x hx hxs
    exact ⟨Q, Dvd.dvd.mul_left hQ q, h1, h2⟩
  · have hx1 : 83 ≤ x / q := (Nat.le_div_iff_mul_le hq).2 (by omega)
    have hx2 : x / q ≤ Y := Nat.div_le_of_le_mul hxY
    obtain ⟨Q, hQ, h1, h2⟩ := h (x / q) hx1 hx2
    refine ⟨q * Q, Nat.mul_dvd_mul_left q hQ, ?_, ?_⟩
    · have e1 := Nat.lt_mul_div_succ x hq
      have e2 : q * (x / q + 1) ≤ q * Q := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h1)
      omega
    · have e3 := Nat.mul_div_le x q
      calc 20 * (q * Q) = q * (20 * Q) := by ring
        _ ≤ q * (23 * (x / q)) := Nat.mul_le_mul_left q h2
        _ = 23 * (q * (x / q)) := by ring
        _ ≤ 23 * x := Nat.mul_le_mul_left 23 e3

/-- Checks that the primes of a list can be used one after another in `Cov.double`. -/
def dblB : ℕ → List ℕ → Bool
  | _, [] => true
  | Y, q :: l => decide (0 < q) && decide (83 * q ≤ Y) && dblB (q * Y) l

theorem Cov.doubles : ∀ (l : List ℕ) {W Y : ℕ}, Cov W Y → dblB Y l = true →
    Cov (l.prod * W) (l.prod * Y)
  | [], W, Y, h, _ => by simpa using h
  | q :: l, W, Y, h, hb => by
    simp only [dblB, Bool.and_eq_true, decide_eq_true_eq] at hb
    have := Cov.doubles l (h.double hb.1.1 hb.1.2) hb.2
    rw [List.prod_cons]
    rwa [show q * l.prod * W = l.prod * (q * W) by ring,
      show q * l.prod * Y = l.prod * (q * Y) by ring]

/-! ### The starting certificate -/

/-- The 19 class primes up to `167`. -/
def basePrimes : List ℕ :=
  [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167]

/-- The next 13 class primes, `173, …, 293`. -/
def dblPrimes : List ℕ := [173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293]

/-- The 15 class primes `89, …, 239`. -/
def vPrimes : List ℕ :=
  [89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239]

/-- A chain of 42 divisors of `basePrimes.prod` covering `[83, 14359]`. -/
def baseChain : List ℕ :=
  [89, 101, 115, 131, 149, 167, 187, 205, 235, 265, 295, 319, 355, 391, 445, 505, 565, 649,
    745, 835, 943, 1081, 1243, 1411, 1595, 1819, 2059, 2329, 2599, 2929, 3337, 3799, 4321,
    4897, 5617, 6439, 7387, 8383, 9635, 11033, 12665, 14555]

/-- The product of the 32 class primes up to `293`. -/
def fillW : ℕ := (basePrimes ++ dblPrimes).prod

/-- `14359 · 173 · 179 ⋯ 293`. -/
def fillY : ℕ := dblPrimes.prod * 14359

/-- The product of the 15 class primes `89, …, 239`. -/
def fillV : ℕ := vPrimes.prod

theorem baseChain_ok : chainB basePrimes.prod 14359 83 baseChain = true := by
  decide +kernel

theorem dblPrimes_ok : dblB 14359 dblPrimes = true := by
  decide +kernel

theorem fillPrimes_class : (basePrimes ++ dblPrimes).all classB = true := by
  decide +kernel

theorem fillPrimes_nodup : (basePrimes ++ dblPrimes).Nodup := by
  decide +kernel

theorem fillV_dvd : fillW % fillV = 0 := by
  decide +kernel

theorem fillV_mod : fillV % 6 = 5 := by
  decide +kernel

theorem fill_invariant : 83 * (6 * (fillW / fillV) + fillV) ≤ fillY := by
  decide +kernel

theorem fillY_pos : 0 < fillY := by
  decide +kernel

theorem cov_fill : Cov fillW fillY := by
  have h := Cov.doubles dblPrimes (fun x hx hxY => chainB_spec _ _ baseChain 83 baseChain_ok x hx hxY)
    dblPrimes_ok
  unfold fillW fillY
  rwa [List.prod_append, mul_comm (basePrimes.prod)]

/-! ### Euclid's step -/

/-- The state of the extension: `W` is a product of distinct class primes, divisible by `V`, its
divisors cover `[83, Y]`, and `83 (6 (W / V) + V) ≤ Y`. -/
def FillState (V W Y : ℕ) : Prop :=
  ClassProd W ∧ V ∣ W ∧ Cov W Y ∧ 83 * (6 * (W / V) + V) ≤ Y

theorem FillState.step_bounded {V W Y : ℕ} (hV : V % 6 = 5) (h : FillState V W Y) :
    ∃ q, 5 ≤ q ∧ 83*q ≤ Y ∧ FillState V (q * W) (q * Y) := by
  obtain ⟨hW, hVW, hcov, hinv⟩ := h
  obtain ⟨q, hq, hqN⟩ := exists_classPrime_dvd (6 * (W / V) + V) (by omega)
  have hq5 : 5 ≤ q := by have := hq.2; have := hq.1.two_le; omega
  have hcop := hW.coprime_div hVW
  have hq6 : ¬ q ∣ 6 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    have h5 : q = 5 := by have := hq.2; omega
    subst h5
    norm_num at h
  have hqW : ¬ q ∣ W := by
    intro hqW
    rw [← Nat.mul_div_cancel' hVW] at hqW
    have key : q ∣ V ∧ q ∣ W / V := by
      rcases (Nat.Prime.dvd_mul hq.1).1 hqW with h1 | h1
      · refine ⟨h1, ?_⟩
        have h2 := Nat.dvd_sub hqN h1
        rw [Nat.add_sub_cancel] at h2
        rcases (Nat.Prime.dvd_mul hq.1).1 h2 with h3 | h3
        · exact absurd h3 hq6
        · exact h3
      · refine ⟨?_, h1⟩
        have h2 := Nat.dvd_sub hqN (Dvd.dvd.mul_left h1 6)
        rwa [Nat.add_sub_cancel_left] at h2
    have h1 := Nat.dvd_gcd key.1 key.2
    rw [Nat.Coprime.gcd_eq_one hcop] at h1
    exact hq.1.one_lt.ne' (Nat.dvd_one.1 h1)
  have hqle : q ≤ 6 * (W / V) + V := Nat.le_of_dvd (by omega) hqN
  refine ⟨q, hq5, le_trans (Nat.mul_le_mul_left 83 hqle) hinv, .mul hq hqW hW, Dvd.dvd.mul_left hVW q, hcov.double hq.1.pos
    (le_trans (Nat.mul_le_mul_left 83 hqle) hinv), ?_⟩
  rw [Nat.mul_div_assoc q hVW]
  have e1 : 1 * V ≤ q * V := Nat.mul_le_mul_right V (by omega)
  calc 83 * (6 * (q * (W / V)) + V) ≤ q * (83 * (6 * (W / V) + V)) := by nlinarith
    _ ≤ q * Y := Nat.mul_le_mul_left q hinv

theorem FillState.step {V W Y : ℕ} (hV : V % 6 = 5) (h : FillState V W Y) :
    ∃ q, 5 ≤ q ∧ FillState V (q * W) (q * Y) := by
  obtain ⟨q, hq, _, next⟩ := h.step_bounded hV
  exact ⟨q, hq, next⟩

theorem fillState_iter {V : ℕ} (hV : V % 6 = 5) {W Y : ℕ} (h : FillState V W Y) :
    ∀ s, ∃ W' Y', FillState V W' Y' ∧ 5 ^ s * Y ≤ Y'
  | 0 => ⟨W, Y, h, by simp⟩
  | s + 1 => by
    obtain ⟨W', Y', h', hY'⟩ := fillState_iter hV h s
    obtain ⟨q, hq5, hq⟩ := h'.step hV
    refine ⟨q * W', q * Y', hq, ?_⟩
    calc 5 ^ (s + 1) * Y = 5 * (5 ^ s * Y) := by ring
      _ ≤ q * Y' := Nat.mul_le_mul hq5 hY'

/-- **Fill lemma.** For every `x ≥ 83` there is a product `Q` of distinct class primes with
`x < Q ≤ 23 x / 20`. -/
theorem exists_classProd_fill (x : ℕ) (hx : 83 ≤ x) :
    ∃ Q, ClassProd Q ∧ x < Q ∧ 20 * Q ≤ 23 * x := by
  have h0 : FillState fillV fillW fillY :=
    ⟨classProd_of_list _ fillPrimes_class fillPrimes_nodup, Nat.dvd_of_mod_eq_zero fillV_dvd,
      cov_fill, fill_invariant⟩
  obtain ⟨W, Y, ⟨hW, -, hcov, -⟩, hY⟩ := fillState_iter fillV_mod h0 x
  have h1 : x < 5 ^ x := Nat.lt_pow_self (by norm_num)
  have h2 : 5 ^ x ≤ 5 ^ x * fillY := Nat.le_mul_of_pos_right _ fillY_pos
  obtain ⟨Q, hQ, h3, h4⟩ := hcov x hx (by omega)
  exact ⟨Q, hW.of_dvd hQ, h3, h4⟩

end ClassicalNumberTheory
