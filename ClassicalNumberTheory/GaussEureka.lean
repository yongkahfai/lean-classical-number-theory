module

public import ClassicalNumberTheory.Unimodular
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Gauss's Eureka Theorem via Ankeny's 1957 Proof (Real-Free)

Proves `gauss_eureka` unconditionally without real analysis or Minkowski's convex body
theorem, combining `ClassicalNumberTheory.unimodular_three_represents_sq` with Ankeny's
1957 auxiliary prime `q` (via Dirichlet's theorem on primes in arithmetic progressions,
CRT, and Jacobi reciprocity):
- `sum_three_squares_of_mod_eight_eq_three_squarefree`: squarefree `m ≡ 3 (mod 8)`.
- `sum_three_squares_of_mod_eight_eq_three`: all `N ≡ 3 (mod 8)` via square-factor descent.
- `gauss_eureka`: every natural number `Q` is a sum of three triangular numbers
  `a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2`.
-/

@[expose] public section

namespace ClassicalNumberTheory

open Matrix

private lemma chi4_one_or_neg_one {p : ℕ} (hp : p % 2 = 1) :
    ZMod.χ₄ p = 1 ∨ ZMod.χ₄ p = -1 := by
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h <;> rw [ZMod.χ₄_nat_mod_four, h] <;> decide

private lemma exists_nat_modEq_jacobi_neg_two :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) → ps.Nodup →
      ∃ a : ℕ, a % 8 = 1 ∧ a.Coprime (8 * ps.prod) ∧
        ∀ p ∈ ps, jacobiSym (a : ℤ) p = jacobiSym (-2 : ℤ) p
  | [], _, _ => ⟨1, by norm_num, by norm_num, by simp⟩
  | p :: rest, hprimes, hnodup => by
    have ⟨hp_prime, _hp_odd⟩ := hprimes p (by simp)
    have hrest_primes : ∀ q ∈ rest, q.Prime ∧ q % 2 = 1 :=
      fun q hq => hprimes q (by simp [hq])
    have ⟨hp_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨a₀, ha₀_8, ha₀_cop, ha₀_jac⟩ :=
      exists_nat_modEq_jacobi_neg_two rest hrest_primes hrest_nodup
    have : Fact p.Prime := ⟨hp_prime⟩
    have hneg2_ne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (-2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
      have hdvd2 : p ∣ 2 := Int.ofNat_dvd.mp (by simpa using hdvd.neg_right)
      have := Nat.le_of_dvd (by norm_num) hdvd2
      have := hp_prime.two_le
      omega
    have hleg_cases := legendreSym.eq_one_or_neg_one p hneg2_ne0
    have ⟨c, hc_cop, hc_jac⟩ :
        ∃ c : ℕ, c.Coprime p ∧ jacobiSym (c : ℤ) p = jacobiSym (-2 : ℤ) p := by
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      rcases hleg_cases with h1 | hm1
      · refine ⟨1, Nat.coprime_one_left p, ?_⟩
        rw [h1]; simp [jacobiSym.one_left]
      · have hnr : ∃ x : ZMod p, ¬ IsSquare x := by
          by_contra hall
          push Not at hall
          have hnot_inj : ¬ Function.Injective (fun x : ZMod p => x ^ 2) := by
            intro hinj
            have h1neg : (1 : ZMod p) ^ 2 = (-1 : ZMod p) ^ 2 := by ring
            have heq : (1 : ZMod p) = -1 := hinj h1neg
            have h20 : (2 : ZMod p) = 0 := by
              have := congr_arg (· + 1) heq
              simpa [one_add_one_eq_two] using this
            have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
            have := Nat.le_of_dvd (by norm_num) hdvd2
            have := hp_prime.two_le; omega
          have hlt : (Finset.univ.image (fun x : ZMod p => x ^ 2)).card <
              (Finset.univ : Finset (ZMod p)).card := by
            by_contra hge
            push Not at hge
            have hsurj_eq := Finset.card_image_le (s := Finset.univ) (f := fun x : ZMod p => x ^ 2)
            have heq_card : (Finset.univ.image (fun x : ZMod p => x ^ 2)).card =
                (Finset.univ : Finset (ZMod p)).card := le_antisymm hsurj_eq hge
            have hinj_on := Finset.injOn_of_card_image_eq heq_card
            exact hnot_inj (fun x y hxy => hinj_on (Finset.mem_univ x) (Finset.mem_univ y) hxy)
          have hge : (Finset.univ : Finset (ZMod p)).card ≤
              (Finset.univ.image (fun x : ZMod p => x ^ 2)).card := by
            refine Finset.card_le_card ?_
            intro y _
            obtain ⟨z, hz⟩ := hall y
            exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, by rw [sq]; exact hz.symm⟩
          omega
        obtain ⟨x, hx⟩ := hnr
        refine ⟨x.val, ?_, ?_⟩
        · have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ IsSquare.zero)
          have hnd : ¬ p ∣ x.val := fun hd => hx0 (by
            have := (ZMod.natCast_eq_zero_iff x.val p).mpr hd
            simpa using this)
          exact (hp_prime.coprime_iff_not_dvd.mpr hnd).symm
        · rw [hm1, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
          simpa using hx
    have hcop_mod : (8 * rest.prod).Coprime p := by
      refine Nat.Coprime.mul_left ?_ ?_
      · have h2p : Nat.Coprime 2 p :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by
            intro hd; have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega)
        simpa using h2p.pow_left 3
      · rw [Nat.coprime_list_prod_left_iff]
        intro q hq
        have hqp : q ≠ p := fun heq => hp_not_mem (heq ▸ hq)
        exact (Nat.coprime_primes (hrest_primes q hq).1 hp_prime).mpr hqp
    let crt := Nat.chineseRemainder hcop_mod a₀ c
    refine ⟨crt.val, ?_, ?_, ?_⟩
    · have hmod8 : crt.val % 8 = a₀ % 8 := crt.property.1.of_dvd ⟨rest.prod, rfl⟩
      omega
    · rw [List.prod_cons, show 8 * (p * rest.prod) = (8 * rest.prod) * p by ring]
      exact Nat.Coprime.mul_right
        ((modEq_coprime_left crt.property.1).mpr ha₀_cop)
        ((modEq_coprime_left crt.property.2).mpr hc_cop)
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq_rest
      · rw [← hc_jac]
        exact jacobiSym.mod_left' (by exact_mod_cast crt.property.2)
      · rw [← ha₀_jac q hq_rest]
        have hq_dvd : q ∣ 8 * rest.prod := dvd_mul_of_dvd_right (List.dvd_prod hq_rest) 8
        have hmod : crt.val ≡ a₀ [MOD q] := crt.property.1.of_dvd hq_dvd
        exact jacobiSym.mod_left' (by exact_mod_cast hmod)

private lemma exists_sq_modEq_neg_one_of_primes :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p % 2 = 1) → ps.Nodup →
      ∀ (k : ℤ), (∀ p ∈ ps, jacobiSym k p = 1) →
        ∃ t : ℤ, (ps.prod : ℤ) ∣ (t ^ 2 - k)
  | [], _, _, _, _ => ⟨0, by simp⟩
  | p :: rest, hprimes, hnodup, k, hjac => by
    have ⟨hp_prime, _hp_odd⟩ := hprimes p (by simp)
    have ⟨hp_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hrest_primes : ∀ q ∈ rest, q.Prime ∧ q % 2 = 1 :=
      fun q hq => hprimes q (by simp [hq])
    obtain ⟨t₀, ht₀⟩ := exists_sq_modEq_neg_one_of_primes rest hrest_primes hrest_nodup k
      (fun q hq => hjac q (by simp [hq]))
    have : Fact p.Prime := ⟨hp_prime⟩
    have hjp : jacobiSym k p = 1 := hjac p (by simp)
    have hne0 : (k : ZMod p) ≠ 0 := by
      intro h0
      have hj0 : jacobiSym k p = 0 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        have : legendreSym p k = 0 := by simp [legendreSym, h0]
        exact this
      omega
    have hsq : IsSquare (k : ZMod p) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym] at hjp
      exact (legendreSym.eq_one_iff p hne0).mp hjp
    obtain ⟨r, hr⟩ := hsq
    let r_nat : ℕ := r.val
    have hcop : rest.prod.Coprime p := by
      rw [Nat.coprime_list_prod_left_iff]
      intro q hq
      exact (Nat.coprime_primes (hrest_primes q hq).1 hp_prime).mpr
        (fun heq => hp_not_mem (heq ▸ hq))
    let t₀_nat : ℕ := (t₀ % (rest.prod : ℤ)).toNat
    let crt := Nat.chineseRemainder hcop t₀_nat r_nat
    refine ⟨(crt.val : ℤ), ?_⟩
    rw [List.prod_cons, Nat.cast_mul]
    have hcop_z : IsCoprime (p : ℤ) (rest.prod : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hcop.symm
    refine hcop_z.mul_dvd ?_ ?_
    · have hmod_p : (crt.val : ZMod p) = r := by
        have h : crt.val ≡ r_nat [MOD p] := crt.property.2
        have hz : (crt.val : ZMod p) = (r_nat : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
        simpa [r_nat, ZMod.natCast_zmod_val] using hz
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd ((crt.val : ℤ) ^ 2 - k) p).mp ?_
      push_cast
      rw [hmod_p, sq, ← hr, sub_self]
    · have hrest_pos : 0 < rest.prod := List.prod_pos (fun q hq => (hrest_primes q hq).1.pos)
      have hmod_r : (crt.val : ℤ) ≡ t₀ [ZMOD (rest.prod : ℤ)] := by
        have h1 : (crt.val : ℤ) ≡ (t₀_nat : ℤ) [ZMOD (rest.prod : ℤ)] := by
          exact_mod_cast crt.property.1
        have h2 : (t₀_nat : ℤ) = t₀ % (rest.prod : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg t₀ (by positivity))
        rw [h2] at h1
        exact h1.trans (Int.mod_modEq t₀ (rest.prod : ℤ))
      have hdvd_diff : (rest.prod : ℤ) ∣ ((crt.val : ℤ) ^ 2 - t₀ ^ 2) := by
        have hsub : t₀ ^ 2 ≡ (crt.val : ℤ) ^ 2 [ZMOD (rest.prod : ℤ)] := (hmod_r.pow 2).symm
        exact Int.modEq_iff_dvd.mp hsub
      have hEq : (crt.val : ℤ) ^ 2 - k = ((crt.val : ℤ) ^ 2 - t₀ ^ 2) + (t₀ ^ 2 - k) := by ring
      rw [hEq]
      exact dvd_add hdvd_diff ht₀

/-- Every squarefree natural number `m ≡ 3 (mod 8)` is a sum of three integer squares
(Ankeny 1957, using the real-free 3D Hermite reduction). -/
theorem sum_three_squares_of_mod_eight_eq_three_squarefree
    (m : ℕ) (hsq : Squarefree m) (hm8 : m % 8 = 3) :
    ∃ x y z : ℤ, (m : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  by_cases hm3 : m = 3
  · subst hm3; exact ⟨1, 1, 1, by norm_num⟩
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  let ps : List ℕ := m.primeFactors.toList
  have hps_nodup : ps.Nodup := m.primeFactors.nodup_toList
  have hps_primes : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := Finset.mem_toList.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    refine ⟨hpr, ?_⟩
    rcases hpr.eq_two_or_odd with rfl | hodd
    · have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd; omega
    · exact hodd
  have hps_prod : ps.prod = m := by
    change m.primeFactors.toList.prod = m
    rw [Finset.prod_toList]
    exact Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨a, ha8, ha_cop, ha_jac⟩ := exists_nat_modEq_jacobi_neg_two ps hps_primes hps_nodup
  rw [hps_prod] at ha_cop
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (8 * m) (by omega) ha_cop
  have hq8 : q % 8 = 1 := by
    have h : q % 8 = a % 8 := hq_mod.of_dvd (show 8 ∣ 8 * m from ⟨m, rfl⟩)
    omega
  have hq4 : q % 4 = 1 := by omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hcop_qm : q.Coprime m :=
    ((modEq_coprime_left hq_mod).mpr ha_cop).symm.coprime_mul_left.symm
  have hcop_2qm : (2 * q).Coprime m := by
    refine Nat.Coprime.mul_left ?_ hcop_qm
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega))
  have hj_neg_m_q : jacobiSym (-(m : ℤ)) q = 1 := by
    have hchi : ZMod.χ₄ q = 1 := by rw [ZMod.χ₄_nat_mod_four, hq4]; rfl
    rw [show (-(m : ℤ)) = (-1 : ℤ) * (m : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hq_odd, hchi, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq4]
    have hprod_jac : ∀ (a' : ℤ) (s' : Finset ℕ), (∀ p ∈ s', p ≠ 0) →
        jacobiSym a' (∏ p ∈ s', p) = ∏ p ∈ s', jacobiSym a' p := by
      intro a' s' hs'
      induction s' using Finset.cons_induction with
      | empty => simp [jacobiSym.one_right]
      | cons p s hp ih =>
        have hp0 : p ≠ 0 := hs' p (Finset.mem_cons_self p s)
        have hs0 : ∀ q ∈ s, q ≠ 0 := fun q hq => hs' q (Finset.mem_cons_of_mem hq)
        have hps0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
        rw [Finset.prod_cons, Finset.prod_cons]
        have : NeZero p := ⟨hp0⟩
        have : NeZero (∏ q ∈ s, q) := ⟨hps0⟩
        rw [jacobiSym.mul_right, ih hs0]
    have hm_pf_ne0 : ∀ p ∈ m.primeFactors, p ≠ 0 :=
      fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hprod_eq : jacobiSym (q : ℤ) m = ∏ p ∈ m.primeFactors, jacobiSym (q : ℤ) p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact hprod_jac (q : ℤ) m.primeFactors hm_pf_ne0
    have hprod_neg2 : jacobiSym (-2 : ℤ) m = ∏ p ∈ m.primeFactors, jacobiSym (-2 : ℤ) p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact hprod_jac (-2 : ℤ) m.primeFactors hm_pf_ne0
    rw [hprod_eq, Finset.prod_congr rfl (fun p hp => by
      have hp_mem : p ∈ ps := Finset.mem_toList.mpr hp
      have hp_dvd : p ∣ 8 * m := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 8
      have hmod_p : (q : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (hq_mod.of_dvd hp_dvd)
      rw [jacobiSym.mod_left' hmod_p, ha_jac p hp_mem]), ← hprod_neg2,
      jacobiSym.at_neg_two hm_odd]
    have hm_zmod8 : (m : ZMod 8) = 3 := by
      rw [← ZMod.natCast_mod m 8, hm8]; rfl
    change (match (m : ZMod 8) with
      | 0 => 0 | 2 => 0 | 4 => 0 | 6 => 0
      | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1) = 1
    rw [hm_zmod8]
  have : Fact q.Prime := ⟨hq_prime⟩
  have hneg_m_ne0 : (-(m : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ (m : ℤ) :=
      dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(m : ℤ)) q).mp (by simpa using h0))
    have : q ∣ m := by exact_mod_cast hdvd
    have := Nat.le_of_dvd (by omega) this
    omega
  have hsq_neg_m : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hj_neg_m_q
    have hne0' : (((-(m : ℤ) : ℤ)) : ZMod q) ≠ 0 := by simpa using hneg_m_ne0
    exact (legendreSym.eq_one_iff q hne0').mp hj_neg_m_q
  obtain ⟨b₀, hb₀⟩ := hsq_neg_m
  let b : ℤ := if b₀.val % 2 = 1 then (b₀.val : ℤ) else (b₀.val : ℤ) + (q : ℤ)
  have hb_odd : Odd b := by
    by_cases h : b₀.val % 2 = 1
    · exact ⟨(b₀.val / 2 : ℕ), by simp only [b, h, ↓reduceIte]; omega⟩
    · exact ⟨((b₀.val + q) / 2 : ℕ), by simp only [b, h, ↓reduceIte]; omega⟩
  have h2q_dvd : (2 * (q : ℤ)) ∣ (b ^ 2 + (m : ℤ)) := by
    have hcop_2q : IsCoprime (2 : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega))
    refine hcop_2q.mul_dvd ?_ ?_
    · obtain ⟨j, hj⟩ := hb_odd
      have hm2 : (m : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) + 1 := by omega
      refine ⟨2 * j ^ 2 + 2 * j + ((m / 2 : ℕ) : ℤ) + 1, ?_⟩
      rw [hj, hm2]; ring
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ 2 + (m : ℤ)) q).mp ?_
      have hb_z : (b : ZMod q) = b₀ := by
        by_cases h : b₀.val % 2 = 1 <;> simp [b, h]
      push_cast
      rw [hb_z, sq, ← hb₀]
      simp
  obtain ⟨inv2q, hinv2q⟩ : ∃ inv2q : ℤ, (m : ℤ) ∣ ((2 * (q : ℤ)) * inv2q - 1) := by
    have hcop_z : IsCoprime (2 * (q : ℤ)) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2qm
    obtain ⟨u, v, huv⟩ := hcop_z
    exact ⟨u, ⟨-v, by linarith⟩⟩
  have hinv_jac : ∀ p ∈ ps, jacobiSym (-inv2q) p = 1 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := Finset.mem_toList.mp hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    have hp_prime : p.Prime := (hps_primes p hp).1
    have hp_odd' : p ≠ 2 := by have := (hps_primes p hp).2; omega
    have : Fact p.Prime := ⟨hp_prime⟩
    have hj_2q_p : jacobiSym (2 * (q : ℤ)) p = jacobiSym (-1 : ℤ) p := by
      have hp_dvd_8m : p ∣ 8 * m := dvd_mul_of_dvd_right hp_dvd 8
      have hmod_p : (q : ℤ) ≡ (a : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast (hq_mod.of_dvd hp_dvd_8m)
      have h1 : jacobiSym (-2 * (q : ℤ)) p = 1 := by
        have hrew : (-2 * (q : ℤ)) = (-2 : ℤ) * (q : ℤ) := by ring
        rw [hrew, jacobiSym.mul_left, jacobiSym.mod_left' hmod_p, ha_jac p hp]
        have hneg2_ne : ((-2 : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd2 : p ∣ 2 := by
            have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h0
            exact Int.ofNat_dvd.mp (by simpa using hd.neg_right)
          have := Nat.le_of_dvd (by norm_num) hdvd2
          have := hp_prime.two_le; omega
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        rcases legendreSym.eq_one_or_neg_one p hneg2_ne with h | h <;> simp [h]
      have hmul : jacobiSym (-1 : ℤ) p * jacobiSym (2 * (q : ℤ)) p = jacobiSym (-2 * (q : ℤ)) p := by
        rw [← jacobiSym.mul_left]; congr 1; ring
      have hsq1 : jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p = 1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_neg_one hp_odd']
        rcases chi4_one_or_neg_one (hps_primes p hp).2 with h | h <;> simp [h]
      calc jacobiSym (2 * (q : ℤ)) p
          = jacobiSym (-1 : ℤ) p * (jacobiSym (-1 : ℤ) p * jacobiSym (2 * (q : ℤ)) p) := by
            rw [← mul_assoc, hsq1, one_mul]
        _ = jacobiSym (-1 : ℤ) p * 1 := by rw [hmul, h1]
        _ = jacobiSym (-1 : ℤ) p := mul_one _
    have hdvd_p : (p : ℤ) ∣ ((2 * (q : ℤ)) * inv2q - 1) :=
      dvd_trans (by exact_mod_cast hp_dvd) hinv2q
    have hmod_1 : (2 * (q : ℤ)) * (-inv2q) ≡ -1 [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      rcases hdvd_p with ⟨w, hw⟩
      exact ⟨w, by linarith⟩
    have hprod_j : jacobiSym (2 * (q : ℤ)) p * jacobiSym (-inv2q) p = jacobiSym (-1 : ℤ) p := by
      rw [← jacobiSym.mul_left]; exact jacobiSym.mod_left' hmod_1
    have hsq1 : jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p = 1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.at_neg_one hp_odd']
      rcases chi4_one_or_neg_one (hps_primes p hp).2 with h | h <;> simp [h]
    rw [hj_2q_p] at hprod_j
    calc jacobiSym (-inv2q) p
        = jacobiSym (-1 : ℤ) p * (jacobiSym (-1 : ℤ) p * jacobiSym (-inv2q) p) := by
          rw [← mul_assoc, hsq1, one_mul]
      _ = jacobiSym (-1 : ℤ) p * jacobiSym (-1 : ℤ) p := by rw [hprod_j]
      _ = 1 := hsq1
  obtain ⟨t, ht_raw⟩ := exists_sq_modEq_neg_one_of_primes ps hps_primes hps_nodup (-inv2q) hinv_jac
  rw [hps_prod] at ht_raw
  have hm_dvd_t : (m : ℤ) ∣ (2 * (q : ℤ) * t ^ 2 + 1) := by
    have h1 : (m : ℤ) ∣ ((2 * (q : ℤ)) * (t ^ 2 - (-inv2q))) := dvd_mul_of_dvd_right ht_raw _
    have hEq : 2 * (q : ℤ) * t ^ 2 + 1 =
        (2 * (q : ℤ)) * (t ^ 2 - (-inv2q)) - ((2 * (q : ℤ)) * inv2q - 1) := by ring
    rw [hEq]
    exact dvd_sub h1 hinv2q
  obtain ⟨k, hk⟩ := hm_dvd_t
  obtain ⟨s, hs⟩ := h2q_dvd
  have h2q_dvd_A22 : (2 * (q : ℤ)) ∣ (b ^ 2 * k + 1) := by
    have hcop_z : IsCoprime (2 * (q : ℤ)) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_2qm
    refine hcop_z.dvd_of_dvd_mul_left ?_
    have hEq : (m : ℤ) * (b ^ 2 * k + 1) = b ^ 2 * ((m : ℤ) * k) + (m : ℤ) := by ring
    have hEq2 : b ^ 2 * (2 * (q : ℤ) * t ^ 2 + 1) + (m : ℤ) =
        2 * (q : ℤ) * (b ^ 2 * t ^ 2) + (b ^ 2 + m) := by ring
    rw [hEq, ← hk, hEq2, hs]
    exact ⟨b ^ 2 * t ^ 2 + s, by ring⟩
  obtain ⟨d, hd⟩ := h2q_dvd_A22
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(m : ℤ), 2 * t * q, t * b;
       2 * t * q, 2 * q * k, b * k;
       t * b, b * k, d]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hmk : (m : ℤ) * k = 2 * (q : ℤ) * t ^ 2 + 1 := hk.symm
    have hqd : 2 * (q : ℤ) * d = b ^ 2 * k + 1 := hd.symm
    linear_combination ((m : ℤ) * k - 2 * (q : ℤ) * t ^ 2) * hqd + hmk
  have hA_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ A.mulVec v := by
    intro v hv
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_prime.pos
    have hmk : (m : ℤ) * k - 2 * (q : ℤ) * t ^ 2 - 1 = 0 := by linarith
    have hqd : 2 * (q : ℤ) * d - b ^ 2 * k - 1 = 0 := by linarith
    have hid : 2 * (q : ℤ) * (m : ℤ) * (v ⬝ᵥ A.mulVec v) =
        2 * (q : ℤ) * ((m : ℤ) * v 0 + 2 * t * (q : ℤ) * v 1 + t * b * v 2) ^ 2 +
        (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 +
        (m : ℤ) * (v 2) ^ 2 := by
      simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination
        (m : ℤ) * (v 2) ^ 2 * hqd +
        (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 * hmk
    have hstrict : 0 <
        2 * (q : ℤ) * ((m : ℤ) * v 0 + 2 * t * (q : ℤ) * v 1 + t * b * v 2) ^ 2 +
        (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 +
        (m : ℤ) * (v 2) ^ 2 := by
      have hs1 : 0 ≤ 2 * (q : ℤ) * ((m : ℤ) * v 0 + 2 * t * (q : ℤ) * v 1 + t * b * v 2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hs2 : 0 ≤ (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 := sq_nonneg _
      have hs3 : 0 ≤ (m : ℤ) * (v 2) ^ 2 := mul_nonneg (le_of_lt hm_pos) (sq_nonneg _)
      by_cases hv2 : v 2 = 0
      · by_cases hv1 : v 1 = 0
        · have hv0 : v 0 ≠ 0 := by
            intro h0; apply hv; ext i; fin_cases i
            · exact h0
            · exact hv1
            · exact hv2
          have ht1 : 0 < 2 * (q : ℤ) * ((m : ℤ) * v 0 + 2 * t * (q : ℤ) * v 1 + t * b * v 2) ^ 2 := by
            rw [hv1, hv2]; simp only [mul_zero, add_zero]
            exact mul_pos (by linarith) (sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hm_pos) hv0))
          linarith
        · have ht2 : 0 < (2 * (q : ℤ) * v 1 + b * v 2) ^ 2 := by
            rw [hv2]; simp only [mul_zero, add_zero]
            exact sq_pos_of_ne_zero (mul_ne_zero (by linarith) hv1)
          linarith
      · have ht3 : 0 < (m : ℤ) * (v 2) ^ 2 := mul_pos hm_pos (sq_pos_of_ne_zero hv2)
        linarith
    have h2qm_pos : 0 < 2 * (q : ℤ) * (m : ℤ) := mul_pos (by linarith) hm_pos
    nlinarith [hid, hstrict, h2qm_pos]
  obtain ⟨x, y, z, hxyz⟩ := unimodular_three_represents_sq A hA_sym hA_pos hA_det ![1, 0, 0]
  have h00 : (![1, 0, 0] : Fin 3 → ℤ) ⬝ᵥ A.mulVec ![1, 0, 0] = (m : ℤ) := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨x, y, z, by rwa [h00] at hxyz⟩

/-- Every natural number `N ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem sum_three_squares_of_mod_eight_eq_three (N : ℕ) (hN : N % 8 = 3) :
    ∃ x y z : ℤ, (N : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hsq : Squarefree N
    · exact sum_three_squares_of_mod_eight_eq_three_squarefree N hsq hN
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp_prime, hpp_dvd⟩ := hsq
      have hp_odd : p % 2 = 1 := by
        rcases hp_prime.eq_two_or_odd with rfl | hodd
        · have : 4 ∣ N := hpp_dvd; omega
        · exact hodd
      have hpp_mod8 : (p * p) % 8 = 1 := by
        have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [Nat.mul_mod, h]
      obtain ⟨M, hM⟩ := hpp_dvd
      have hM_mod8 : M % 8 = 3 := by
        have := congr_arg (· % 8) hM
        rw [Nat.mul_mod, hpp_mod8, one_mul, Nat.mod_mod] at this
        omega
      have hM_lt : M < N := by
        have hp2 : 1 < p * p := by nlinarith [hp_prime.two_le]
        have hM_pos : 0 < M := by omega
        nlinarith
      obtain ⟨x, y, z, hxyz⟩ := ih M hM_lt hM_mod8
      refine ⟨p * x, p * y, p * z, ?_⟩
      have hcast : (N : ℤ) = (p : ℤ) ^ 2 * (M : ℤ) := by
        have : (N : ℤ) = ((p * p * M : ℕ) : ℤ) := by exact_mod_cast hM
        push_cast at this; linarith
      rw [hcast, hxyz]; ring

/-- **Gauss's Eureka Theorem**: Every natural number `Q` is a sum of three triangular numbers
`a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2`. -/
theorem gauss_eureka (Q : ℕ) :
    ∃ a b c : ℕ, Q = a * (a - 1) / 2 + b * (b - 1) / 2 + c * (c - 1) / 2 := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_squares_of_mod_eight_eq_three (8 * Q + 3) (by omega)
  let u := x.natAbs
  let v := y.natAbs
  let w := z.natAbs
  have huvw : 8 * Q + 3 = u ^ 2 + v ^ 2 + w ^ 2 := by
    have : ((8 * Q + 3 : ℕ) : ℤ) = ((u ^ 2 + v ^ 2 + w ^ 2 : ℕ) : ℤ) := by
      push_cast [u, v, w]; simpa [sq_abs] using hxyz
    exact_mod_cast this
  have hsq_mod8 : ∀ k : ℕ, k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
    intro k
    have : k % 8 < 8 := Nat.mod_lt k (by omega)
    rw [sq, Nat.mul_mod]
    interval_cases (k % 8) <;> decide
  have hu_odd : u % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hu1 : u ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : u % 8 = 0 ∨ u % 8 = 2 ∨ u % 8 = 4 ∨ u % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hu1; omega)
  have hv_odd : v % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hv1 : v ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : v % 8 = 0 ∨ v % 8 = 2 ∨ v % 8 = 4 ∨ v % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hv1; omega)
  have hw_odd : w % 2 = 1 := by
    have h1 := hsq_mod8 u; have h2 := hsq_mod8 v; have h3 := hsq_mod8 w
    have hm : (u ^ 2 % 8 + v ^ 2 % 8 + w ^ 2 % 8) % 8 = 3 := by omega
    have hw1 : w ^ 2 % 8 = 1 := by omega
    by_contra hev
    have : w % 8 = 0 ∨ w % 8 = 2 ∨ w % 8 = 4 ∨ w % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hw1; omega)
  let a := u / 2 + 1
  let b := v / 2 + 1
  let c := w / 2 + 1
  have htri_sq : ∀ k : ℕ, k % 2 = 1 → 8 * ((k / 2 + 1) * (k / 2) / 2) + 1 = k ^ 2 := by
    intro k hk
    have hdiv : (k / 2 + 1) * (k / 2) = 2 * ((k / 2 + 1) * (k / 2) / 2) := by
      have hev : 2 ∣ (k / 2 + 1) * (k / 2) :=
        Nat.even_mul_pred_self (k / 2 + 1) |> even_iff_two_dvd.mp
      exact (Nat.mul_div_cancel' hev).symm
    have hkl : k = 2 * (k / 2) + 1 := by omega
    nlinarith
  have ha := htri_sq u hu_odd
  have hb := htri_sq v hv_odd
  have hc := htri_sq w hw_odd
  refine ⟨a, b, c, ?_⟩
  simp only [a, b, c, Nat.add_sub_cancel]
  omega

end ClassicalNumberTheory
