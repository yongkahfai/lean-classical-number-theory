module

public import ClassicalNumberTheory.SevenCubesDensity

/-!
# Four simultaneous moduli for seven cubes

Reserve four class primes in the fill construction. For the resulting Q
each of the moduli 3pQ divides the common modulus 3PQ. Count simultaneous
misses using four residues of the quotient by 6Q. This avoids counting
the same target more than once when several Watson windows apply.
-/

@[expose] public section

namespace ClassicalNumberTheory
namespace FourModuli

def P : ℕ := 641 * 647 * 653 * 659

private def extra : List ℕ := [311,317,347,353,359,383]
private def V := P * fillV
private def W := extra.prod * fillW
private def Y := extra.prod * fillY

private theorem start : FillState V (P*W) Y ∧ Cov W Y := by
  have cov : Cov W Y := Cov.doubles extra cov_fill (by decide +kernel)
  have prod : ClassProd (P*W) := by
    let l := [641,647,653,659] ++ extra ++ basePrimes ++ dblPrimes
    have h := classProd_of_list l (by decide +kernel) (by decide +kernel)
    exact h
  exact ⟨⟨prod, by decide +kernel, fun x hx hy => by
    obtain ⟨d,hd,a,b⟩ := cov x hx hy
    exact ⟨d, hd.mul_left P, a, b⟩, by decide +kernel⟩, cov⟩

private theorem grow (s : ℕ) :
    ∃ w y, FillState V (P*w) y ∧ Cov w y ∧ 5^s*Y ≤ y := by
  induction s with
  | zero => exact ⟨W,Y,start.1,start.2,by simp⟩
  | succ s ih =>
    obtain ⟨w,y,state,cov,hy⟩ := ih
    obtain ⟨q,hq,le,next⟩ := state.step_bounded (by decide +kernel)
    rw [show q*(P*w) = P*(q*w) by ring] at next
    refine ⟨q*w,q*y,next,cov.double (by omega) le,?_⟩
    rw [show 5^(s+1)*Y = 5*(5^s*Y) by ring]
    exact Nat.mul_le_mul hq hy

theorem fill (x : ℕ) (hx : 83 ≤ x) :
    ∃ Q, ClassProd (P*Q) ∧ x < Q ∧ 20*Q ≤ 23*x := by
  obtain ⟨w,y,state,cov,hy⟩ := grow x
  have lt : x < 5^x := Nat.lt_pow_self (by decide)
  have le : 5^x ≤ 5^x*Y := Nat.le_mul_of_pos_right _ (by decide +kernel)
  obtain ⟨Q,hd,a,b⟩ := cov x hx (by omega)
  exact ⟨Q,state.1.of_dvd (Nat.mul_dvd_mul_left P hd),a,b⟩

def hit (j : ℕ) : Prop :=
  j%641 < 58 ∨ j%647 < 58 ∨ j%653 < 58 ∨ j%659 < 58

instance (j : ℕ) : Decidable (hit j) := by unfold hit; infer_instance

def roots (Q : ℕ) := (Finset.range (6*(P*Q))).filter fun t => hit (t/(6*Q))

private theorem crt {a b : ℕ} (h₁ : a%641 = b%641) (h₂ : a%647 = b%647)
    (h₃ : a%653 = b%653) (h₄ : a%659 = b%659) : a ≡ b [MOD P] := by
  unfold P
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (641*647*653) 659),
      ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (641*647) 653),
      ← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 641 647)]
  exact ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩

theorem count (Q : ℕ) (pos : 0 < Q) : 31*(6*(P*Q)) ≤ 100*(roots Q).card := by
  let f (t : ℕ) := (t%(6*Q), t/(6*Q)%641-58, t/(6*Q)%647-58,
    t/(6*Q)%653-58, t/(6*Q)%659-58)
  let A := (Finset.range (6*(P*Q))).filter fun t => ¬ hit (t/(6*Q))
  let B := Finset.range (6*Q) ×ˢ Finset.range 583 ×ˢ Finset.range 589 ×ˢ
    Finset.range 595 ×ˢ Finset.range 601
  have misses : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn f
    · intro t _
      have := Nat.mod_lt t (show 0 < 6*Q by omega)
      simp only [B, f, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      omega
    · intro a ha b hb eq
      obtain ⟨ha, na⟩ := Finset.mem_filter.mp (show a ∈ A from ha)
      obtain ⟨hb, nb⟩ := Finset.mem_filter.mp (show b ∈ A from hb)
      simp only [hit, not_or, not_lt] at na nb
      have cancel {x y : ℕ} (hx : 58 ≤ x) (hy : 58 ≤ y) (h : x-58 = y-58) : x = y := by
        rw [← Nat.sub_add_cancel hx, ← Nat.sub_add_cancel hy, h]
      simp only [f, Prod.mk.injEq] at eq
      have lim (t : ℕ) (ht : t < 6*(P*Q)) : t/(6*Q) < P :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*Q)).mpr (by rwa [show P*(6*Q) = 6*(P*Q) by ring])
      have same : a/(6*Q) ≡ b/(6*Q) [MOD P] := crt
        (cancel na.1 nb.1 eq.2.1) (cancel na.2.1 nb.2.1 eq.2.2.1)
        (cancel na.2.2.1 nb.2.2.1 eq.2.2.2.1) (cancel na.2.2.2 nb.2.2.2 eq.2.2.2.2)
      have div := same.eq_of_lt_of_lt (lim a (Finset.mem_range.mp ha)) (lim b (Finset.mem_range.mp hb))
      exact (Nat.mod_add_div a (6*Q)).symm.trans (by rw [eq.1, div, Nat.mod_add_div])
  have sum := Finset.card_filter_add_card_filter_not (s := Finset.range (6*(P*Q)))
    (fun t => hit (t/(6*Q)))
  rw [Finset.card_range] at sum
  change (roots Q).card + A.card = _ at sum
  simp only [B, Finset.card_product, Finset.card_range] at misses
  unfold P at sum ⊢
  omega

private theorem parity (d : ℕ) : d^3%2 = d%2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one d with h|h <;> rw [h]

theorem inject {B R a b : ℕ} (hr : ClassProd R) (ha : a < 6*R) (hb : b < 6*R)
    (eq : sevenBlockTarget B R a = sevenBlockTarget B R b) : a = b := by
  have h : a^3 ≡ b^3 [MOD 6*R] := by
    have h1 := sevenBlockTarget_mod (B := B) (d := a) hr
    rw [eq] at h1
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h1.symm.trans (sevenBlockTarget_mod hr))
  have odd := hr.mod_six
  have cop : Nat.Coprime 2 (3*R) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [show 6*R = 2*(3*R) by ring, ← Nat.modEq_and_modEq_iff_modEq_mul cop] at h
  have h2 : a ≡ b [MOD 2] := (parity a).symm.trans (h.1.trans (parity b))
  obtain ⟨sf, primes⟩ := hr.siksek_modulus
  have ht (u : ℕ) : 8*u^3 ≡ 8*(u%(3*R))^3 [MOD 3*R] :=
    ((Nat.mod_modEq u _).pow 3).symm.mul_left 8
  have h3 : a ≡ b [MOD 3*R] :=
    (existsUnique_siksek_root sf primes (8*a^3)).unique
      ⟨Nat.mod_lt _ (by omega), ht a⟩
      ⟨Nat.mod_lt _ (by omega), (h.2.mul_left 8).trans (ht b)⟩
  have both := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h2,h3⟩
  rw [show 2*(3*R) = 6*R by ring] at both
  exact both.eq_of_lt_of_lt ha hb

private theorem select {j : ℕ} (h : hit j) :
    ∃ p, p ∣ P ∧ 641 ≤ p ∧ p ≤ 659 ∧ j%p < 58 := by
  rcases h with h|h|h|h
  · exact ⟨641,by decide,by decide,by decide,h⟩
  · exact ⟨647,by decide,by decide,by decide,h⟩
  · exact ⟨653,by decide,by decide,by decide,h⟩
  · exact ⟨659,by decide,by decide,by decide,h⟩

/-- A small quotient residue selects a Watson window for any divisor p
of the common multiplier R. The size bounds are independent of the index. -/
theorem represent_of_hit {B Q t R p k : ℕ} (hq : ClassProd (R*Q)) (pos : 0 < Q)
    (hp : p ∣ R) (small : t/(6*Q)%p < k)
    (bottom : 27*(p*Q)^3 + 81*(p*Q) + 36*(k*(6*Q))^3 ≤ 36*B)
    (top : 2*(B+6*(R*Q)) ≤ 3*(p*Q)^3) :
    B ≤ sevenBlockTarget B (R*Q) t ∧ sevenBlockTarget B (R*Q) t < B+6*(R*Q) ∧
      IsSumCubes 7 (sevenBlockTarget B (R*Q) t) := by
  let d := t % (6*Q*p)
  have ds : d < k*(6*Q) := by
    rw [← Nat.mod_mul_right_div_self] at small
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*Q)).mp small
    unfold d
    omega
  have hpq := Nat.mul_dvd_mul_right hp Q
  have odd := (hq.of_dvd hpq).mod_six
  have interval : B ≤ sevenBlockTarget B (R*Q) t ∧
      sevenBlockTarget B (R*Q) t < B+6*(R*Q) := by
    unfold sevenBlockTarget
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by have := hq.pos; omega)) _⟩
  have hd : d ≡ t [MOD 6*(p*Q)] := by
    rw [show 6*(p*Q) = 6*Q*p by ring]
    exact Nat.mod_modEq _ _
  refine ⟨interval.1, interval.2,
    isSumCubes_seven_of_opposite_cube (m := 3*(p*Q)) (t := d) ?_ (by omega) ?_ ?_ ?_⟩
  · have h := (sevenBlockTarget_mod (B := B) (d := t) hq).of_dvd
      (show 2 ∣ 6*(R*Q) from ⟨3*(R*Q), by ring⟩)
    have eq := (hd.pow 3).of_dvd (show 2 ∣ 6*(p*Q) from ⟨3*(p*Q), by ring⟩)
    have := hq.mod_six
    unfold Nat.ModEq at h eq
    omega
  · exact ((sevenBlockTarget_cube hq).of_dvd (Nat.mul_dvd_mul_left 3 hpq)).trans
      ((hd.pow 3).of_dvd (show 3*(p*Q) ∣ 6*(p*Q) from ⟨2,by ring⟩)).symm
  · have := Nat.pow_le_pow_left ds.le 3
    rw [mul_pow 3]
    omega
  · rw [mul_pow 3]
    omega

private theorem represent {B Q t x : ℕ} (hq : ClassProd (P*Q)) (ht : t ∈ roots Q)
    (hx : 800 ≤ x) (gt : x < Q) (size : 20*Q ≤ 23*x)
    (low : 3*(641*x)^3 ≤ 2*(B+6*(P*Q))) (high : 2*(B+6*(P*Q)) ≤ 3*(641*Q)^3) :
    B ≤ sevenBlockTarget B (P*Q) t ∧ sevenBlockTarget B (P*Q) t < B+6*(P*Q) ∧
      IsSumCubes 7 (sevenBlockTarget B (P*Q) t) := by
  obtain ⟨p,hp,pl,pu,small⟩ := select (Finset.mem_filter.mp ht).2
  have lp : 641*Q ≤ p*Q := Nat.mul_le_mul_right Q pl
  have up : p*Q ≤ 659*Q := Nat.mul_le_mul_right Q pu
  apply represent_of_hit hq (by omega) hp small
  · have h2 := Nat.pow_le_pow_left size 3
    have h3 := Nat.pow_le_pow_left up 3
    have h4 : 800^2*x ≤ x^3 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx 2)
    rw [mul_pow 641] at low
    rw [mul_pow 659] at h3
    simp only [mul_pow] at h2 h3 ⊢
    unfold P at low
    omega
  · exact high.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left lp 3))

theorem block (N : ℕ) (large : 262167127748627784 < N) :
    ∃ B < N, ∃ S : Finset ℕ, 31*(N-B) ≤ 100*S.card ∧
      ∀ n ∈ S, B ≤ n ∧ n < N ∧ IsSumCubes 7 n := by
  obtain ⟨i, hl, hu⟩ := exists_cube_bracket (D := 2*N/(3*641^3)) (by omega)
  let x := i+1
  change x^3 ≤ 2*N/(3*641^3) at hl
  change 2*N/(3*641^3) < (x+1)^3 at hu
  have hx : 800 ≤ x := by
    by_contra! h
    have := Nat.pow_le_pow_left (show x+1 ≤ 800 by omega) 3
    omega
  obtain ⟨Q, hq, gt, size⟩ := fill x (by omega)
  have pos : 0 < Q := by omega
  have room : 6*(P*Q) ≤ N := by
    have h : 800^2*x ≤ x^3 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx 2)
    unfold P
    omega
  let B := N-6*(P*Q)
  have top : B+6*(P*Q) = N := Nat.sub_add_cancel room
  have pq := hq.pos
  refine ⟨B, by omega, (roots Q).image (sevenBlockTarget B (P*Q)), ?_, ?_⟩
  · have inj : Set.InjOn (sevenBlockTarget B (P*Q)) ↑(roots Q) := by
      intro a ha b hb eq
      exact inject hq (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) eq
    rw [Finset.card_image_iff.mpr inj, show N-B = 6*(P*Q) by omega]
    exact count Q pos
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    have h := Nat.pow_le_pow_left (show x+1 ≤ Q by omega) 3
    rw [← top] at hl hu
    have res := represent (B := B) hq ht hx gt size (by rw [mul_pow]; omega)
      (by rw [mul_pow]; omega)
    rwa [top] at res

end FourModuli

/-- At least 31 percent of every prefix [0,N) consists of distinct
integers representable by seven nonnegative cubes. -/
theorem seven_prefix_count_31 (N : ℕ) :
    ∃ S : Finset ℕ, 31*N ≤ 100*S.card ∧ ∀ n ∈ S, n < N ∧ IsSumCubes 7 n := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases tiny : N < 25
    · refine ⟨Finset.range (min 8 N), ?_, ?_⟩
      · rw [Finset.card_range]
        omega
      · intro n hn
        have := Finset.mem_range.mp hn
        refine ⟨by omega, (isSumCubes_seven_iff_le_454 n (by omega)).mpr ?_⟩
        simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton]
        omega
    by_cases small : N ≤ 262167127748627784
    · refine ⟨Finset.range N \ sevenCubeExceptions, ?_, ?_⟩
      · have h := Finset.card_sdiff_add_card_inter (Finset.range N) sevenCubeExceptions
        have le : (Finset.range N ∩ sevenCubeExceptions).card ≤ sevenCubeExceptions.card :=
          Finset.card_le_card Finset.inter_subset_right
        rw [sevenCubeExceptions_card] at le
        rw [Finset.card_range] at h
        omega
      · intro n hn
        obtain ⟨h,he⟩ := Finset.mem_sdiff.mp hn
        have := Finset.mem_range.mp h
        exact ⟨this, (isSumCubes_seven_iff_three_step n (by omega)).mpr he⟩
    obtain ⟨B,lt,T,ct,ht⟩ := FourModuli.block N (by omega)
    obtain ⟨S,cs,hs⟩ := ih B lt
    have dis : Disjoint S T :=
      Finset.disjoint_left.mpr fun n a b => (not_lt.mpr (ht n b).1) (hs n a).1
    refine ⟨S ∪ T, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis]
      omega
    · intro n hn
      rcases Finset.mem_union.mp hn with a|b
      · exact ⟨(hs n a).1.trans lt, (hs n a).2⟩
      exact (ht n b).2

end ClassicalNumberTheory
