module

public import ClassicalNumberTheory.SevenCubesManyModuli

/-!
# Clusters of primes congruent to five modulo six

A uniform cap on dyadic prime counts would make the contribution of large
prime divisors too small to account for the survivors of the finite sieve.
All estimates use integer arithmetic.
-/

@[expose] public section

namespace ClassicalNumberTheory
namespace ClassCluster

def band (X : ℕ) := (classBelow (2*X)) \ (classBelow X)

theorem mem_band {X p : ℕ} : p ∈ band X ↔ X ≤ p ∧ p < 2*X ∧ ClassPrime p := by
  simp only [band, Finset.mem_sdiff, mem_classBelow]
  grind

private def hasLarge (X Y n : ℕ) := ∃ p ∈ classBelow (Y+1), X ≤ p ∧ p ∣ n

private instance (X Y n : ℕ) : Decidable (hasLarge X Y n) := by
  unfold hasLarge
  infer_instance

private def tailSet (X Y : ℕ) := (Finset.Icc 1 Y).filter (hasLarge X Y)

private theorem tail_bound (m A : ℕ) (cap : ∀ t ≥ A, (band (1200*t)).card ≤ m)
    (Y t : ℕ) (ht : A ≤ t) (pos : 0 < t) :
    1200*t*(tailSet (1200*t) Y).card ≤ 2*m*Y := by
  suffices aux : ∀ fuel t : ℕ, A ≤ t → 0 < t → Y+1 ≤ 1200*t+fuel →
      1200*t*(tailSet (1200*t) Y).card ≤ 2*m*Y from aux (Y+1) t ht pos (by omega)
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel step =>
  intro t ht pos room
  let X := 1200*t
  change X*(tailSet X Y).card ≤ _
  by_cases small : Y < X
  · have he : tailSet X Y = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨_,p,hp,hx,_⟩ := Finset.mem_filter.mp hn
      have := (mem_classBelow.mp hp).1
      omega
    simp [he]
  let f := fun z : ℕ × ℕ => z.1*z.2
  have sub : tailSet X Y ⊆
      ((band X ×ˢ Finset.Icc 1 (Y/X)).image f) ∪ tailSet (2*X) Y := by
    intro n hn
    obtain ⟨h,p,hp,hx,d⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    by_cases big : 2*X ≤ p
    · exact Or.inr (Finset.mem_filter.mpr ⟨h,p,hp,big,d⟩)
    obtain ⟨q,rfl⟩ := d
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
    refine Or.inl (Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr
      ⟨mem_band.mpr ⟨hx,by omega,(mem_classBelow.mp hp).2⟩,Finset.mem_Icc.mpr ⟨?_,?_⟩⟩,rfl⟩)
    · exact Nat.pos_of_mul_pos_left lo
    · exact (Nat.le_div_iff_mul_le (by unfold X; omega : 0 < X)).mpr
        (by rw [mul_comm]; exact (Nat.mul_le_mul_right q hx).trans hi)
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have e := Finset.card_image_le (s := band X ×ˢ Finset.Icc 1 (Y/X)) (f := f)
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at e
  have u := e.trans (Nat.mul_le_mul_right _ (cap t ht))
  have v := Nat.mul_le_mul_left X (c.trans (Nat.add_le_add_right u _))
  rw [Nat.mul_add, mul_left_comm X m] at v
  have w := Nat.mul_le_mul_left m (Nat.mul_div_le Y X)
  rw [mul_assoc 2 m]
  have dec : Y+1-1200*(2*t) < fuel := by unfold X at small; omega
  have ih := step _ dec (2*t) (by omega) (by omega) (by omega)
  rw [show 1200*(2*t) = 2*X by unfold X; ring, mul_assoc 2 X, mul_assoc 2 m] at ih
  omega

private theorem lower (F : Finset ℕ) (hF : ∀ p ∈ F, ClassPrime p) (Y : ℕ) :
    4*(Y+1) ≤ 6*(3*F.card+4)*(sieveCount F 5 Y + 2^F.card) := by
  have hlo := (sieveCount_bounds F hF 5 (.inr rfl) Y).1
  have hρ := four_mul_prod_le F (fun x hx => (hF x hx).2)
  have hD : (0 : ℤ) < ∏ p ∈ F, (p : ℤ) := Finset.prod_pos (fun p hp => by
    exact_mod_cast (hF p hp).1.pos)
  have e1 := mul_le_mul_of_nonneg_right hρ (by positivity : (0 : ℤ) ≤ Y+1)
  have e2 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℤ) ≤ 3 * F.card + 4)
  zify
  apply le_of_mul_le_mul_left _ hD
  linarith only [e1,e2]

private theorem sparse (m A : ℕ) (cap : ∀ t ≥ A, (band (1200*t)).card ≤ m)
    (t : ℕ) (ht : A ≤ t) (pos : 0 < t) :
    1200*t < 6*(3*(classBelow (1200*t)).card+4)*(m+1) := by
  let X := 1200*t
  let F := classBelow X
  let D := 6*(3*F.card+4)
  let Y := D*2^F.card
  have lo := lower F (fun _ h => (mem_classBelow.mp h).2) Y
  have sub : sieveCount F 5 Y ≤ (tailSet X Y).card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨h,r,avoid⟩ := Finset.mem_filter.mp hn
    have := Finset.mem_range.mp h
    obtain ⟨p,hp,d⟩ := exists_classPrime_dvd n r
    have le := Nat.le_of_dvd (by omega : 0 < n) d
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      p,mem_classBelow.mpr ⟨by omega,hp⟩,?_,d⟩
    by_contra! small
    exact avoid p (mem_classBelow.mpr ⟨small,hp⟩) d
  by_contra! big
  have ub : D*(m+1)*sieveCount F 5 Y ≤ 2*m*Y :=
    (Nat.mul_le_mul big sub).trans (tail_bound m A cap Y t ht pos)
  have hi : D*sieveCount F 5 Y ≤ 2*Y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
    nlinarith only [ub, Nat.zero_le Y]
  change 4*(Y+1) ≤ D*(_ + 2^F.card) at lo
  rw [Nat.mul_add D] at lo
  change 4*(Y+1) ≤ D*sieveCount F 5 Y + Y at lo
  omega

/-- Arbitrarily large dyadic intervals contain arbitrarily many class primes. -/
theorem dyadic (m A : ℕ) : ∃ t ≥ A, m < (band (1200*t)).card := by
  by_contra! cap
  let a := A + (m+1)^2 + 1
  have ha : A ≤ a := by unfold a; omega
  have pa : 0 < a := by unfold a; omega
  have bound (n : ℕ) : ∃ t ≥ a, a*(n+1) ≤ t ∧
      (classBelow (1200*t)).card ≤ 1200*a + n*m := by
    induction n with
    | zero =>
      refine ⟨a,le_rfl,by simp,?_⟩
      simpa [classBelow] using (Finset.card_filter_le (Finset.range (1200*a)) (fun p => classB p = true))
    | succ n ih =>
      obtain ⟨t,ht,h,c⟩ := ih
      have step := cap t (ha.trans ht)
      have sub : classBelow (1200*(2*t)) ⊆ classBelow (1200*t) ∪ band (1200*t) := by
        intro p hp
        obtain ⟨lt,hp⟩ := mem_classBelow.mp hp
        rw [Finset.mem_union,mem_classBelow,mem_band]
        by_cases h : p < 1200*t
        · exact .inl ⟨h,hp⟩
        exact .inr ⟨by omega,by omega,hp⟩
      have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      rw [Nat.succ_mul n m]
      exact ⟨2*t,by omega,by rw [Nat.mul_add a (n+1) 1]; omega,by omega⟩
  obtain ⟨t,ht,h,c⟩ := bound (36*(m+1))
  have small := sparse m A cap t (ha.trans ht) (pa.trans_le ht)
  have le := Nat.mul_le_mul_right (m+1) (Nat.mul_le_mul_left 6
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 c) 4))
  have aux : (m+1)^2 ≤ a := by unfold a; omega
  nlinarith only [small, le, h, aux, Nat.zero_le (a*m), Nat.zero_le (m^2), Nat.zero_le m]

/-- Choose exactly m distinct class primes in a common narrow window.
The lower cutoff A can exclude any fixed initial collection of primes. -/
theorem narrow (m A : ℕ) :
    ∃ k > A, ∃ l : List ℕ, l.length = m ∧ l.Nodup ∧ ClassProd l.prod ∧
      ∀ p ∈ l, ClassPrime p ∧ 1200*k ≤ 101*p ∧ p < 12*k := by
  obtain ⟨t,ht,many⟩ := dyadic (100*m) (A+1)
  let S := band (1200*t)
  generalize hI : Finset.Ico (100 : ℕ) 200 = I
  let f := fun i : ℕ => S.filter (fun p => p/(12*t) = i)
  have pos : 0 < 12*t := by omega
  have cover : S ⊆ I.biUnion f := by
    intro p hp
    have lim := (mem_band (X := 1200*t) (p := p)).mp hp
    refine Finset.mem_biUnion.mpr ⟨p/(12*t),(show p/(12*t) ∈ I from ?_),
      Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    rw [← hI, Finset.mem_Ico]
    exact ⟨(Nat.le_div_iff_mul_le pos).mpr (by omega), (Nat.div_lt_iff_lt_mul pos).mpr (by omega)⟩
  have big : ∃ i ∈ I, m < (f i).card := by
    by_contra! small
    have h := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul I f m small)
    rw [show I.card = 100 by rw [← hI]; simp] at h
    exact many.not_ge h
  obtain ⟨i,hi,h⟩ := big
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq h.le
  let k := (i+1)*t
  rw [← hI] at hi
  have low := Nat.mul_le_mul_right t (Finset.mem_Ico.mp hi).1
  have bounds (p : ℕ) (hp : p ∈ T.toList) :
      ClassPrime p ∧ 1200*k ≤ 101*p ∧ p < 12*k := by
    obtain ⟨hs,eq⟩ := Finset.mem_filter.mp (sub (Finset.mem_toList.mp hp))
    have a := (Nat.le_div_iff_mul_le pos).mp eq.ge
    have b := (Nat.div_lt_iff_lt_mul pos).mp (show p/(12*t) < i+1 by omega)
    rw [show i*(12*t) = 12*(i*t) by ring] at a
    rw [show (i+1)*(12*t) = 12*k by unfold k; ring] at b
    refine ⟨(mem_band.mp hs).2.2,?_,b⟩
    unfold k
    rw [Nat.succ_mul i t]
    omega
  refine ⟨k,by unfold k; rw [Nat.succ_mul i t]; omega,T.toList,by simpa using card,
    T.nodup_toList, classProd_of_list _ ?_ T.nodup_toList,bounds⟩
  exact List.all_eq_true.mpr fun p hp => (classB_iff p).mpr (bounds p hp).1

end ClassCluster

/-- For every requested precision there are arbitrarily long intervals
arbitrarily far out with at most a 2⁻ʳ fraction of exceptions. -/
theorem seven_dense_intervals (r A : ℕ) :
    ∃ B > A, ∃ L > A, ∃ S : Finset ℕ, 2^r*(L-S.card) ≤ L ∧
      ∀ n ∈ S, B ≤ n ∧ n < B+L ∧ IsSumCubes 7 n := by
  obtain ⟨k,hk,l,len,_,prod,bounds⟩ := ClassCluster.narrow (8*r) A
  obtain ⟨j,hj,s,hs,_,_,bs⟩ := ClassCluster.narrow 1 (l.prod+A)
  obtain ⟨Q,hQ⟩ := List.exists_mem_of_ne_nil s (show s ≠ [] by intro e; simp [e] at hs)
  obtain ⟨prime,lo,_⟩ := bs Q hQ
  have gt : l.prod < Q := by omega
  have pos := prod.pos
  have pq : ClassProd (l.prod*Q) := by
    rw [mul_comm]
    exact .mul prime (fun d => gt.not_ge (Nat.le_of_dvd pos d)) prod
  let B := 1800*(k*Q)^3
  have qk := Nat.le_mul_of_pos_left Q (show 0 < k by omega)
  have qq : Q*Q ≤ (k*Q)^3 := by
    have h := Nat.pow_le_pow_left qk 2
    rw [sq Q] at h
    exact h.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have w := Nat.mul_le_mul_right Q gt.le
  have base := Nat.pow_le_pow_right (show 0 < k*Q by omega) (show 1 ≤ 3 by decide)
  rw [pow_one] at base
  refine ⟨B, by unfold B; omega, 6*(l.prod*Q), ?_, ?_⟩
  · have := Nat.le_mul_of_pos_left Q pos
    omega
  apply ManyModuli.count_halving l k B r pq (by omega) len.ge
    (fun p hp => (bounds p hp).2.2.le)
  intro p hp
  obtain ⟨_,lower,upper⟩ := bounds p hp
  have a := Nat.mul_le_mul_right Q (show 11*k ≤ p by omega)
  have b := Nat.mul_le_mul_right Q upper.le
  rw [mul_assoc] at a b
  have c := Nat.pow_le_pow_left a 3
  have d := Nat.pow_le_pow_left b 3
  rw [mul_pow 11] at c
  rw [mul_pow 12] at d
  unfold B
  rw [show k*(6*Q) = 6*(k*Q) by ring, mul_pow 6]
  constructor <;> omega

/-- Every prescribed finite run length occurs beyond every cutoff. Each
missing value can spoil at most r starting positions for a run of length r. -/
theorem seven_consecutive (r A : ℕ) :
    ∃ B > A, ∀ i < r, IsSumCubes 7 (B+i) := by
  obtain ⟨B,hB,L,hL,S,c,h⟩ := seven_dense_intervals (r+1) (A+2*r)
  by_contra! fail
  have miss (j : ℕ) : ∃ i < r, ¬ IsSumCubes 7 (B+j+i) := fail (B+j) (by omega)
  choose f hf bad using miss
  let T := Finset.Ico B (B+L)
  have sub : S ⊆ T := fun n hn => Finset.mem_Ico.mpr ⟨(h n hn).1,(h n hn).2.1⟩
  have le : (Finset.range (L-r)).card ≤ (Finset.range r ×ˢ (T \ S)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (f j,B+j+f j))
    · intro j hj
      have := Finset.mem_range.mp hj
      have lt := hf j
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr lt,
        Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp; omega,by dsimp; omega⟩,
          fun hn => bad j (h _ hn).2.2⟩⟩
    · intro i _ j _ eq
      simp only [Prod.mk.injEq] at eq
      omega
  rw [Finset.card_range, Finset.card_product, Finset.card_range,
    Finset.card_sdiff_of_subset sub, show T.card = L by simp [T]] at le
  have pow : r < 2^r := Nat.lt_pow_self (by decide)
  have bound := (Nat.mul_le_mul_right (L-S.card)
    (show 2*r ≤ 2^(r+1) by rw [pow_succ]; omega)).trans c
  rw [mul_assoc] at bound
  omega

end ClassicalNumberTheory
