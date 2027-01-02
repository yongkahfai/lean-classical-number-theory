module

public import ClassicalNumberTheory.SevenCubesFourModuli

/-!
# A large-prefix lower bound using 54 simultaneous moduli

For pairwise coprime factors, CRT injects the simultaneous misses into
the product of the individual sets of misses. A finite list of class
primes is reserved in the fill construction. Its product is large, so
a terminal block argument applies only beyond an explicit threshold.
-/

@[expose] public section

namespace ClassicalNumberTheory
namespace ManyModuli

def factors : List ℕ :=
  [41039, 41051, 41057, 41081, 41117, 41141, 41177, 41183, 41189, 41201, 41213, 41231, 41243,
  41333, 41351, 41357, 41381, 41387, 41399, 41411, 41453, 41507, 41513, 41519, 41543, 41549,
  41579, 41597, 41603, 41609, 41621, 41627, 41651, 41669, 41681, 41687, 41729, 41759, 41771,
  41777, 41801, 41813, 41843, 41849, 41879, 41897, 41903, 41927, 41957, 41969, 41981, 41999,
  42017, 42023]

def P : ℕ := factors.prod

private def extra : List ℕ :=
  [311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521,
  557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797,
  809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019,
  1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1217, 1223, 1229,
  1259, 1277, 1283, 1289, 1301, 1307, 1319, 1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451,
  1481, 1487, 1493, 1499, 1511, 1523, 1553, 1559, 1571, 1583]
private def V := P * fillV
private def W := extra.prod * fillW
private def Y := extra.prod * fillY

private theorem start : FillState V (P*W) Y ∧ Cov W Y := by
  have cov : Cov W Y := Cov.doubles extra cov_fill (by decide +kernel)
  have prod : ClassProd (P*W) := by
    let l := factors ++ extra ++ basePrimes ++ dblPrimes
    have h := classProd_of_list l (by decide +kernel) (by decide +kernel)
    simpa only [l, List.prod_append, P, W, fillW, mul_assoc] using h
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

/-- The quotient j misses all candidate windows. -/
def misses (l : List ℕ) (k j : ℕ) : Prop := ∀ p ∈ l, k ≤ j % p

instance (l : List ℕ) (k j : ℕ) : Decidable (misses l k j) := by
  unfold misses
  infer_instance

def bad (l : List ℕ) (k : ℕ) := (Finset.range l.prod).filter (misses l k)

/-- CRT counting for an arbitrary list with squarefree class product.
Individual factors need not be prime. -/
theorem count_bad (l : List ℕ) (k : ℕ) (hc : ClassProd l.prod) :
    (bad l k).card ≤ (l.map fun p => p-k).prod := by
  induction l with
  | nil =>
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  | cons p l ih =>
    rw [List.prod_cons] at hc
    have hp : 0 < p := Nat.pos_of_mul_pos_right hc.pos
    have cop : p.Coprime l.prod := by
      have h := hc.coprime_div (dvd_mul_right p l.prod)
      rwa [Nat.mul_div_cancel_left _ hp] at h
    have tail := ih (hc.of_dvd (dvd_mul_left l.prod p))
    let f (j : ℕ) := (j%p-k, j%l.prod)
    have sub (j : ℕ) (hj : j ∈ bad (p::l) k) :
        j < p*l.prod ∧ k ≤ j%p ∧ misses l k j := by
      simpa only [bad, Finset.mem_filter, Finset.mem_range, List.prod_cons,
        misses, List.forall_mem_cons] using hj
    have inj : (bad (p::l) k).card ≤ ((Finset.range (p-k)) ×ˢ bad l k).card := by
      apply Finset.card_le_card_of_injOn f
      · intro j hj
        obtain ⟨_,low,h⟩ := sub j hj
        have ht := (hc.of_dvd (dvd_mul_left l.prod p)).pos
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j ht), ?_⟩⟩
        · change j%p-k < p-k
          have := Nat.mod_lt j hp
          omega
        · intro q hq
          change k ≤ j%l.prod%q
          rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq)]
          exact h q hq
      · intro a ha b hb eq
        obtain ⟨al,ak,_⟩ := sub a ha
        obtain ⟨bl,bk,_⟩ := sub b hb
        simp only [f, Prod.mk.injEq] at eq
        have h : a ≡ b [MOD p] := by
          unfold Nat.ModEq
          omega
        exact ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h,eq.2⟩).eq_of_lt_of_lt al bl
    rw [Finset.card_product, Finset.card_range] at inj
    exact inj.trans (Nat.mul_le_mul_left (p-k) tail)

def indices (l : List ℕ) (k Q : ℕ) :=
  (Finset.range (6*(l.prod*Q))).filter fun t => ¬ misses l k (t/(6*Q))

/-- Bound the uncovered part of a full period by a product of residue counts. -/
theorem count_period (l : List ℕ) (k : ℕ) {Q : ℕ}
    (hq : ClassProd (l.prod*Q)) (pos : 0 < Q) :
    6*(l.prod*Q) ≤ (indices l k Q).card + 6*Q*(l.map fun p => p-k).prod := by
  let A := (Finset.range (6*(l.prod*Q))).filter fun t => misses l k (t/(6*Q))
  have le : A.card ≤ ((Finset.range (6*Q)) ×ˢ bad l k).card := by
    apply Finset.card_le_card_of_injOn (fun t => (t%(6*Q), t/(6*Q)))
    · intro t ht
      obtain ⟨lt,h⟩ := Finset.mem_filter.mp (show t ∈ A from ht)
      have bound := Finset.mem_range.mp lt
      have lim : t/(6*Q) < l.prod := (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*Q)).mpr
        (by rwa [show l.prod*(6*Q) = 6*(l.prod*Q) by ring])
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lim,h⟩⟩
    · intro a _ b _ eq
      simp only [Prod.mk.injEq] at eq
      exact (Nat.mod_add_div a (6*Q)).symm.trans (by rw [eq.1, eq.2, Nat.mod_add_div])
  rw [Finset.card_product, Finset.card_range] at le
  have h := count_bad l k (hq.of_dvd (dvd_mul_right l.prod Q))
  have bound := le.trans (Nat.mul_le_mul_left (6*Q) h)
  have sum := Finset.card_filter_add_card_filter_not (s := Finset.range (6*(l.prod*Q)))
    (fun t => misses l k (t/(6*Q)))
  rw [Finset.card_range] at sum
  change A.card + (indices l k Q).card = _ at sum
  omega

/-- A Watson window for each factor converts the period estimate to distinct sums. -/
theorem count_window (l : List ℕ) (k B : ℕ) {Q : ℕ}
    (hq : ClassProd (l.prod*Q)) (pos : 0 < Q)
    (window : ∀ p ∈ l, 27*(p*Q)^3 + 81*(p*Q) + 36*(k*(6*Q))^3 ≤ 36*B ∧
      2*(B+6*(l.prod*Q)) ≤ 3*(p*Q)^3) :
    ∃ S : Finset ℕ, 6*(l.prod*Q) ≤ S.card + 6*Q*(l.map fun p => p-k).prod ∧
      ∀ n ∈ S, B ≤ n ∧ n < B+6*(l.prod*Q) ∧ IsSumCubes 7 n := by
  refine ⟨(indices l k Q).image (sevenBlockTarget B (l.prod*Q)), ?_, ?_⟩
  · have inj : Set.InjOn (sevenBlockTarget B (l.prod*Q)) ↑(indices l k Q) := by
      intro a ha b hb eq
      exact FourModuli.inject hq (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) eq
    rw [Finset.card_image_iff.mpr inj]
    exact count_period l k hq pos
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    have h := (Finset.mem_filter.mp ht).2
    unfold misses at h
    push Not at h
    obtain ⟨p,hp,small⟩ := h
    exact FourModuli.represent_of_hit hq pos (List.dvd_prod hp) small
      (window p hp).1 (window p hp).2

/-- A common upper bound a/b on the missed fraction gives geometric decay. -/
theorem geometric (l : List ℕ) (k a b : ℕ)
    (ratio : ∀ p ∈ l, b*(p-k) ≤ a*p) :
    b^l.length*(l.map fun p => p-k).prod ≤ a^l.length*l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.forall_mem_cons] at ratio
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    convert Nat.mul_le_mul ratio.1 (ih ratio.2) using 1 <;> ring

theorem count_geometric (l : List ℕ) (k B a b : ℕ) {Q : ℕ}
    (hq : ClassProd (l.prod*Q)) (pos : 0 < Q)
    (ratio : ∀ p ∈ l, b*(p-k) ≤ a*p)
    (window : ∀ p ∈ l, 27*(p*Q)^3 + 81*(p*Q) + 36*(k*(6*Q))^3 ≤ 36*B ∧
      2*(B+6*(l.prod*Q)) ≤ 3*(p*Q)^3) :
    ∃ S : Finset ℕ, b^l.length*(6*(l.prod*Q)) ≤
      b^l.length*S.card + a^l.length*(6*(l.prod*Q)) ∧
      ∀ n ∈ S, B ≤ n ∧ n < B+6*(l.prod*Q) ∧ IsSumCubes 7 n := by
  obtain ⟨S,c,h⟩ := count_window l k B hq pos window
  refine ⟨S, (Nat.mul_le_mul_left _ c).trans ?_, h⟩
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  convert Nat.mul_le_mul_left (6*Q) (geometric l k a b ratio) using 1 <;> ring

/-- Each group of eight factors halves the error if every window covers at
least one twelfth of the residues. No existence of such a family is assumed
outside the given block. -/
theorem count_halving (l : List ℕ) (k B r : ℕ) {Q : ℕ}
    (hq : ClassProd (l.prod*Q)) (pos : 0 < Q)
    (length : 8*r ≤ l.length) (size : ∀ p ∈ l, p ≤ 12*k)
    (window : ∀ p ∈ l, 27*(p*Q)^3 + 81*(p*Q) + 36*(k*(6*Q))^3 ≤ 36*B ∧
      2*(B+6*(l.prod*Q)) ≤ 3*(p*Q)^3) :
    ∃ S : Finset ℕ, 2^r*(6*(l.prod*Q) - S.card) ≤ 6*(l.prod*Q) ∧
      ∀ n ∈ S, B ≤ n ∧ n < B+6*(l.prod*Q) ∧ IsSumCubes 7 n := by
  have ratio : ∀ p ∈ l, 12*(p-k) ≤ 11*p := by
    intro p hp
    have := size p hp
    omega
  obtain ⟨S,c,h⟩ := count_geometric l k B 11 12 hq pos ratio window
  have decay : 2^r*11^l.length ≤ 12^l.length := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le length
    rw [hd, pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) r)
      (Nat.pow_le_pow_left (by decide) d)
  let L := 6*(l.prod*Q)
  have err : 12^l.length*(L-S.card) ≤ 11^l.length*L := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact c)
  refine ⟨S, ?_, h⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 12^l.length by positivity)
  calc
    _ = 2^r*(12^l.length*(L-S.card)) := by unfold L; ring
    _ ≤ 2^r*(11^l.length*L) := Nat.mul_le_mul_left _ err
    _ ≤ 12^l.length*L := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ decay

def roots (Q : ℕ) := indices factors 3693 Q

private theorem error_bound (Q : ℕ) :
    1000*(6*Q*(factors.map fun p => p-3693).prod) ≤ 7*(6*(P*Q)) := by
  have frac : 1000*(factors.map fun p => p-3693).prod ≤ 7*P := by decide +kernel
  convert Nat.mul_le_mul_left (6*Q) frac using 1 <;> ring

theorem count {Q : ℕ} (hq : ClassProd (P*Q)) (pos : 0 < Q) :
    993*(6*(P*Q)) ≤ 1000*(roots Q).card := by
  have h : 6*(P*Q) ≤ (roots Q).card + 6*Q*(factors.map fun p => p-3693).prod :=
    count_period factors 3693 hq pos
  have := error_bound Q
  omega

private theorem window {B Q x : ℕ}
    (hx : (10^119) ≤ x) (size : 20*Q ≤ 23*x)
    (low : 3*(41039*x)^3 ≤ 2*(B+6*(P*Q))) (high : 2*(B+6*(P*Q)) ≤ 3*(41039*Q)^3) :
    ∀ p ∈ factors, 27*(p*Q)^3 + 81*(p*Q) + 36*(3693*(6*Q))^3 ≤ 36*B ∧
      2*(B+6*(P*Q)) ≤ 3*(p*Q)^3 := by
  intro p hp
  have bounds : ∀ p ∈ factors, 41039 ≤ p ∧ p ≤ 42023 := by decide +kernel
  obtain ⟨pl,pu⟩ := bounds p hp
  have lp : 41039*Q ≤ p*Q := Nat.mul_le_mul_right Q pl
  have up : p*Q ≤ 42023*Q := Nat.mul_le_mul_right Q pu
  constructor
  · have h2 := Nat.pow_le_pow_left size 3
    have h3 := Nat.pow_le_pow_left up 3
    have h4 : (10^119)^2*x ≤ x^3 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx 2)
    rw [mul_pow 41039] at low
    rw [mul_pow 42023] at h3
    simp only [mul_pow] at h2 h3 ⊢
    have cap := Nat.mul_le_mul_right Q (show P ≤ 3*10^249 by decide +kernel)
    omega
  · exact high.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left lp 3))

theorem block (N : ℕ) (large : 2*10^371 < N) :
    ∃ B < N, 1324*(N-B) ≤ N + 2*10^375 ∧ ∃ S : Finset ℕ, 993*(N-B) ≤ 1000*S.card ∧
      ∀ n ∈ S, B ≤ n ∧ n < N ∧ IsSumCubes 7 n := by
  obtain ⟨i, hl, hu⟩ := exists_cube_bracket (D := 2*N/(3*41039^3)) (by omega)
  let x := i+1
  change x^3 ≤ 2*N/(3*41039^3) at hl
  change 2*N/(3*41039^3) < (x+1)^3 at hu
  have hx : (10^119) ≤ x := by
    by_contra! h
    have := Nat.pow_le_pow_left (show x+1 ≤ (10^119) by omega) 3
    omega
  obtain ⟨Q, hq, gt, size⟩ := fill x (by omega)
  have pos : 0 < Q := by omega
  have room : 6*(P*Q) ≤ N := by
    have h : (10^119)^2*x ≤ x^3 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx 2)
    have cap := Nat.mul_le_mul_right Q (show P ≤ 3*10^249 by decide +kernel)
    omega
  let B := N-6*(P*Q)
  have top : B+6*(P*Q) = N := Nat.sub_add_cancel room
  have pq := hq.pos
  have width : 1324*(N-B) ≤ N + 2*10^375 := by
    have cap := Nat.mul_le_mul_right Q (show P ≤ 3*10^249 by decide +kernel)
    by_cases h : x ≤ 10^121
    · omega
    have big : (10^121)^2*x ≤ x^3 := by
      simpa only [pow_succ] using Nat.mul_le_mul_right x
        (Nat.pow_le_pow_left (show 10^121 ≤ x by omega) 2)
    omega
  have h := Nat.pow_le_pow_left (show x+1 ≤ Q by omega) 3
  rw [← top] at hl hu
  have w := window (B := B) hx size (by rw [mul_pow]; omega) (by rw [mul_pow]; omega)
  obtain ⟨S,c,hits⟩ := count_window factors 3693 B hq pos w
  change 6*(P*Q) ≤ S.card + _ at c
  change ∀ n ∈ S, B ≤ n ∧ n < B+6*(P*Q) ∧ IsSumCubes 7 n at hits
  rw [top] at hits
  have := error_bound Q
  exact ⟨B, by omega, width, S, by omega, hits⟩

end ManyModuli

/-- Peel off terminal blocks until the four-modulus bound covers the remainder.
The prefix error is independent of N. -/
theorem seven_prefix_count_many (N : ℕ) :
    ∃ S : Finset ℕ, 993*N ≤ 1000*S.card + 683*2*10^371 ∧
      ∀ n ∈ S, n < N ∧ IsSumCubes 7 n := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases small : N ≤ 2*10^371
    · obtain ⟨S, h, hits⟩ := seven_prefix_count_31 N
      exact ⟨S, by omega, hits⟩
    obtain ⟨B,lt,_,T,ct,ht⟩ := ManyModuli.block N (by omega)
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

/-- At least 99 percent of all integers in [0,N) are seven-cube sums
once N reaches the indicated threshold. -/
theorem seven_prefix_count_99 (N : ℕ) (hn : 456*10^371 ≤ N) :
    ∃ S : Finset ℕ, 99*N ≤ 100*S.card ∧ ∀ n ∈ S, n < N ∧ IsSumCubes 7 n := by
  obtain ⟨S, count, hits⟩ := seven_prefix_count_many N
  exact ⟨S, by omega, hits⟩

/-- The count also holds locally on every sufficiently large dyadic interval.
A block crossing the left endpoint costs at most one block of coverage. -/
theorem seven_dyadic_count_99 (N : ℕ) (hn : 10^375 ≤ N) :
    ∃ S : Finset ℕ, 99*N ≤ 100*S.card ∧
      ∀ n ∈ S, N ≤ n ∧ n < 2*N ∧ IsSumCubes 7 n := by
  suffices localBound : ∀ M ≤ 2*N, ∃ S : Finset ℕ,
      993*M ≤ 1000*S.card + 996*N ∧ ∀ n ∈ S, N ≤ n ∧ n < M ∧ IsSumCubes 7 n by
    obtain ⟨S, count, hits⟩ := localBound (2*N) le_rfl
    exact ⟨S, by omega, hits⟩
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro upper
    by_cases short : 993*M ≤ 996*N
    · exact ⟨∅, by omega, by simp⟩
    obtain ⟨B,lt,width,T,ct,ht⟩ := ManyModuli.block M (by omega)
    have start : N ≤ B := by omega
    obtain ⟨S,cs,hs⟩ := ih B lt (by omega)
    have dis : Disjoint S T :=
      Finset.disjoint_left.mpr fun n a b => (not_lt.mpr (ht n b).1) (hs n a).2.1
    refine ⟨S ∪ T, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis]
      omega
    · intro n h
      rcases Finset.mem_union.mp h with a|b
      · exact ⟨(hs n a).1, (hs n a).2.1.trans lt, (hs n a).2.2⟩
      exact ⟨start.trans (ht n b).1, (ht n b).2⟩

end ClassicalNumberTheory
