module

public import ClassicalNumberTheory.SevenCubesClusters

/-!
# Density one for sums of seven nonnegative cubes

First grow the divisor cover until the sieve can skip an additional m primes.
Reserve a narrow cluster of that size, then keep extending the cover without
using any reserved prime. This lets the same cluster serve every large endpoint.
-/

@[expose] public section

namespace ClassicalNumberTheory
namespace SevenCover

private theorem growth (n : ℕ) (h : 12 ≤ n) : Yk (n+2) ≤ 5*Yk n := by
  unfold Yk
  rw [show n+2-1 = n-1+2 by omega, pow_add]
  have := Nat.mul_le_mul_right (2^(n-1)) (show 4*(3*(n+2)+4) ≤ 5*(3*n+4) by omega)
  nlinarith only [this]

private theorem mono {i j : ℕ} (h : i ≤ j) : Yk i ≤ Yk j := by
  unfold Yk
  gcongr

private structure Ready (l w : List ℕ) (y m : ℕ) : Prop where
  primes : (l++w).all classB = true
  distinct : (l++w).Nodup
  cover : Cov w.prod y
  size : 12 ≤ (l++w).length
  room : 83*Yk ((l++w).length+m) ≤ y

private theorem extend {l w : List ℕ} {y m : ℕ} (h : Ready l w y m) :
    ∃ q ≥ 5, Ready l (q::w) (q*y) (m+1) := by
  let F := (l++w).toFinset
  have card : F.card = (l++w).length := List.toFinset_card_of_nodup h.distinct
  have size := h.size
  have primes (p : ℕ) (hp : p ∈ F) : ClassPrime p :=
    (classB_iff p).mp (List.all_eq_true.mp h.primes p (List.mem_toFinset.mp hp))
  obtain ⟨q,hq,fresh,le⟩ := exists_classPrime_le_Yk F primes (by omega)
  rw [card] at le
  have q5 : 5 ≤ q := by have := hq.2; omega
  have free : q ∉ l++w := fun a => fresh (List.mem_toFinset.mpr a)
  have bound := (Nat.mul_le_mul_left 83 (le.trans (mono (Nat.le_add_right _ m)))).trans h.room
  refine ⟨q,q5,?_,?_,?_,?_,?_⟩
  · have hp := h.primes
    simp only [List.all_append, Bool.and_eq_true] at hp
    simp [hp.1,hp.2,(classB_iff q).mpr hq]
  · have nd := h.distinct
    simp only [List.nodup_append, List.mem_append, not_or] at nd free
    exact List.nodup_append.mpr ⟨nd.1,List.nodup_cons.mpr ⟨free.2,nd.2.1⟩,
      fun a ha b hb eq => by
        rcases List.mem_cons.mp hb with rfl|hb
        · exact free.1 (eq ▸ ha)
        exact nd.2.2 a ha b hb eq⟩
  · exact h.cover.double hq.1.pos bound
  · simp only [List.length_append,List.length_cons] at size ⊢
    omega
  · rw [show (l++q::w).length+(m+1) = (l++w).length+m+2 by
          simp only [List.length_append,List.length_cons]; omega]
    have g := growth ((l++w).length+m) (by omega)
    exact (Nat.mul_le_mul_left 83 g).trans (by
      rw [mul_left_comm]; exact Nat.mul_le_mul q5 h.room)

private theorem prepare (m : ℕ) : ∃ w y, Ready [] w y m := by
  induction m with
  | zero =>
    exact ⟨basePrimes ++ dblPrimes,fillY,fillPrimes_class,fillPrimes_nodup,
      cov_fill,by decide,by decide +kernel⟩
  | succ m ih =>
    obtain ⟨w,y,h⟩ := ih
    obtain ⟨q,_,next⟩ := extend h
    exact ⟨q::w,q*y,next⟩

private theorem supply {l w : List ℕ} {y m : ℕ} (h : Ready l w y m) (x : ℕ) (hx : 83 ≤ x) :
    ∃ Q, ClassProd (l.prod*Q) ∧ x < Q ∧ 20*Q ≤ 23*x := by
  have grow (s : ℕ) : ∃ w' y' m', Ready l w' y' m' ∧ 5^s*y ≤ y' := by
    induction s with
    | zero => exact ⟨w,y,m,h,by simp⟩
    | succ s ih =>
      obtain ⟨v,z,n,state,le⟩ := ih
      obtain ⟨q,gt,next⟩ := extend state
      exact ⟨q::v,q*z,n+1,next,by rw [pow_succ',mul_assoc]; exact Nat.mul_le_mul gt le⟩
  obtain ⟨v,z,n,state,le⟩ := grow x
  have pos : 0 < y := by have := h.room; unfold Yk at this; omega
  have upper := (Nat.lt_pow_self (by decide : 1 < 5) (n := x)).le
  obtain ⟨Q,d,a,b⟩ := state.cover x hx
    (upper.trans ((Nat.le_mul_of_pos_right _ pos).trans le))
  have prod := classProd_of_list _ state.primes state.distinct
  rw [List.prod_append] at prod
  exact ⟨Q,prod.of_dvd (Nat.mul_dvd_mul_left _ d),a,b⟩

/-- A fixed cluster of m primes can be reserved at every scale. -/
theorem reserve (m : ℕ) :
    ∃ k > 0, ∃ l : List ℕ, l.length = m ∧
      (∀ p ∈ l, 59*k ≤ 5*p ∧ p ≤ 12*k) ∧
      ∀ x ≥ 83, ∃ Q, ClassProd (l.prod*Q) ∧ x < Q ∧ 20*Q ≤ 23*x := by
  obtain ⟨w,y,h⟩ := prepare m
  obtain ⟨k,hk,l,len,nd,_,bounds⟩ := ClassCluster.narrow m w.prod
  have hw : w.all classB = true := h.primes
  have hl : l.all classB = true :=
    List.all_eq_true.mpr fun p hp => (classB_iff p).mpr (bounds p hp).1
  have pos := (classProd_of_list w hw h.distinct).pos
  have state : Ready l w y 0 := by
    refine ⟨by simp [hl,hw],List.nodup_append.mpr ⟨nd,h.distinct,?_⟩,h.cover,?_,?_⟩
    · intro a ha b hb eq
      have := Nat.le_of_dvd pos (List.dvd_prod hb)
      have := (bounds a ha).2.1
      omega
    · have s := h.size
      simp only [List.length_append,List.length_nil] at s ⊢
      omega
    · have r := h.room
      simpa [len, Nat.add_comm] using r
  refine ⟨k,by omega,l,len,?_,supply state⟩
  intro p hp
  have := (bounds p hp).2
  constructor <;> omega

private theorem window {x k Q P N p : ℕ} (hk : 0 < k) (hx : 83 ≤ x)
    (hp : P ≤ x) (gt : x < Q) (size : 20*Q ≤ 23*x)
    (low : 2400*(k*x)^3 ≤ N) (high : N < 2400*(k*Q)^3)
    (pl : 59*k ≤ 5*p) (pu : p ≤ 12*k) :
    27*(p*Q)^3 + 81*(p*Q) + 36*(k*(6*Q))^3 ≤ 36*(N-6*(P*Q)) ∧
      2*N ≤ 3*(p*Q)^3 := by
  have a := Nat.mul_le_mul_right Q pl
  have b := Nat.mul_le_mul_right Q pu
  have c := Nat.mul_le_mul_left k size
  rw [mul_left_comm k 20, mul_left_comm k 23] at c
  simp only [mul_assoc] at a b
  have d := Nat.pow_le_pow_left a 3
  have e := Nat.pow_le_pow_left b 3
  have f := Nat.pow_le_pow_left c 3
  rw [mul_pow 59,mul_pow 5] at d
  rw [mul_pow 12] at e
  rw [mul_pow 20,mul_pow 23] at f
  have q := Nat.le_mul_of_pos_left Q hk
  have z := Nat.le_mul_of_pos_left x hk
  have t : P*Q ≤ (k*x)*(2*(k*x)) := Nat.mul_le_mul (hp.trans z) (by omega)
  rw [show k*x*(2*(k*x)) = 2*(k*x)^2 by ring] at t
  have u := Nat.mul_le_mul_right ((k*x)^2) (show 83 ≤ k*x by omega)
  rw [← pow_succ'] at u
  change 83*(k*x)^2 ≤ (k*x)^3 at u
  have v : k*x ≤ (k*x)^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [show k*(6*Q) = 6*(k*Q) by ring, mul_pow 6]
  constructor <;> omega

/-- The cube of the terminal block length is at most a fixed multiple
of the endpoint. The constant depends only on the requested precision. -/
theorem terminal_width (r : ℕ) : ∃ T K : ℕ, ∀ N ≥ T,
    ∃ B < N, (N-B)^3 ≤ K*N ∧ ∃ S : Finset ℕ, 2^r*(N-B-S.card) ≤ N-B ∧
      ∀ n ∈ S, B ≤ n ∧ n < N ∧ IsSumCubes 7 n := by
  obtain ⟨k,hk,l,len,bounds,fill⟩ := reserve (8*r)
  let D := 2400*k^3
  have dp : 0 < D := by unfold D; positivity
  refine ⟨(83+l.prod)^3*D,(12*l.prod)^3,?_⟩
  intro N hN
  have large := (Nat.le_div_iff_mul_le dp).mpr hN
  obtain ⟨i,lo,hi⟩ := exists_cube_bracket (D := N/D)
    (le_trans (by positivity : 0 < (83+l.prod)^3) large)
  let x := i+1
  have hx : 83+l.prod ≤ x := by
    by_contra! h
    have := Nat.pow_le_pow_left (show i+2 ≤ 83+l.prod by unfold x at h; omega) 3
    omega
  obtain ⟨Q,hq,gt,size⟩ := fill x (by omega)
  have low : 2400*(k*x)^3 ≤ N := by
    rw [mul_pow, ← mul_assoc, mul_comm]
    exact (Nat.le_div_iff_mul_le dp).mp lo
  have high : N < 2400*(k*Q)^3 := by
    rw [mul_pow, ← mul_assoc, mul_comm]
    exact (Nat.div_lt_iff_lt_mul dp).mp
      (hi.trans_le (Nat.pow_le_pow_left (show i+2 ≤ Q by unfold x at gt; omega) 3))
  have room : 6*(l.prod*Q) ≤ N := by
    have z := Nat.le_mul_of_pos_left x hk
    have t := Nat.mul_le_mul (show l.prod ≤ k*x by omega) (show Q ≤ 2*(k*x) by omega)
    rw [show k*x*(2*(k*x)) = 2*(k*x)^2 by ring] at t
    have := Nat.pow_le_pow_right (show 0 < k*x by omega) (show 2 ≤ 3 by decide)
    omega
  let B := N-6*(l.prod*Q)
  have eq : B+6*(l.prod*Q) = N := Nat.sub_add_cancel room
  have pos := hq.pos
  have w (p : ℕ) (hp : p ∈ l) :
      27*(p*Q)^3 + 81*(p*Q) + 36*(k*(6*Q))^3 ≤ 36*B ∧
        2*(B+6*(l.prod*Q)) ≤ 3*(p*Q)^3 := by
    rw [eq]
    exact window hk (by omega : 83 ≤ x) (by omega : l.prod ≤ x) gt size low high
      (bounds p hp).1 (bounds p hp).2
  obtain ⟨S,c,h⟩ := ManyModuli.count_halving l k B r hq (by omega) len.ge
    (fun p hp => (bounds p hp).2) w
  rw [eq] at h
  have width : (6*(l.prod*Q))^3 ≤ (12*l.prod)^3*N := by
    have u := Nat.mul_le_mul_left (6*l.prod) (show Q ≤ 2*x by omega)
    have v := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left x hk) 3
    calc
      _ ≤ (12*l.prod*x)^3 := Nat.pow_le_pow_left (by linarith only [u]) 3
      _ ≤ _ := by rw [mul_pow (12*l.prod)]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨B,by omega,?_,S,?_,h⟩ <;> rw [show N-B = 6*(l.prod*Q) by omega]
  · exact width
  · exact c

/-- At every sufficiently large endpoint, a nonempty terminal block has
exception fraction at most 1/2^r. -/
theorem terminal (r : ℕ) : ∃ T, ∀ N ≥ T,
    ∃ B < N, ∃ S : Finset ℕ, 2^r*(N-B-S.card) ≤ N-B ∧
      ∀ n ∈ S, B ≤ n ∧ n < N ∧ IsSumCubes 7 n := by
  obtain ⟨T,_,blocks⟩ := terminal_width r
  refine ⟨T,?_⟩
  intro N hn
  obtain ⟨B,lt,_,rest⟩ := blocks N hn
  exact ⟨B,lt,rest⟩

end SevenCover

open scoped Classical in
/-- The exceptions below N, counted without multiplicity. -/
noncomputable def sevenMissing (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => ¬ IsSumCubes 7 n

theorem mem_sevenMissing {n N : ℕ} :
    n ∈ sevenMissing N ↔ n < N ∧ ¬ IsSumCubes 7 n := by
  classical
  simp [sevenMissing]

/-- Peeling off terminal blocks costs one fixed additive error for the
initial segment, independent of how many blocks are needed. -/
theorem seven_missing_bound (r : ℕ) :
    ∃ C, ∀ N : ℕ, 2^r*(sevenMissing N).card ≤ N+C := by
  obtain ⟨T,blocks⟩ := SevenCover.terminal r
  refine ⟨2^r*T,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases small : N < T
    · have le : (sevenMissing N).card ≤ N := by
        simpa [sevenMissing] using (Finset.card_le_card (show sevenMissing N ⊆ Finset.range N
          from fun n hn => Finset.mem_range.mpr (mem_sevenMissing.mp hn).1))
      exact (Nat.mul_le_mul_left _ (le.trans small.le)).trans (Nat.le_add_left _ _)
    obtain ⟨B,lt,S,c,h⟩ := blocks N (by omega)
    let R := Finset.Ico B N
    have sub : S ⊆ R := fun n hn => Finset.mem_Ico.mpr ⟨(h n hn).1,(h n hn).2.1⟩
    have cover : sevenMissing N ⊆ sevenMissing B ∪ (R \ S) := by
      intro n hn
      obtain ⟨le,miss⟩ := mem_sevenMissing.mp hn
      by_cases low : n < B
      · exact Finset.mem_union.mpr (.inl (mem_sevenMissing.mpr ⟨low,miss⟩))
      exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega,le⟩,fun a => miss (h n a).2.2⟩))
    have le := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset sub, show R.card = N-B by simp [R]] at le
    apply (Nat.mul_le_mul_left (2^r) le).trans
    rw [Nat.mul_add]
    have := ih B lt
    omega

/-- Natural density one, expressed with integer inequalities. For every
positive denominator d, eventually fewer than N/d integers below N fail. -/
theorem seven_density_one (d : ℕ) :
    ∃ T, ∀ N ≥ T, d*(sevenMissing N).card < N := by
  obtain ⟨C,h⟩ := seven_missing_bound (d+1)
  refine ⟨C+1,?_⟩
  intro N hn
  have pow : d < 2^d := Nat.lt_pow_self (by decide)
  have le := (Nat.mul_le_mul_right (sevenMissing N).card
    (show 2*d ≤ 2^(d+1) by rw [pow_succ]; omega)).trans (h N)
  rw [mul_assoc] at le
  omega

/-- The same relative error bound holds in every interval [B,B+L)
with B at most a fixed multiple of L, uniformly for all sufficiently large L. -/
theorem seven_interval_density_one (d a : ℕ) :
    ∃ T, ∀ L ≥ T, ∀ B ≤ a*L, ∀ E : Finset ℕ,
      (∀ n ∈ E, B ≤ n ∧ n < B+L ∧ ¬ IsSumCubes 7 n) → d*E.card < L := by
  obtain ⟨T,h⟩ := seven_density_one ((a+1)*d)
  refine ⟨T,?_⟩
  intro L hl B hb E he
  have sub : E ⊆ sevenMissing (B+L) := fun n hn => mem_sevenMissing.mpr (he n hn).2
  have le := (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans_lt (h (B+L) (by omega))
  rw [mul_assoc] at le
  exact lt_of_mul_lt_mul_left (le.trans_le (by rw [Nat.succ_mul]; omega) :
    (a+1)*(d*E.card) < (a+1)*L) (Nat.zero_le _)

end ClassicalNumberTheory
