module

public import ClassicalNumberTheory.SevenCubesAsymptotic

/-!
# Seven cubes in short intervals

Stop peeling off terminal blocks when the next block would cross the left
endpoint. Only this last piece or the fixed initial segment contributes to
the error beyond the prescribed fraction.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- Uniform cube-root error for every interval [B,N). The constant is
independent of both endpoints. -/
theorem seven_short_error (r : ℕ) :
    ∃ K : ℕ, ∀ B N : ℕ, ∀ E : Finset ℕ,
      (∀ n ∈ E, B ≤ n ∧ n < N ∧ ¬ IsSumCubes 7 n) →
      (2^r*E.card - (N-B))^3 ≤ K*N := by
  obtain ⟨T,W,blocks⟩ := SevenCover.terminal_width r
  let K := (2^r)^3*(T^2+W)
  refine ⟨K,?_⟩
  intro B N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro E he
    have crude (h : (N-B)^3 ≤ (T^2+W)*N) :
        (2^r*E.card - (N-B))^3 ≤ K*N := by
      have sub : E ⊆ Finset.Ico B N :=
        fun n hn => Finset.mem_Ico.mpr ⟨(he n hn).1,(he n hn).2.1⟩
      have le := Finset.card_le_card sub
      rw [Nat.card_Ico] at le
      calc
        _ ≤ (2^r*(N-B))^3 :=
          Nat.pow_le_pow_left ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ le)) 3
        _ ≤ K*N := by
          rw [mul_pow, show K*N = (2^r)^3*((T^2+W)*N) by unfold K; ring]
          exact Nat.mul_le_mul_left _ h
    by_cases small : N < T
    · apply crude
      calc
        _ ≤ N^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) 3
        _ = N^2*N := pow_succ N 2
        _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left small.le 2).trans
          (Nat.le_add_right _ _))
    obtain ⟨A,lt,width,S,count,hits⟩ := blocks N (by omega)
    by_cases cross : A < B
    · exact crude ((Nat.pow_le_pow_left (by omega : N-B ≤ N-A) 3).trans
        (width.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
    let F := E.filter fun n => n < A
    have left := ih A lt F (by
      intro n hn
      obtain ⟨e,a⟩ := Finset.mem_filter.mp hn
      exact ⟨(he n e).1,a,(he n e).2.2⟩)
    let R := Finset.Ico A N
    have sub : S ⊆ R := fun n hn =>
      Finset.mem_Ico.mpr ⟨(hits n hn).1,(hits n hn).2.1⟩
    have cover : E ⊆ F ∪ (R \ S) := by
      intro n hn
      by_cases low : n < A
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hn,low⟩))
      exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega,(he n hn).2.1⟩,fun a => (he n hn).2.2 (hits n a).2.2⟩))
    have le := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset sub, show R.card = N-A by simp [R]] at le
    have add := Nat.mul_le_mul_left (2^r) le
    rw [Nat.mul_add] at add
    exact (Nat.pow_le_pow_left (by omega : 2^r*E.card-(N-B) ≤ 2^r*F.card-(A-B)) 3).trans
      (left.trans (Nat.mul_le_mul_left K lt.le))

/-- For any denominator d, every interval whose length is at least a
sufficiently large constant times the cube root of its endpoint has fewer
than one exception per d integers. -/
theorem seven_short_density (d : ℕ) :
    ∃ C > 0, ∀ B L : ℕ, 0 < L → C*(B+L) ≤ L^3 → ∀ E : Finset ℕ,
      (∀ n ∈ E, B ≤ n ∧ n < B+L ∧ ¬ IsSumCubes 7 n) → d*E.card < L := by
  obtain ⟨K,h⟩ := seven_short_error (d+1)
  refine ⟨K+1,by omega,?_⟩
  intro B L pos size E he
  have err := h B (B+L) E he
  rw [Nat.add_sub_cancel_left] at err
  rw [Nat.succ_mul] at size
  by_contra! big
  have pow : d < 2^d := Nat.lt_pow_self (by decide)
  have le := Nat.mul_le_mul_right E.card (show 2*d ≤ 2^(d+1) by rw [pow_succ]; omega)
  rw [mul_assoc] at le
  have := Nat.pow_le_pow_left (by omega : L ≤ 2^(d+1)*E.card-L) 3
  omega

/-- A pattern of at most m offsets in the first half of the interval can
be translated into the interval in more than L/4 distinct ways. The offsets
may vary with the interval. -/
theorem seven_short_patterns (m : ℕ) :
    ∃ C > 0, ∀ B L : ℕ, 0 < L → C*(B+L) ≤ L^3 →
      ∀ P : Finset ℕ, P.card ≤ m → (∀ i ∈ P, 2*i ≤ L) →
      ∃ S : Finset ℕ, L < 4*S.card ∧ ∀ n ∈ S, B ≤ n ∧ n < B+L ∧
        ∀ i ∈ P, n+i < B+L ∧ IsSumCubes 7 (n+i) := by
  obtain ⟨C,pos,h⟩ := seven_short_density (4*m)
  refine ⟨C,pos,?_⟩
  intro B L hl size P count width
  let E := (sevenMissing (B+L)).filter fun n => B ≤ n
  have few := h B L hl size E (by
    intro n hn
    obtain ⟨miss,lo⟩ := Finset.mem_filter.mp hn
    exact ⟨lo,mem_sevenMissing.mp miss⟩)
  let f := fun e : ℕ => P.image (fun i => e-i)
  let bad := E.biUnion f
  have ub : bad.card ≤ E.card*m :=
    Finset.card_biUnion_le_card_mul E f m fun _ _ => Finset.card_image_le.trans count
  rw [mul_assoc, mul_comm m] at few
  let I := Finset.Ico B (B+(L-L/2))
  refine ⟨I \ bad,?_,?_⟩
  · have le := Finset.le_card_sdiff bad I
    rw [show I.card = L-L/2 by simp [I]] at le
    omega
  intro n hn
  obtain ⟨inside,good⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp inside
  refine ⟨lo,by omega,?_⟩
  intro i hp
  have := width i hp
  have lt : n+i < B+L := by omega
  refine ⟨lt,?_⟩
  by_contra fail
  apply good
  exact Finset.mem_biUnion.mpr ⟨n+i,Finset.mem_filter.mpr
    ⟨mem_sevenMissing.mpr ⟨lt,fail⟩,by omega⟩,
    Finset.mem_image.mpr ⟨i,hp,Nat.add_sub_cancel n i⟩⟩

/-- Every interval above a fixed cube-root scale contains an entire run
of r consecutive sums. The scale depends only on r. -/
theorem seven_short_runs (r : ℕ) :
    ∃ C > 0, ∀ B L : ℕ, 0 < L → C*(B+L) ≤ L^3 →
      ∃ n ≥ B, n+r ≤ B+L ∧ ∀ i < r, IsSumCubes 7 (n+i) := by
  obtain ⟨C,pos,h⟩ := seven_short_patterns r
  refine ⟨C+(2*r)^3,by omega,?_⟩
  intro B L hl size
  rw [Nat.add_mul] at size
  have le := Nat.le_mul_of_pos_right ((2*r)^3) (by omega : 0 < B+L)
  have len := (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
    (show (2*r)^3 ≤ L^3 by omega)
  obtain ⟨S,c,hits⟩ := h B L hl (by omega) (Finset.range r) (by simp)
    (fun i hi => by have := Finset.mem_range.mp hi; omega)
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨lo,hi,run⟩ := hits n hn
  refine ⟨n,lo,?_,fun i lt => (run i (Finset.mem_range.mpr lt)).2⟩
  by_cases zero : r = 0
  · omega
  have := (run (r-1) (Finset.mem_range.mpr (by omega))).1
  omega

/-- Every sufficiently large pair of consecutive squares strictly
encloses a run of any prescribed finite length. -/
theorem seven_runs_between_squares (r : ℕ) :
    ∃ T, ∀ n ≥ T, ∃ b > n^2, b+r ≤ (n+1)^2 ∧
      ∀ i < r, IsSumCubes 7 (b+i) := by
  obtain ⟨C,pos,h⟩ := seven_short_runs r
  refine ⟨C,?_⟩
  intro n hn
  have eq : n^2+1+2*n = (n+1)^2 := by ring
  have size : C*(n^2+1+2*n) ≤ (2*n)^3 := by
    rw [eq]
    calc
      _ ≤ 2*n*(2*n)^2 := Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := (pow_succ' (2*n) 2).symm
  obtain ⟨b,lo,hi,run⟩ := h (n^2+1) (2*n) (by omega) size
  exact ⟨b,lo,eq ▸ hi,run⟩

end ClassicalNumberTheory
