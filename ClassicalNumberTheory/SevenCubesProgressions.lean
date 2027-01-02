module

public import ClassicalNumberTheory.SevenCubesUnequal

/-! Explicit gaps along progressions of arbitrary positive step. -/

@[expose] public section

namespace ClassicalNumberTheory

private theorem cube30 : ∀ r : Fin 30, ∃ t : Fin 30, t.val^3%30 = r.val :=
  by decide +kernel

private theorem align (B N : ℕ) :
    ∃ i < 30, (4*B+i)^3 + 2500*B^3 ≡ N [MOD 30] := by
  let r := (N + 30*(2500*B^3) - 2500*B^3)%30
  obtain ⟨t,h⟩ := cube30 ⟨r,Nat.mod_lt _ (by decide)⟩
  change t.val^3%30 = r at h
  let i := (t.val + 30*(4*B) - 4*B)%30
  have root : 4*B+i ≡ t.val [MOD 30] := by unfold i Nat.ModEq; omega
  refine ⟨i,Nat.mod_lt _ (by decide),((root.pow 3).add_right _).trans ?_⟩
  unfold r at h
  unfold Nat.ModEq
  omega

private theorem next_residue (N w : ℕ) {p : ℕ} (hp : 0 < p) :
    ∃ a, N ≤ a ∧ a < N+p ∧ a ≡ w [MOD p] := by
  let a := N + (w + p*N - N)%p
  have aw : a ≡ w [MOD p] := by
    have le : N ≤ w + p*N := (Nat.le_mul_of_pos_left N hp).trans (Nat.le_add_left _ _)
    unfold a Nat.ModEq
    rw [Nat.add_mod_mod,Nat.add_sub_of_le le,Nat.add_mul_mod_self_left]
  exact ⟨a,Nat.le_add_right _ _,Nat.add_lt_add_left (Nat.mod_lt _ hp) _,aw⟩

/-- Every residue modulo M has a representative in the next 30MB
positions. The entire progression of that period stays certified until
the end of the band. -/
theorem seven_progression_band {M B N : ℕ} (pos : 0 < M) (big : 10000 ≤ B)
    (odd : B%2 = 1) (unit : B ≡ 1 [MOD M]) (lo : 2818*B^3 ≤ N)
    (r : ℕ) :
    ∃ a, N ≤ a ∧ a < N + M*(30*B) ∧ a ≡ r [MOD M] ∧
      ∀ n, N ≤ n → n ≤ 2822*B^3 → a ≡ n [MOD M*(30*B)] → IsSumCubes 7 n := by
  obtain ⟨i,small,hr⟩ := align B r
  let c := (4*B+i)^3 + 2500*B^3
  have diff : c ≤ r + 30*(M*c) := by
    have := Nat.le_mul_of_pos_left c pos
    omega
  have he : c ≡ r + 30*(M*c) [MOD 30] := by simpa [Nat.ModEq,c] using hr
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' diff).mp he
  let w := c + 30*B*j
  have wr : w ≡ r [MOD M] := by
    have h := ((unit.mul_left 30).mul_right j).add_left c
    change w ≡ c + 30*1*j [MOD M] at h
    have eq : c + 30*1*j = r + 30*(M*c) := by omega
    rw [eq] at h
    rw [show 30*(M*c) = M*(30*c) by ring] at h
    simpa [Nat.ModEq] using h
  let p := M*(30*B)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨a,low,lt,aw⟩ := next_residue N w hp
  refine ⟨a,low,lt,(aw.of_dvd (dvd_mul_right _ _)).trans wr,?_⟩
  intro n hn top same
  have h := (aw.symm.trans same).of_dvd (dvd_mul_left (30*B) M)
  apply isSumCubes_seven_unequal_band big odd small _ (lo.trans hn) top
  simpa [Nat.ModEq,w,c] using h

/-- Round down to a scale congruent to one modulo 2M. The loss is
small enough to leave at least one full period inside the band. -/
private theorem choose_scale {N M : ℕ} (pos : 0 < M)
    (large : 2818*(10000*M+1)^3 ≤ N) :
    ∃ B, 10000 ≤ B ∧ B%2 = 1 ∧ B ≡ 1 [MOD M] ∧
      2818*B^3 ≤ N ∧ N + M*(30*B) ≤ 2822*B^3 := by
  have hp : 0 < 2818 := by decide
  rw [mul_comm] at large
  have lower := (Nat.le_div_iff_mul_le hp).mpr large
  have start : 0 < (10000*M+1)^3 := by positivity
  obtain ⟨x,l,u⟩ := exists_cube_bracket (le_trans start lower)
  have lx : 10000*M ≤ x := by
    by_contra! lt
    have := Nat.pow_le_pow_left (show x+2 ≤ 10000*M+1 by omega) 3
    omega
  let B := 1 + 2*M*(x/(2*M))
  have decomp := Nat.mod_add_div x (2*M)
  have rem := Nat.mod_lt x (show 0 < 2*M by omega)
  have left : B ≤ x+1 := by unfold B; omega
  have right : x+2 ≤ B+2*M := by unfold B; omega
  have wide : 3000*(2*M) ≤ B := by omega
  have big : 10000 ≤ B := by
    by_cases h : M = 1
    · subst M
      unfold B
      omega
    omega
  have eq : B = 1 + M*(2*(x/(2*M))) := by unfold B; ring
  have even : B = 1 + 2*(M*(x/(2*M))) := by unfold B; ring
  refine ⟨B,big,by omega,?_,?_,?_⟩
  · rw [eq]
    simp [Nat.ModEq]
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp ((Nat.pow_le_pow_left left 3).trans l)
  have upper := (Nat.div_lt_iff_lt_mul hp).mp u
  have cube := Nat.pow_le_pow_left (show 3000*(x+2) ≤ 3001*B by omega) 3
  have le : 30*M ≤ B^2 :=
    (show 30*M ≤ B by omega).trans (Nat.le_self_pow (by decide) B)
  have room := Nat.mul_le_mul_right B le
  linarith only [upper,cube,room,Nat.zero_le (B^3)]

/-- A uniform bound on gaps in every residue class. The modulus may
vary with the starting point N. -/
theorem seven_short_residue {M N : ℕ} (pos : 0 < M)
    (large : 2818*(10000*M+1)^3 ≤ N) (r : ℕ) :
    ∃ a, N ≤ a ∧ (a-N)^3 < 10*N*M^3 ∧ a ≡ r [MOD M] ∧ IsSumCubes 7 a := by
  obtain ⟨B,big,odd,unit,lo,hi⟩ := choose_scale pos large
  obtain ⟨a,low,lt,res,solve⟩ := seven_progression_band pos big odd unit lo r
  refine ⟨a,low,?_,res,solve a low (lt.le.trans hi) (Nat.ModEq.refl _)⟩
  have h := Nat.pow_lt_pow_left (show a-N < M*(30*B) by omega) (by decide : 3 ≠ 0)
  have bound := Nat.mul_le_mul_right (M^3) lo
  linarith only [h,bound,Nat.zero_le (B^3*M^3)]

/-- In particular, the index of a hit on N, N+M, ... has cube below
10N, independently of the admissible step. -/
theorem seven_progression_hit {M N : ℕ} (pos : 0 < M)
    (large : 2818*(10000*M+1)^3 ≤ N) :
    ∃ i : ℕ, i^3 < 10*N ∧ IsSumCubes 7 (N + M*i) := by
  obtain ⟨a,lo,small,res,rep⟩ := seven_short_residue pos large N
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' lo).mp res.symm
  refine ⟨i,?_,by rwa [← hi,Nat.add_sub_of_le lo]⟩
  rw [hi,mul_pow,mul_comm (M^3)] at small
  exact Nat.lt_of_mul_lt_mul_right small

/-- From the first integer after the last known exception onward,
a consecutive pair starts within a distance whose cube is below 10N. -/
theorem seven_nearby_pair {N : ℕ} (hn : 455 ≤ N) :
    ∃ a, N ≤ a ∧ (a-N)^3 < 10*N ∧ IsSumCubes 7 a ∧ IsSumCubes 7 (a+1) := by
  by_cases finite : N < 575930368001290740
  · exact ⟨N,le_rfl,by rw [Nat.sub_self]; norm_num; omega,
      isSumCubes_seven_shift_table N hn finite.le,isSumCubes_seven_shift_table _ (by omega) finite⟩
  obtain ⟨B,big,odd,unit,lo,hi⟩ := choose_scale (M := 5) (by decide)
    (le_trans (by decide) (Nat.le_of_not_lt finite))
  obtain ⟨a,low,lt,eq⟩ := next_residue N ((4*B)^3 + 2500*B^3) (p := 30*B) (by omega)
  refine ⟨a,low,?_,seven_unequal_neighbors big odd unit eq.symm (lo.trans low) (by omega)⟩
  have h := Nat.pow_lt_pow_left (show a-N < 30*B by omega) (by decide : 3 ≠ 0)
  linarith only [lo,h,Nat.zero_le (B^3)]

/-- Every pair of consecutive positive squares strictly encloses a pair. -/
theorem seven_pair_between_squares {n : ℕ} (pos : 0 < n) :
    ∃ a, n^2 < a ∧ a+1 < (n+1)^2 ∧ IsSumCubes 7 a ∧ IsSumCubes 7 (a+1) := by
  by_cases hn : 22 ≤ n
  case neg =>
    let start := fun i : ℕ => if i = 7 then 51 else i^2+1
    have check : ∀ i : Fin 22, 0 < i.val →
        i.val^2 < start i.val ∧ start i.val+1 < (i.val+1)^2 ∧ start i.val+1 ≤ 454 ∧
        start i.val ∉ sevenCubeExceptions ∧ start i.val+1 ∉ sevenCubeExceptions := by
      unfold start
      decide +kernel
    obtain ⟨lo,hi,bound,h1,h2⟩ := check ⟨n,by omega⟩ pos
    exact ⟨start n,lo,hi,(isSumCubes_seven_iff_le_454 _ (le_trans (Nat.le_succ _) bound)).mpr h1,
      (isSumCubes_seven_iff_le_454 _ bound).mpr h2⟩
  have sq := Nat.pow_le_pow_left hn 2
  obtain ⟨a,lo,gap,pair⟩ := seven_nearby_pair (N := n^2+1) (by omega)
  refine ⟨a,lo,?_,pair⟩
  have near : a-(n^2+1) < n := by
    by_contra! far
    have lower := Nat.pow_le_pow_left far 3
    have bound := Nat.mul_le_mul_right (n^2) hn
    linarith only [gap,sq,lower,bound]
  rw [show (n+1)^2 = n^2+2*n+1 by ring]
  omega

end ClassicalNumberTheory
