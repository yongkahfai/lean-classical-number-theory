module

public import ClassicalNumberTheory.SevenCubesDescent

/-!
# Two lifts of a seventh cube

The six-cube interval obtained by scaling by 23 excludes multiples of 23.
For a prime p distinct from 23, the two lifts d and d+p³ of a cube root
modulo p³ cannot both have cubes congruent to the target modulo 23.
-/

@[expose] public section

namespace ClassicalNumberTheory

private theorem cube_injective_23 {a b : ℕ} (h : a^3 ≡ b^3 [MOD 23]) :
    a ≡ b [MOD 23] := by
  have check : ∀ x : Fin 23, (x.val^3)^15 % 23 = x.val :=
    by decide +kernel
  have inv (t : ℕ) : (t^3)^15 ≡ t [MOD 23] := by
    have e := ((Nat.mod_modEq t 23).pow 3).pow 15
    exact e.symm.trans (show ((t%23)^3)^15 ≡ t [MOD 23] from
      check ⟨t%23,Nat.mod_lt _ (by decide)⟩)
  exact (inv a).symm.trans ((h.pow 15).trans (inv b))

/-- A full period starting at any natural number contains a cube root. -/
theorem seven_root_from (s : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (unit : ¬ p ∣ n) : ∃ t ≥ s, t < s+p^3 ∧ t^3 ≡ n [MOD p^3] := by
  obtain ⟨u,lt,hu⟩ := exists_cube_root_mod_prime_pow hp res 3 unit
  let r := s%p^3
  have hr : r < p^3 := Nat.mod_lt _ (pow_pos hp.pos 3)
  have hs : r ≤ s := Nat.mod_le _ _
  have shift : s-r ≡ 0 [MOD p^3] := by
    rw [Nat.modEq_zero_iff_dvd, show s-r = p^3*(s/p^3) by
      have := Nat.mod_add_div s (p^3); unfold r; omega]
    exact dvd_mul_right _ _
  by_cases ge : r ≤ u
  · refine ⟨s-r+u,by omega,Nat.add_lt_add_of_le_of_lt (Nat.sub_le s r) lt,?_⟩
    exact ((show s-r+u ≡ u [MOD p^3] by simpa using shift.add_right u).pow 3).trans hu
  refine ⟨s-r+p^3+u,by omega,by omega,?_⟩
  have eq : s-r+p^3 ≡ 0 [MOD p^3] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_add (Nat.modEq_zero_iff_dvd.mp shift) (dvd_refl _))
  exact ((show s-r+p^3+u ≡ u [MOD p^3] by simpa using eq.add_right u).pow 3).trans hu

/-- Two adjacent periods suffice to avoid the forbidden residue modulo 23. -/
theorem seven_roots_from (s : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n) :
    ∃ t ≥ s, t < s+2*p^3 ∧ t^3 ≡ n [MOD p^3] ∧ ¬ t^3 ≡ n [MOD 23] := by
  obtain ⟨d,lower,upper,root⟩ := seven_root_from s hp res unit
  by_cases bad : d^3 ≡ n [MOD 23]
  · refine ⟨d+p^3,by omega,by omega,?_,?_⟩
    · have eq : d+p^3 ≡ d [MOD p^3] := by
        unfold Nat.ModEq
        simp
      exact (eq.pow 3).trans root
    intro h
    have eq := cube_injective_23 (bad.trans h.symm)
    have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right d (p^3))).mp eq
    rw [Nat.add_sub_cancel_left] at dv
    have pr : Nat.Prime 23 := by decide
    exact ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow dv)).symm
  exact ⟨d,lower,by omega,root,bad⟩

/-- Start the two lifts at an arbitrary multiple of the period. -/
theorem seven_shifted_roots (j : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n) :
    ∃ t ≥ j*p^3, t < (j+2)*p^3 ∧ t^3 ≡ n [MOD p^3] ∧ ¬ t^3 ≡ n [MOD 23] := by
  rw [add_mul]
  exact seven_roots_from (j*p^3) hp res ne unit

/-- Translate an unrestricted interval for k cubes by a full period. -/
theorem IsSumCubes.ascent_from {k L H p n : ℕ} (s : ℕ)
    (base : ∀ a, L ≤ a → a ≤ H → IsSumCubes k a)
    (hp : p.Prime) (res : p%3 = 2) (unit : ¬ p ∣ n)
    (lo : p^3*L + (s+p^3-1)^3 ≤ n) (hi : n ≤ p^3*H+s^3) : IsSumCubes (k+1) n := by
  obtain ⟨t,lower,lt,root⟩ := seven_root_from s hp res unit
  have small := Nat.pow_le_pow_left (show t ≤ s+p^3-1 by omega) 3
  obtain ⟨a,eq⟩ := (Nat.modEq_iff_dvd' (show t^3 ≤ n by omega)).mp root
  have pos := pow_pos hp.pos 3
  have low : L ≤ a := Nat.le_of_mul_le_mul_left (by omega) pos
  have high : a ≤ H := by
    have := Nat.pow_le_pow_left lower 3
    exact Nat.le_of_mul_le_mul_left (by omega) pos
  exact ⟨t,p^3*a,by omega,(base a low high).scale p⟩

/-- Select one of two lifts before dividing the remainder by p³. -/
theorem seven_two_lifts {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n) :
    ∃ t < 2*p^3, t^3 ≡ n [MOD p^3] ∧ ¬ t^3 ≡ n [MOD 23] := by
  obtain ⟨t,_,lt,h⟩ := seven_shifted_roots 0 hp res ne unit
  exact ⟨t,lt,h⟩

private theorem restricted_root {p n t : ℕ} (hp : p.Prime)
    (root : t^3 ≡ n [MOD p^3]) (avoid : ¬ t^3 ≡ n [MOD 23])
    (lo : p^3*1816413036043+t^3 ≤ n) (hi : n ≤ p^3*3686601000000+t^3) :
    IsSumCubes 7 n := by
  obtain ⟨a,eq⟩ := (Nat.modEq_iff_dvd' (show t^3 ≤ n by omega)).mp root
  have pos := pow_pos hp.pos 3
  have low : 1816413036043 ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    exact Nat.le_sub_of_add_le lo
  have high : a ≤ 3686601000000 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    omega
  have ok : ¬ 23 ∣ a := by
    intro dv
    apply avoid
    apply (Nat.modEq_iff_dvd' (show t^3 ≤ n by omega)).mpr
    rw [eq]
    exact dv.mul_left _
  exact ⟨t,p^3*a,by omega,(isSumCubes_six_away_twenty_three ok low high).scale p⟩

/-- Lift the restricted six-cube interval to seven cubes. The only
remaining divisibility restriction on n is the outer prime p. -/
theorem isSumCubes_seven_lifts_from (s : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n)
    (lo : p^3*1816413036043 + (s+2*p^3-1)^3 ≤ n)
    (hi : n ≤ p^3*3686601000000+s^3) : IsSumCubes 7 n := by
  obtain ⟨t,lower,lt,root,avoid⟩ := seven_roots_from s hp res ne unit
  have small := Nat.pow_le_pow_left (show t ≤ s+2*p^3-1 by omega) 3
  exact restricted_root hp root avoid ((Nat.add_le_add_left small _).trans lo)
    (hi.trans (Nat.add_le_add_left (Nat.pow_le_pow_left lower 3) _))

/-- If the restricted quotient is too large, translate the same root by
j periods to reach the unrestricted six-cube interval. It suffices to
bound the cube difference at the largest possible overflowing root u. -/
theorem isSumCubes_seven_relay (s u j : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n)
    (lo : p^3*1816413036043 + (s+2*p^3-1)^3 ≤ n)
    (cap : n ≤ p^3*3686601000000+u^3)
    (reach : n ≤ p^3*1008726541952+(s+j*p^3)^3)
    (jump : p^3*1290741+(u+j*p^3)^3 ≤ p^3*3686601000000+u^3) :
    IsSumCubes 7 n := by
  obtain ⟨t,lower,lt,root,avoid⟩ := seven_roots_from s hp res ne unit
  by_cases fit : n ≤ p^3*3686601000000+t^3
  · exact restricted_root hp root avoid ((Nat.add_le_add_left
      (Nat.pow_le_pow_left (show t ≤ s+2*p^3-1 by omega) 3) _).trans lo) fit
  have tu : t ≤ u := (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp (by omega)
  let v := j*p^3
  have delta : (t+v)^3+u^3 ≤ (u+v)^3+t^3 := by
    have h1 := Nat.mul_le_mul_right v (Nat.pow_le_pow_left tu 2)
    have h2 := Nat.mul_le_mul_right (v^2) tu
    linarith only [h1,h2]
  change p^3*1290741+(u+v)^3 ≤ p^3*3686601000000+u^3 at jump
  have low : p^3*1290741+(t+v)^3 ≤ n := by
    apply le_trans _ (Nat.le_of_not_ge fit)
    apply Nat.le_of_add_le_add_right (b := u^3)
    rw [Nat.add_assoc]
    refine (Nat.add_le_add_left delta _).trans ?_
    rw [← Nat.add_assoc, Nat.add_right_comm (p^3*3686601000000)]
    exact Nat.add_le_add_right jump _
  have high : n ≤ p^3*1008726541952+(t+v)^3 :=
    reach.trans (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right lower v) 3) _)
  have same : t+v ≡ t [MOD p^3] := by simp [v,Nat.ModEq]
  obtain ⟨q,eq⟩ := (Nat.modEq_iff_dvd' (show (t+v)^3 ≤ n by omega)).mp
    ((same.pow 3).trans root)
  have pos := pow_pos hp.pos 3
  have qlo : 1290741 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    exact Nat.le_sub_of_add_le low
  have qhi : q ≤ 1008726541952 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    omega
  exact ⟨t+v,p^3*q,by omega,(isSumCubes_six_three_step q qlo qhi).scale p⟩

theorem isSumCubes_seven_shifted_lifts (j : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n)
    (lo : p^3*1816413036043 + ((j+2)*p^3-1)^3 ≤ n)
    (hi : n ≤ p^3*3686601000000+(j*p^3)^3) : IsSumCubes 7 n := by
  rw [add_mul] at lo
  exact isSumCubes_seven_lifts_from (j*p^3) hp res ne unit lo hi

theorem isSumCubes_seven_two_lifts {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n)
    (lo : p^3*1816413036043 + (2*p^3-1)^3 ≤ n)
    (hi : n ≤ p^3*3686601000000) : IsSumCubes 7 n := by
  exact isSumCubes_seven_shifted_lifts 0 hp res ne unit lo (by simpa)

/-- All applicable divisibility tests must hold simultaneously. -/
def SevenLiftObstructions (n : ℕ) : Prop :=
  (n ≤ 382753975623000000 → 47 ∣ n) ∧
  (296819966329950488 ≤ n → n ≤ 548850097077000000 → 53 ∣ n) ∧
  (442356553313543390 ≤ n → n ≤ 757150426779000000 → 59 ∣ n) ∧
  (n ≤ 361034325356582272 → 71 ∣ n) ∧
  (n ≤ 576776723243108224 → 83 ∣ n) ∧
  (350355822698119261 ≤ n → n ≤ 711120941553359488 → 89 ∣ n) ∧
  (1016900674689518834 ≤ n → n ≤ 1319475050511000000 → 71 ∣ n)

theorem seven_lift_obstructions {n : ℕ} (lo : 455 ≤ n) (bad : ¬ IsSumCubes 7 n) :
    SevenLiftObstructions n := by
  have large : 262167127748627784 < n := by
    by_contra! small
    exact bad (isSumCubes_seven_three_step n lo small)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro upper
    by_contra unit
    apply bad
    exact isSumCubes_seven_two_lifts (p := 47) (by decide) (by decide) (by decide)
      unit (by omega) (by omega)
  · intro lower upper
    by_contra unit
    apply bad
    exact isSumCubes_seven_two_lifts (p := 53) (by decide) (by decide) (by decide)
      unit (by omega) (by omega)
  · intro lower upper
    by_contra unit
    apply bad
    exact isSumCubes_seven_two_lifts (p := 59) (by decide) (by decide) (by decide)
      unit (by omega) (by omega)
  · intro upper
    by_contra unit
    apply bad
    exact IsSumCubes.prime_ascent isSumCubes_six_three_step (p := 71) (by decide) (by decide)
      unit (by omega) (by omega)
  · intro upper
    by_contra unit
    apply bad
    exact IsSumCubes.prime_ascent isSumCubes_six_three_step (p := 83) (by decide) (by decide)
      unit (by omega) (by omega)
  · intro lower upper
    by_contra unit
    apply bad
    exact IsSumCubes.prime_ascent isSumCubes_six_three_step (p := 89) (by decide) (by decide)
      unit (by omega) (by omega)
  · intro lower upper
    by_contra unit
    apply bad
    exact isSumCubes_seven_two_lifts (p := 71) (by decide) (by decide) (by decide)
      unit (by omega) (by omega)

/-- Near the finite cutoff every surviving candidate is a multiple of
47 × 71 × 83. -/
theorem seven_missing_multiple {n : ℕ} (lo : 455 ≤ n)
    (hi : n ≤ 361034325356582272) (bad : ¬ IsSumCubes 7 n) : 276971 ∣ n := by
  obtain ⟨a,_,_,b,c,_⟩ := seven_lift_obstructions lo bad
  have ab := (show Nat.Coprime 47 71 by decide).mul_dvd_of_dvd_of_dvd (a (by omega)) (b hi)
  exact (show Nat.Coprime (47*71) 83 by decide).mul_dvd_of_dvd_of_dvd ab (c (by omega))

/-- In either gap, the three required congruences force a spacing
of 276971 × 17 × 23 between possible failures. -/
private theorem gap_excluded {n a b z : ℕ} (mult : 276971 ∣ n)
    (ha : 17 ∣ n-a) (hb : 23 ∣ n-b) (za : a ≤ z) (zb : b ≤ z)
    (mz : 276971 ∣ z) (az : 17 ∣ z-a) (bz : 23 ∣ z-b)
    (lo : z < n) (hi : n < z+108295661) : False := by
  have x : 276971 ∣ n-z := Nat.dvd_sub mult mz
  have y : 17 ∣ n-z := by
    rw [show n-z = (n-a)-(z-a) by clear * - za lo; omega]
    exact Nat.dvd_sub ha az
  have w : 23 ∣ n-z := by
    rw [show n-z = (n-b)-(z-b) by clear * - zb lo; omega]
    exact Nat.dvd_sub hb bz
  have xy := (show Nat.Coprime 276971 17 by decide).mul_dvd_of_dvd_of_dvd x y
  have all := (show Nat.Coprime (276971*17) 23 by decide).mul_dvd_of_dvd_of_dvd xy w
  have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) all
  clear * - bound hi
  omega

theorem seven_bridge_of_gap {n i : ℕ}
    (base : (i+2)^3+1290741 ≤ n)
    (upper : n ≤ (i+2)^3+1488639000000)
    (low : (i+1)^3+1816413036043 ≤ (i+2)^3+1008726541952)
    (high : n ≤ (i+1)^3+3686601000000)
    (gap : i^3+3686601000000 < n → 17 ∣ n-(i+2)^3 → 23 ∣ n-(i+1)^3 →
      IsSumCubes 7 n) : IsSumCubes 7 n := by
  by_cases small : n ≤ (i+2)^3+1008726541952
  · exact ⟨i+2,n-(i+2)^3,by omega,isSumCubes_six_three_step _ (by omega) (by omega)⟩
  by_cases a : 17 ∣ n-(i+2)^3
  · by_cases b : 23 ∣ n-(i+1)^3
    · by_cases top : i^3+3686601000000 < n
      · exact gap top a b
      have le := Nat.pow_le_pow_left (show i ≤ i+1 by omega) 3
      have skip : ¬ 23 ∣ n-i^3 := by
        intro d
        have e := (Nat.modEq_iff_dvd' (show i^3 ≤ n by omega)).mpr d
        have f := (Nat.modEq_iff_dvd' (show (i+1)^3 ≤ n by omega)).mpr b
        have := (Nat.modEq_iff_dvd' (Nat.le_succ i)).mp (cube_injective_23 (e.trans f.symm))
        simp at this
      exact ⟨i,n-i^3,by omega,isSumCubes_six_away_twenty_three skip (by omega) (by omega)⟩
    exact ⟨i+1,n-(i+1)^3,by omega,isSumCubes_six_away_twenty_three b (by omega) (by omega)⟩
  clear * - a small upper
  exact ⟨i+2,n-(i+2)^3,by omega,IsSumCubes.prime_ascent (p := 17) isSumCubes_five_303M
    (by decide) (by decide) a (by omega) (by omega)⟩

private theorem bridge {n i z : ℕ}
    (mult : 276971 ∣ n) (base : (i+2)^3+1290741 ≤ n)
    (upper : n ≤ (i+2)^3+1488639000000)
    (low : (i+1)^3+1816413036043 ≤ (i+2)^3+1008726541952)
    (high : n ≤ (i+1)^3+3686601000000)
    (za : (i+2)^3 ≤ z) (zb : (i+1)^3 ≤ z)
    (mz : 276971 ∣ z) (az : 17 ∣ z-(i+2)^3) (bz : 23 ∣ z-(i+1)^3)
    (start : z ≤ i^3+3686601000000 ∨ z < n) (stop : n < z+108295661) : IsSumCubes 7 n := by
  apply seven_bridge_of_gap base upper low high
  intro top a b
  exact (gap_excluded mult a b za zb mz az bz (by omega) stop).elim

private theorem step640018 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262166119023376573 ≤ n) (hi : n ≤ 262167347894417599) : IsSumCubes 7 n := by
  apply bridge (i := 640016) (z := 262167347865021930) mult <;> first | decide | omega

private theorem step640019 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262167347894417600 ≤ n) (hi : n ≤ 262168576769298740) : IsSumCubes 7 n := by
  by_cases below : n < 262168576769284612
  · apply bridge (i := 640017) (z := 262168576660988951) mult <;> first | decide | omega
  by_cases hit : n = 262168576769284612
  · subst n
    exact isSumCubes_seven_of_opposite_cube (m := 1680117) (t := 337183)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  apply bridge (i := 640017) (z := 262168576769284612) mult <;> first | decide | omega

private theorem step640020 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262168576769298741 ≤ n) (hi : n ≤ 262169805648020001) : IsSumCubes 7 n := by
  by_cases below : n < 262169805641972600
  · apply bridge (i := 640018) (z := 262169805533676939) mult <;> first | decide | omega
  by_cases hit : n = 262169805641972600
  · subst n
    exact isSumCubes_seven_of_opposite_cube (m := 1680369) (t := 492353)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  apply bridge (i := 640018) (z := 262169805641972600) mult <;> first | decide | omega

private theorem step640021 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262169805648020002 ≤ n) (hi : n ≤ 262171034530581388) : IsSumCubes 7 n := by
  apply bridge (i := 640019) (z := 262171034449018461) mult <;> first | decide | omega

private theorem step640022 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262171034530581389 ≤ n) (hi : n ≤ 262172263416982907) : IsSumCubes 7 n := by
  by_cases below : n < 262172263372946084
  · apply bridge (i := 640020) (z := 262172263264650423) mult <;> first | decide | omega
  by_cases hit : n = 262172263372946084
  · subst n
    exact isSumCubes_seven_of_opposite_cube (m := 1680117) (t := 415907)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  apply bridge (i := 640020) (z := 262172263372946084) mult <;> first | decide | omega

private theorem step640023 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262172263416982908 ≤ n) (hi : n ≤ 262173492307224564) : IsSumCubes 7 n := by
  by_cases below : n < 262173492271392375
  · apply bridge (i := 640021) (z := 262173492163096714) mult <;> first | decide | omega
  by_cases hit : n = 262173492271392375
  · subst n
    exact isSumCubes_seven_of_opposite_cube (m := 1680513) (t := 193596)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  apply bridge (i := 640021) (z := 262173492271392375) mult <;> first | decide | omega

private theorem step640024 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262173492307224565 ≤ n) (hi : n ≤ 262174721201306365) : IsSumCubes 7 n := by
  apply bridge (i := 640022) (z := 262174721110289901) mult <;> first | decide | omega

private theorem step640025 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262174721201306366 ≤ n) (hi : n ≤ 262175950099228316) : IsSumCubes 7 n := by
  by_cases below : n < 262175950072162551
  · apply bridge (i := 640023) (z := 262175949963866890) mult <;> first | decide | omega
  by_cases hit : n = 262175950072162551
  · subst n
    exact isSumCubes_seven_of_opposite_cube (m := 1680639) (t := 336432)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  apply bridge (i := 640023) (z := 262175950072162551) mult <;> first | decide | omega

private theorem step640026 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262175950099228317 ≤ n) (hi : n ≤ 262177179000990423) : IsSumCubes 7 n := by
  apply bridge (i := 640024) (z := 262177178906351570) mult <;> first | decide | omega

private theorem step640027 {n : ℕ} (mult : 276971 ∣ n)
    (lo : 262177179000990424 ≤ n) (hi : n ≤ 262178407906592692) : IsSumCubes 7 n := by
  by_cases below : n < 262178407903676508
  · apply bridge (i := 640025) (z := 262178407795380847) mult <;> first | decide | omega
  by_cases hit : n = 262178407903676508
  · subst n
    exact isSumCubes_seven_of_opposite_cube (m := 1680279) (t := 201933)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  apply bridge (i := 640025) (z := 262178407903676508) mult <;> first | decide | omega

theorem isSumCubes_seven_lift (n : ℕ) (lo : 455 ≤ n) (hi : n ≤ 262178407906592692) :
    IsSumCubes 7 n := by
  by_cases small : n ≤ 262167127748627784
  · exact isSumCubes_seven_three_step n lo small
  by_contra bad
  have mult := seven_missing_multiple lo (by omega) bad
  apply bad
  by_cases h640018 : n ≤ 262167347894417599
  · exact step640018 mult (by omega) h640018
  by_cases h640019 : n ≤ 262168576769298740
  · exact step640019 mult (by omega) h640019
  by_cases h640020 : n ≤ 262169805648020001
  · exact step640020 mult (by omega) h640020
  by_cases h640021 : n ≤ 262171034530581388
  · exact step640021 mult (by omega) h640021
  by_cases h640022 : n ≤ 262172263416982907
  · exact step640022 mult (by omega) h640022
  by_cases h640023 : n ≤ 262173492307224564
  · exact step640023 mult (by omega) h640023
  by_cases h640024 : n ≤ 262174721201306365
  · exact step640024 mult (by omega) h640024
  by_cases h640025 : n ≤ 262175950099228316
  · exact step640025 mult (by omega) h640025
  by_cases h640026 : n ≤ 262177179000990423
  · exact step640026 mult (by omega) h640026
  exact step640027 mult (by omega) hi

theorem isSumCubes_seven_iff_lift (n : ℕ) (hi : n ≤ 262178407906592692) :
    IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions := by
  by_cases small : n ≤ 454
  · exact isSumCubes_seven_iff_le_454 n small
  refine iff_of_true (isSumCubes_seven_lift n (by omega) hi) ?_
  simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- For scaled exceptions the overlapping 83 and 59 tests suffice.
Neither prime divides a small exception. If it divides the multiplier,
the earlier scaling theorem applies instead. -/
theorem isSumCubes_seven_exception_lift {e a : ℕ} (he : e ∈ sevenCubeExceptions)
    (ha : 2 ≤ a) (hi : a^3*e ≤ 757150426779000000) : IsSumCubes 7 (a^3*e) := by
  by_cases small : a ≤ 83273
  · exact isSumCubes_seven_exception_scale he (dvd_refl a) ha small
  have check : ∀ x ∈ sevenCubeExceptions, 15 ≤ x ∧ ¬ 83 ∣ x ∧ ¬ 59 ∣ x := by decide +kernel
  obtain ⟨low,h83,h59⟩ := check e he
  have bound := Nat.mul_le_mul (Nat.pow_le_pow_left (show 83274 ≤ a by omega) 3) low
  by_contra bad
  obtain ⟨_,_,t59,_,t83,_⟩ := seven_lift_obstructions (by omega : 455 ≤ a^3*e) bad
  have exclude (q : ℕ) (prime : q.Prime) (le : q ≤ 83273) (nd : ¬ q ∣ e)
      (dv : q ∣ a^3*e) : False := by
    have d := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp dv).resolve_right nd)
    exact bad (isSumCubes_seven_exception_scale he d prime.two_le le)
  by_cases first : a^3*e ≤ 576776723243108224
  · exact exclude 83 (by decide) (by decide) h83 (t83 first)
  exact exclude 59 (by decide) (by decide) h59 (t59 (by omega) hi)

/-- A divisor of the multiplier in the extended range suffices, regardless
of the size of the full multiplier. -/
theorem isSumCubes_seven_exception_divisor {e a d : ℕ} (he : e ∈ sevenCubeExceptions)
    (hd : d ∣ a) (lo : 2 ≤ d) (hi : d ≤ 118588) : IsSumCubes 7 (a^3*e) := by
  have upper : e ≤ 454 := by
    simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton] at he
    omega
  have bound := Nat.mul_le_mul (Nat.pow_le_pow_left hi 3) upper
  have rep := isSumCubes_seven_exception_lift he lo (by omega)
  obtain ⟨c,rfl⟩ := hd
  rw [mul_comm d c, mul_pow, mul_assoc]
  exact rep.scale c

/-- A least failure in the extended search region must be cube-free
until the end of the 59 window. Above that, any exceptional quotient
requires a prime multiplier larger than 118588. -/
theorem seven_least_failure_lift {n : ℕ} (hn : 455 ≤ n) (bad : ¬ IsSumCubes 7 n)
    (before : ∀ m < n, 455 ≤ m → IsSumCubes 7 m) :
    262178407906592692 < n ∧ SevenLiftObstructions n ∧ ¬ HasSevenWindow n ∧
      (SevenCubeFree n ∨ (757150426779000000 < n ∧
        ∃ p e : ℕ, p.Prime ∧ 118589 ≤ p ∧ e ∈ sevenCubeExceptions ∧ n = p^3*e)) := by
  refine ⟨?_,seven_lift_obstructions hn bad,?_,?_⟩
  · by_contra! h
    exact bad (isSumCubes_seven_lift n hn h)
  · rintro ⟨m,t,a,b,c,d,f⟩
    exact bad (isSumCubes_seven_of_opposite_cube a b c d f)
  rcases (seven_least_failure hn bad before).2 with free | ⟨p,e,prime,_,he,rfl⟩
  · exact .inl free
  refine .inr ⟨?_,p,e,prime,?_,he,rfl⟩
  · by_contra! hi
    exact bad (isSumCubes_seven_exception_lift he prime.two_le hi)
  · by_contra! hi
    exact bad (isSumCubes_seven_exception_divisor he (dvd_refl p) prime.two_le (by omega))

end ClassicalNumberTheory
