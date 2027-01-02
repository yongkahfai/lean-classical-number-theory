module

public import ClassicalNumberTheory.SevenCubesGap

/-! Sliding the inner modulus 17 restores both remainder tests. -/

@[expose] public section

namespace ClassicalNumberTheory

theorem isSumCubes_six_shift17 {n : ℕ} (unit : ¬ 17 ∣ n)
    (lo : 1290741 ≤ n) (hi : n ≤ 1893863000000) : IsSumCubes 6 n := by
  by_cases h : n ≤ 1008726541952
  · exact isSumCubes_six_three_step n lo h
  by_cases h0 : n ≤ 1488639000000
  · exact IsSumCubes.ascent_from 0 isSumCubes_five_303M (by decide) (by decide)
      unit (by omega) (by omega)
  by_cases h5500 : n ≤ 1655014000000
  · exact IsSumCubes.ascent_from 5500 isSumCubes_five_303M (by decide) (by decide)
      unit (by omega) (by omega)
  by_cases h6500 : n ≤ 1763264000000
  · exact IsSumCubes.ascent_from 6500 isSumCubes_five_303M (by decide) (by decide)
      unit (by omega) (by omega)
  by_cases h7000 : n ≤ 1831639000000
  · exact IsSumCubes.ascent_from 7000 isSumCubes_five_303M (by decide) (by decide)
      unit (by omega) (by omega)
  by_cases h7200 : n ≤ 1861887000000
  · exact IsSumCubes.ascent_from 7200 isSumCubes_five_303M (by decide) (by decide)
      unit (by omega) (by omega)
  by_cases h7300 : n ≤ 1877656000000
  · exact IsSumCubes.ascent_from 7300 isSumCubes_five_303M (by decide) (by decide)
      unit (by omega) (by omega)
  exact IsSumCubes.ascent_from 7400 isSumCubes_five_303M (by decide) (by decide)
      unit (by omega) (by omega)

private theorem cube17 {x y : ℕ} (h : x^3 ≡ y^3 [MOD 17]) : x ≡ y [MOD 17] := by
  have check : ∀ a : Fin 17, (a.val^3)^11 % 17 = a.val := by decide +kernel
  have inv (t : ℕ) : (t^3)^11 ≡ t [MOD 17] := by
    have e := ((Nat.mod_modEq t 17).pow 3).pow 11
    exact e.symm.trans (show ((t%17)^3)^11 ≡ t [MOD 17] from
      check ⟨t%17,Nat.mod_lt _ (by decide)⟩)
  exact (inv x).symm.trans ((h.pow 11).trans (inv y))

/-- Two adjacent periods of the outer prime suffice to avoid 17. -/
theorem isSumCubes_seven_shift17 (s : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 17) (unit : ¬ p ∣ n)
    (lo : p^3*1290741 + (s+2*p^3-1)^3 ≤ n)
    (hi : n ≤ p^3*1893863000000+s^3) : IsSumCubes 7 n := by
  obtain ⟨d,lower,upper,root⟩ := seven_root_from s hp res unit
  have choose : ∃ t ≥ s, t < s+2*p^3 ∧ t^3 ≡ n [MOD p^3] ∧ ¬ t^3 ≡ n [MOD 17] := by
    by_cases bad : d^3 ≡ n [MOD 17]
    · refine ⟨d+p^3,by omega,by omega,?_,?_⟩
      · exact ((show d+p^3 ≡ d [MOD p^3] by simp [Nat.ModEq]).pow 3).trans root
      intro h
      have eq := cube17 (bad.trans h.symm)
      have dv := (Nat.modEq_iff_dvd' (Nat.le_add_right d (p^3))).mp eq
      rw [Nat.add_sub_cancel_left] at dv
      have pr : Nat.Prime 17 := by decide
      exact ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow dv)).symm
    exact ⟨d,lower,by omega,root,bad⟩
  obtain ⟨t,low,high,cong,avoid⟩ := choose
  have small := Nat.pow_le_pow_left (show t ≤ s+2*p^3-1 by omega) 3
  have large := Nat.pow_le_pow_left low 3
  obtain ⟨a,eq⟩ := (Nat.modEq_iff_dvd' (show t^3 ≤ n by omega)).mp cong
  have pos := pow_pos hp.pos 3
  have al : 1290741 ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left small _).trans lo)
  have ah : a ≤ 1893863000000 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    omega
  have ok : ¬ 17 ∣ a := by
    intro dv
    apply avoid
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    rw [eq]
    exact dv.mul_left _
  exact ⟨t,p^3*a,by omega,(isSumCubes_six_shift17 ok al ah).scale p⟩

private theorem force47 {n : ℕ} (lo : 406045955126290741 ≤ n)
    (hi : n ≤ 465484375001290740) (unit : ¬ 47 ∣ n) : IsSumCubes 7 n := by
  by_cases h390000 : n ≤ 442072975623000000
  · exact isSumCubes_seven_lifts_from 390000 (by decide) (by decide) (by decide)
      unit (by omega) (by omega)
  by_cases h410000 : n ≤ 451674975623000000
  · exact isSumCubes_seven_lifts_from 410000 (by decide) (by decide) (by decide)
      unit (by omega) (by omega)
  by_cases h430000 : n ≤ 462260975623000000
  · exact isSumCubes_seven_lifts_from 430000 (by decide) (by decide) (by decide)
      unit (by omega) (by omega)
  exact isSumCubes_seven_lifts_from 440000 (by decide) (by decide) (by decide)
      unit (by omega) (by omega)

theorem seven_shift17_multiple {n : ℕ} (lo : 406045955126290741 ≤ n)
    (hi : n ≤ 465484375001290740) (bad : ¬ IsSumCubes 7 n) : 1306472207 ∣ n := by
  obtain ⟨_,h53,_,_,h83,h89,_⟩ := seven_lift_obstructions (le_trans (by decide) lo) bad
  have h47 : 47 ∣ n := by
    by_contra unit
    exact bad (force47 lo hi unit)
  have h71 : 71 ∣ n := by
    by_contra unit
    exact bad (isSumCubes_seven_shift17 0 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) lo) (le_trans hi (by decide)))
  have a := (show Nat.Coprime 47 53 by decide).mul_dvd_of_dvd_of_dvd h47
    (h53 (le_trans (by decide) lo) (le_trans hi (by decide)))
  have b := (show Nat.Coprime 83 89 by decide).mul_dvd_of_dvd_of_dvd
    (h83 (le_trans hi (by decide))) (h89 (le_trans (by decide) lo) (le_trans hi (by decide)))
  have c := (show Nat.Coprime (47*53) 71 by decide).mul_dvd_of_dvd_of_dvd a h71
  exact (show Nat.Coprime (47*53*71) (83*89) by decide +kernel).mul_dvd_of_dvd_of_dvd c b

private theorem with59 {n : ℕ} (lo : 406045955126290741 ≤ n)
    (hi : n ≤ 465484375001290740) (h : 59 ∣ n) (bad : ¬ IsSumCubes 7 n) :
    77081860213 ∣ n :=
  (show Nat.Coprime 1306472207 59 by decide +kernel).mul_dvd_of_dvd_of_dvd
    (seven_shift17_multiple lo hi bad) h

namespace SevenGap

/-- The last congruent point can precede both cubes. Check congruences
directly so truncated natural subtraction does not lose information. -/
def shiftedWith (U V D low high fuel i w : ℕ) : Bool :=
  let z := w%1152921504606846976
  decide (low ≤ start i ∧ start (i+1) ≤ high+1 ∧
    start (i+1) ≤ (i+2)^3+U+1 ∧
    (i+1)^3+1816413036043 ≤ (i+2)^3+1008726541952 ∧
    start (i+1) ≤ (i+1)^3+V+1 ∧
    z ≤ (i+2)^3+1008726541952 ∧ D ∣ z ∧
    z ≡ (i+2)^3 [MOD 17] ∧ z ≡ (i+1)^3 [MOD 23]) &&
  scanStep (D*17*23) (start (i+1)) fuel z (w/1152921504606846976)

theorem shiftedWith_sound {U V D low high fuel i w n : ℕ}
    (first : ∀ {a}, ¬ 17 ∣ a → 1290741 ≤ a → a ≤ U → IsSumCubes 6 a)
    (second : ∀ {a}, ¬ 23 ∣ a → 1816413036043 ≤ a → a ≤ V → IsSumCubes 6 a)
    (rule : ∀ {x}, low ≤ x → x ≤ high → ¬ IsSumCubes 7 x → D ∣ x)
    (cp : Nat.Coprime D 17) (cq : Nat.Coprime (D*17) 23)
    (ok : shiftedWith U V D low high fuel i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n := by
  simp only [shiftedWith,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,c,d,e,upper,mz,az,bz⟩,pass⟩ := ok
  by_contra bad
  have mult := rule (a.trans lo) (by omega) bad
  apply bad
  unfold start at lo
  by_cases early : n ≤ (i+2)^3+1008726541952
  · exact ⟨i+2,n-(i+2)^3,by omega,isSumCubes_six_three_step _ (by omega) (by omega)⟩
  by_cases ha : 17 ∣ n-(i+2)^3
  · by_cases hb : 23 ∣ n-(i+1)^3
    · have gt := upper.trans_lt (Nat.lt_of_not_ge early)
      have x := (Nat.modEq_iff_dvd' (show (i+2)^3 ≤ n by omega)).mpr ha
      have y := (Nat.modEq_iff_dvd' (show (i+1)^3 ≤ n by omega)).mpr hb
      have q := cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub mult mz)
        ((Nat.modEq_iff_dvd' gt.le).mp (az.trans x))
      exact scanStep_sound hi _ _ _ pass gt
        (cq.mul_dvd_of_dvd_of_dvd q ((Nat.modEq_iff_dvd' gt.le).mp (bz.trans y)))
    exact ⟨i+1,n-(i+1)^3,by omega,second hb (by omega) (by omega)⟩
  exact ⟨i+2,n-(i+2)^3,by omega,first ha (by omega) (by omega)⟩

abbrev shifted := shiftedWith 1893863000000 3686601000000

theorem shifted_sound {D low high fuel i w n : ℕ}
    (rule : ∀ {x}, low ≤ x → x ≤ high → ¬ IsSumCubes 7 x → D ∣ x)
    (cp : Nat.Coprime D 17) (cq : Nat.Coprime (D*17) 23)
    (ok : shifted D low high fuel i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n :=
  shiftedWith_sound isSumCubes_six_shift17 isSumCubes_six_away_twenty_three rule cp cq ok lo hi

abbrev before59 := shifted 77081860213 406045955126290741 423287814077000000 1
abbrev between59 := shifted 1306472207 406045955126290741 465484375001290740 2
abbrev after59 := shifted 77081860213 442356553313543390 465484375001290740 1

theorem before59_sound {i w n : ℕ} (ok : before59 i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n := by
  refine shifted_sound ?_ (by decide +kernel) (by decide +kernel) ok lo hi
  intro x l h bad
  refine with59 l (h.trans (by decide)) ?_ bad
  by_contra unit
  exact bad (isSumCubes_seven_shift17 325000 (by decide) (by decide) (by decide)
    unit (le_trans (by decide) l) h)

theorem between59_sound {i w n : ℕ} (ok : between59 i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n :=
  shifted_sound seven_shift17_multiple (by decide +kernel) (by decide +kernel) ok lo hi

theorem after59_sound {i w n : ℕ} (ok : after59 i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n := by
  refine shifted_sound ?_ (by decide +kernel) (by decide +kernel) ok lo hi
  intro x l h bad
  obtain ⟨_,_,test,_⟩ := seven_lift_obstructions (le_trans (by decide) l) bad
  exact with59 (le_trans (by decide) l) h (test l (h.trans (by decide))) bad

end SevenGap
end ClassicalNumberTheory
