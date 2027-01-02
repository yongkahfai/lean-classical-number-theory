module

public import ClassicalNumberTheory.SevenCubes345

/-! Use the longer six-cube intervals both inside the outer prime tests
and on the remainders of consecutive seventh cubes. -/

@[expose] public section

namespace ClassicalNumberTheory

private theorem lift345 (s : ℕ) {p n : ℕ} (hp : p.Prime) (res : p%3 = 2)
    (ne : p ≠ 23) (unit : ¬ p ∣ n)
    (lo : p^3*1816413036043 + (s+2*p^3-1)^3 ≤ n)
    (hi : n ≤ p^3*4197615000000+s^3) : IsSumCubes 7 n := by
  obtain ⟨t,low,high,cong,avoid⟩ := seven_roots_from s hp res ne unit
  have small := Nat.pow_le_pow_left (show t ≤ s+2*p^3-1 by omega) 3
  have large := Nat.pow_le_pow_left low 3
  obtain ⟨a,eq⟩ := (Nat.modEq_iff_dvd' (show t^3 ≤ n by omega)).mp cong
  have pos := pow_pos hp.pos 3
  have al : 1816413036043 ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left small _).trans lo)
  have ah : a ≤ 4197615000000 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← eq]
    omega
  have ok : ¬ 23 ∣ a := by
    intro dv
    apply avoid
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    rw [eq]
    exact dv.mul_left _
  exact ⟨t,p^3*a,by omega,(isSumCubes_six_345_23 ok al ah).scale p⟩

private theorem force47 {n : ℕ} (lo : 465484375001290741 ≤ n)
    (hi : n ≤ 575930368001290740) (unit : ¬ 47 ∣ n) : IsSumCubes 7 n := by
  by_cases h0 : n ≤ 523421964729992207
  · exact lift345 444143 (by decide) (by decide) (by decide) unit (by omega) (by omega)
  by_cases h1 : n ≤ 551136053611818875
  · exact lift345 486755 (by decide) (by decide) (by decide) unit (by omega) (by omega)
  by_cases h2 : n ≤ 564909010005877312
  · exact lift345 505408 (by decide) (by decide) (by decide) unit (by omega) (by omega)
  by_cases h3 : n ≤ 571864273745237976
  · exact lift345 514326 (by decide) (by decide) (by decide) unit (by omega) (by omega)
  by_cases h4 : n ≤ 575402188498024936
  · exact lift345 518746 (by decide) (by decide) (by decide) unit (by omega) (by omega)
  exact lift345 520975 (by decide) (by decide) (by decide) unit (by omega) (by omega)

theorem seven_345_multiple {n : ℕ} (lo : 465484375001290741 ≤ n)
    (hi : n ≤ 575930368001290740) (bad : ¬ IsSumCubes 7 n) : 77081860213 ∣ n := by
  obtain ⟨_,_,h59,_,h83,h89,_⟩ := seven_lift_obstructions (le_trans (by decide) lo) bad
  have h47 : 47 ∣ n := by
    by_contra unit
    exact bad (force47 lo hi unit)
  have h53 : 53 ∣ n := by
    by_contra unit
    exact bad (lift345 0 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) lo) (le_trans hi (by decide)))
  have h71 : 71 ∣ n := by
    by_contra unit
    exact bad (isSumCubes_seven_shift17 0 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) lo) (le_trans hi (by decide)))
  have a := (show Nat.Coprime 47 53 by decide).mul_dvd_of_dvd_of_dvd h47 h53
  have b := (show Nat.Coprime 83 89 by decide).mul_dvd_of_dvd_of_dvd
    (h83 (le_trans hi (by decide))) (h89 (le_trans (by decide) lo) (le_trans hi (by decide)))
  have c := (show Nat.Coprime (47*53) 71 by decide).mul_dvd_of_dvd_of_dvd a h71
  have d := (show Nat.Coprime (47*53*71) (83*89) by decide +kernel).mul_dvd_of_dvd_of_dvd c b
  exact (show Nat.Coprime 1306472207 59 by decide +kernel).mul_dvd_of_dvd_of_dvd
    d (h59 (le_trans (by decide) lo) (le_trans hi (by decide)))

namespace SevenGap

/-- Reconstruct the preceding point instead of storing sixty bits per row.
The row checker independently verifies both congruences and the divisor. -/
def row345 (i w : ℕ) : Bool :=
  let r := 77081860213 * ((207*(i+2)^3 + 204*(i+1)^3)%391)
  let bound := (i+2)^3 + 1008726541952
  let z := bound - (bound-r)%30139007343283
  shiftedWith 2100209000000 4197615000000 77081860213
    465484375001290741 575930368001290740 1 i (z + 1152921504606846976*w)

theorem row345_sound {i w n : ℕ} (ok : row345 i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n := by
  dsimp only [row345] at ok
  exact shiftedWith_sound isSumCubes_six_345_17 isSumCubes_six_345_23 seven_345_multiple
    (by decide +kernel) (by decide +kernel) ok lo hi

end SevenGap
end ClassicalNumberTheory
