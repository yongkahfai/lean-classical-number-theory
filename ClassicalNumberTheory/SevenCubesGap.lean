module

public import ClassicalNumberTheory.SevenCubesLift

/-!
# Checking the sparse gaps between successive seventh bases

Sliding the search intervals adds the necessary divisors 41 and either 59 or 53. A row stores
the last congruent integer below the gap in its low 60 bits, followed by
successive Watson witnesses (21 bits for m, then 20 for t).
-/

@[expose] public section

namespace ClassicalNumberTheory

theorem seven_shifted_multiple {n : ℕ} (lo : 237480308090372139 ≤ n)
    (hi : n ≤ 295006969320245125) (bad : ¬ IsSumCubes 7 n) : 11355811 ∣ n := by
  have a := seven_missing_multiple (by omega) (by omega) bad
  have b : 41 ∣ n := by
    by_contra unit
    exact bad (isSumCubes_seven_shifted_lifts 5 (by decide) (by decide) (by decide)
      unit lo hi)
  exact (show Nat.Coprime 276971 41 by decide).mul_dvd_of_dvd_of_dvd a b

/-- Five outer primes must divide any failure throughout the first table range.
The 59 search uses one period of the unrestricted six-cube interval. -/
theorem seven_sliding_multiple {n : ℕ} (lo : 261380694067733991 ≤ n)
    (hi : n ≤ 310994248459559808) (bad : ¬ IsSumCubes 7 n) : 669992849 ∣ n := by
  have a : 11355811 ∣ n := by
    by_cases early : n ≤ 295006969320245125
    · exact seven_shifted_multiple (by omega) early bad
    have b := seven_missing_multiple (by omega) (by omega) bad
    have c : 41 ∣ n := by
      by_contra unit
      exact bad (isSumCubes_seven_lifts_from 400000 (by decide) (by decide) (by decide)
        unit (by omega) (by omega))
    exact (show Nat.Coprime 276971 41 by decide).mul_dvd_of_dvd_of_dvd b c
  have b : 59 ∣ n := by
    by_contra unit
    apply bad
    by_cases h0 : n ≤ 288917752459559808
    · exact IsSumCubes.ascent_from 434000 isSumCubes_six_three_step
        (by decide) (by decide) unit (by omega) (by omega)
    by_cases h1 : n ≤ 298296248459559808
    · exact IsSumCubes.ascent_from 450000 isSumCubes_six_three_step
        (by decide) (by decide) unit (by omega) (by omega)
    by_cases h2 : n ≤ 304507248459559808
    · exact IsSumCubes.ascent_from 460000 isSumCubes_six_three_step
        (by decide) (by decide) unit (by omega) (by omega)
    by_cases h3 : n ≤ 307715873459559808
    · exact IsSumCubes.ascent_from 465000 isSumCubes_six_three_step
        (by decide) (by decide) unit (by omega) (by omega)
    by_cases h4 : n ≤ 309674480459559808
    · exact IsSumCubes.ascent_from 468000 isSumCubes_six_three_step
        (by decide) (by decide) unit (by omega) (by omega)
    exact IsSumCubes.ascent_from 470000 isSumCubes_six_three_step
        (by decide) (by decide) unit (by omega) (by omega)
  exact (show Nat.Coprime 11355811 59 by decide).mul_dvd_of_dvd_of_dvd a b

/-- The 53 window overlaps the end of the 59 window. Continue the
41 test with four translated pairs of periods. -/
theorem seven_outer_multiple {n : ℕ} (lo : 296819966329950488 ≤ n)
    (hi : n ≤ 351420227521000000) (bad : ¬ IsSumCubes 7 n) : 601857983 ∣ n := by
  have base := seven_missing_multiple (by omega) (by omega) bad
  have h53 := (seven_lift_obstructions (by omega) bad).2.1 lo (by omega)
  have h41 : 41 ∣ n := by
    by_contra unit
    apply bad
    by_cases a : n ≤ 318084227521000000
    · exact isSumCubes_seven_lifts_from 400000 (by decide) (by decide) (by decide)
        unit (by omega) (by omega)
    by_cases b : n ≤ 333591227521000000
    · exact isSumCubes_seven_lifts_from 430000 (by decide) (by decide) (by decide)
        unit (by omega) (by omega)
    by_cases c : n ≤ 345209227521000000
    · exact isSumCubes_seven_lifts_from 450000 (by decide) (by decide) (by decide)
        unit (by omega) (by omega)
    exact isSumCubes_seven_lifts_from 460000 (by decide) (by decide) (by decide)
      unit (by omega) (by omega)
  have h := (show Nat.Coprime 276971 41 by decide).mul_dvd_of_dvd_of_dvd base h41
  exact (show Nat.Coprime (276971*41) 53 by decide).mul_dvd_of_dvd_of_dvd h h53

private theorem extend41 {n : ℕ} (lo : 350355822698119261 ≤ n)
    (hi : n ≤ 370192081651956051) (unit : ¬ 41 ∣ n) : IsSumCubes 7 n := by
  by_cases h0 : n ≤ 351420227521000000
  · exact isSumCubes_seven_lifts_from 460000 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) lo) h0
  by_cases h1 : n ≤ 358895116558739256
  · exact isSumCubes_seven_lifts_from 471486 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h0)) h1
  by_cases h2 : n ≤ 363384597620090624
  · exact isSumCubes_seven_lifts_from 478124 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h1)) h2
  by_cases h3 : n ≤ 366095065088541184
  · exact isSumCubes_seven_lifts_from 482044 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h2)) h3
  by_cases h4 : n ≤ 367735616368704456
  · exact isSumCubes_seven_lifts_from 484386 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h3)) h4
  by_cases h5 : n ≤ 368730284244834875
  · exact isSumCubes_seven_lifts_from 485795 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h4)) h5
  by_cases h6 : n ≤ 369334550559762023
  · exact isSumCubes_seven_lifts_from 486647 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h5)) h6
  by_cases h7 : n ≤ 369701544983639747
  · exact isSumCubes_seven_lifts_from 487163 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h6)) h7
  by_cases h8 : n ≤ 369924538988386176
  · exact isSumCubes_seven_lifts_from 487476 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h7)) h8
  by_cases h9 : n ≤ 370060042513724296
  · exact isSumCubes_seven_lifts_from 487666 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h8)) h9
  by_cases h10 : n ≤ 370142109117400541
  · exact isSumCubes_seven_lifts_from 487781 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h9)) h10
  exact isSumCubes_seven_lifts_from 487851 (by decide) (by decide) (by decide)
      unit (le_trans (by decide) (Nat.lt_of_not_ge h10)) hi

/-- The 89 window replaces the lost test on the first remainder.
The 71 search uses a full period starting at 300000. -/
theorem seven_six_prime_multiple {n : ℕ} (lo : 350355822698119261 ≤ n)
    (hi : n ≤ 370192081651956051) (bad : ¬ IsSumCubes 7 n) : 53565360487 ∣ n := by
  obtain ⟨h47,h53,_,_,h83,h89,_⟩ := seven_lift_obstructions (le_trans (by decide) lo) bad
  have h71 : 71 ∣ n := by
    by_contra unit
    exact bad (IsSumCubes.ascent_from 300000 isSumCubes_six_three_step
      (by decide) (by decide) unit (le_trans (by decide) lo) (le_trans hi (by decide)))
  have h41 : 41 ∣ n := by
    by_contra unit
    exact bad (extend41 lo hi unit)
  have a := (show Nat.Coprime 41 47 by decide).mul_dvd_of_dvd_of_dvd h41 (h47 (le_trans hi (by decide)))
  have b := (show Nat.Coprime 53 71 by decide).mul_dvd_of_dvd_of_dvd
    (h53 (le_trans (by decide) lo) (le_trans hi (by decide))) h71
  have c := (show Nat.Coprime 83 89 by decide).mul_dvd_of_dvd_of_dvd
    (h83 (le_trans hi (by decide))) (h89 lo (le_trans hi (by decide)))
  have ab := (show Nat.Coprime (41*47) (53*71) by decide +kernel).mul_dvd_of_dvd_of_dvd a b
  exact (show Nat.Coprime (41*47*(53*71)) (83*89) by decide +kernel).mul_dvd_of_dvd_of_dvd ab c

namespace SevenGap

def stride : ℕ := 261967203959

private theorem spacing {D a b z n : ℕ}
    (cp : Nat.Coprime D 17) (cq : Nat.Coprime (D*17) 23) (za : a ≤ z) (zb : b ≤ z)
    (mz : D ∣ z) (az : 17 ∣ z-a) (bz : 23 ∣ z-b)
    (lo : z < n) (mult : D ∣ n) (ha : 17 ∣ n-a) (hb : 23 ∣ n-b) :
    D*17*23 ∣ n-z := by
  have x := Nat.dvd_sub mult mz
  have y : 17 ∣ n-z := by
    rw [show n-z = (n-a)-(z-a) by clear * - za lo; omega]
    exact Nat.dvd_sub ha az
  have w : 23 ∣ n-z := by
    rw [show n-z = (n-b)-(z-b) by clear * - zb lo; omega]
    exact Nat.dvd_sub hb bz
  have xy := cp.mul_dvd_of_dvd_of_dvd x y
  exact cq.mul_dvd_of_dvd_of_dvd xy w

def witness (n m t : ℕ) : Bool :=
  decide (n%2 ≠ t^3%2 ∧ m%6 = 3 ∧ n ≡ t^3 [MOD m] ∧
    m^3+27*m+36*t^3 ≤ 36*n ∧ 18*n ≤ m^3+9*m+18*t^3)

/-- Fuel bounds the work per row. Running out with a candidate left fails. -/
def scanStep (step stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,z,_ => decide (stop ≤ z+step)
  | f+1,z,w => if stop ≤ z+step then true else
      witness (z+step) (w%2097152) (w/2097152%1048576) &&
        scanStep step stop f (z+step) (w/2199023255552)

theorem scanStep_sound {step stop n : ℕ} (hi : n < stop) (f z w : ℕ)
    (ok : scanStep step stop f z w = true) (lo : z < n) (dvd : step ∣ n-z) :
    IsSumCubes 7 n := by
  induction f generalizing z w with
  | zero =>
    simp only [scanStep,decide_eq_true_eq] at ok
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dvd
    omega
  | succ f ih =>
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dvd
    rw [scanStep, ite_eq_right (by omega), Bool.and_eq_true] at ok
    by_cases hit : n = z+step
    · have h := ok.1
      rw [← hit, witness, decide_eq_true_eq] at h
      exact isSumCubes_seven_of_opposite_cube h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    apply ih _ _ ok.2 (by omega)
    rw [← Nat.sub_sub]
    exact Nat.dvd_sub dvd (dvd_refl _)

abbrev scan := scanStep stride

theorem scan_sound {stop n : ℕ} (hi : n < stop) (f z w : ℕ)
    (ok : scan stop f z w = true) (lo : z < n) (dvd : stride ∣ n-z) :
    IsSumCubes 7 n := scanStep_sound hi f z w ok lo dvd

def start (i : ℕ) := (i+2)^3+1290741

def rowFor (D low high fuel i w : ℕ) : Bool :=
  let z := w%1152921504606846976
  decide (low ≤ start i ∧ start (i+1) ≤ high+1 ∧
    start (i+1) ≤ (i+2)^3+1488639000001 ∧
    (i+1)^3+1816413036043 ≤ (i+2)^3+1008726541952 ∧
    start (i+1) ≤ (i+1)^3+3686601000001 ∧
    (i+2)^3 ≤ z ∧ (i+1)^3 ≤ z ∧ z ≤ i^3+3686601000000 ∧
    D ∣ z ∧ 17 ∣ z-(i+2)^3 ∧ 23 ∣ z-(i+1)^3) &&
  scanStep (D*17*23) (start (i+1)) fuel z (w/1152921504606846976)

theorem rowFor_sound {D low high fuel i w n : ℕ}
    (rule : ∀ {x}, low ≤ x → x ≤ high → ¬ IsSumCubes 7 x → D ∣ x)
    (cp : Nat.Coprime D 17) (cq : Nat.Coprime (D*17) 23)
    (ok : rowFor D low high fuel i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n := by
  simp only [rowFor,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,c,d,e,za,zb,upper,mz,az,bz⟩,pass⟩ := ok
  by_contra bad
  have mult := rule (a.trans lo) (by omega) bad
  apply bad
  apply seven_bridge_of_gap (i := i) lo (by omega) d (by omega)
  intro top ha hb
  have gt := upper.trans_lt top
  exact scanStep_sound hi _ _ _ pass gt (spacing cp cq za zb mz az bz gt mult ha hb)

abbrev row := rowFor 669992849 261380694067733991 310994248459559808 2
abbrev outerRow := rowFor 601857983 296819966329950488 351420227521000000 4

theorem row_sound {i w n : ℕ} (ok : row i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n :=
  rowFor_sound seven_sliding_multiple (by decide) (by decide) ok lo hi

theorem outerRow_sound {i w n : ℕ} (ok : outerRow i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n :=
  rowFor_sound seven_outer_multiple (by decide) (by decide) ok lo hi

/-- Past the 17 window, only the second remainder must be divisible
by 23. The check on z ensures the scan also covers the overflow. -/
def wideRow (D low high fuel i w : ℕ) : Bool :=
  let z := w%1152921504606846976
  decide (low ≤ start i ∧ start (i+1) ≤ high+1 ∧
    (i+1)^3+1816413036043 ≤ (i+2)^3+1008726541952 ∧
    start (i+1) ≤ (i+1)^3+3686601000001 ∧
    (i+1)^3 ≤ z ∧ z ≤ i^3+3686601000000 ∧ z ≤ (i+2)^3+1488639000000 ∧
    D ∣ z ∧ 23 ∣ z-(i+1)^3) &&
  scanStep (D*23) (start (i+1)) fuel z (w/1152921504606846976)

theorem wideRow_sound {D low high fuel i w n : ℕ}
    (rule : ∀ {x}, low ≤ x → x ≤ high → ¬ IsSumCubes 7 x → D ∣ x)
    (cp : Nat.Coprime D 23) (ok : wideRow D low high fuel i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n := by
  simp only [wideRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,c,d,zb,upper,cut,mz,bz⟩,pass⟩ := ok
  by_contra bad
  have mult := rule (a.trans lo) (by omega) bad
  let z := w%1152921504606846976
  have solve (gt : z < n) (hb : 23 ∣ n-(i+1)^3) : IsSumCubes 7 n := by
    have rem : 23 ∣ n-z := by
      change (i+1)^3 ≤ z at zb
      rw [show n-z = (n-(i+1)^3)-(z-(i+1)^3) by clear * - gt zb; omega]
      exact Nat.dvd_sub hb bz
    exact scanStep_sound hi _ _ _ pass gt (cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub mult mz) rem)
  apply bad
  by_cases inside : n ≤ (i+2)^3+1488639000000
  · apply seven_bridge_of_gap (i := i) lo inside c (by omega)
    exact fun top _ hb => solve (upper.trans_lt top) hb
  by_cases hb : 23 ∣ n-(i+1)^3
  · exact solve (cut.trans_lt (by omega)) hb
  exact ⟨i+1,n-(i+1)^3,by omega,isSumCubes_six_away_twenty_three hb (by omega) (by omega)⟩

abbrev transition := wideRow 601857983 296819966329950488 351420227521000000 60
abbrev sixPrime := wideRow 53565360487 350355822698119261 370192081651956051 1

theorem transition_sound {i w n : ℕ} (ok : transition i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n :=
  wideRow_sound seven_outer_multiple (by decide) ok lo hi

theorem sixPrime_sound {i w n : ℕ} (ok : sixPrime i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n :=
  wideRow_sound seven_six_prime_multiple (by decide) ok lo hi

/-- Decode one row per digit. Soundness does not require trusting the
radix or the generator since every decoded row must pass its own check. -/
def packed (test : ℕ → ℕ → Bool) (radix : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,w => w == 0
  | k+1,i,w => test i (w%radix) && packed test radix k (i+1) (w/radix)

theorem packed_sound {test : ℕ → ℕ → Bool}
    (sound : ∀ {i w n}, test i w = true → start i ≤ n → n < start (i+1) → IsSumCubes 7 n)
    (radix count i w : ℕ) (ok : packed test radix count i w = true) :
    ∀ n, start i ≤ n → n < start (i+count) → IsSumCubes 7 n := by
  induction count generalizing i w with
  | zero =>
    intro n lo hi
    simp only [Nat.add_zero] at hi
    omega
  | succ k ih =>
    rw [packed,Bool.and_eq_true] at ok
    intro n lo hi
    by_cases lt : n < start (i+1)
    · exact sound ok.1 lo lt
    rw [show i+k.succ = i+1+k by omega] at hi
    exact ih _ _ ok.2 n (by omega) hi

def check (stop : ℕ) : ℕ → List ℕ → Bool
  | i,[] => decide (stop ≤ i)
  | i,w::ws => row i w && check stop (i+1) ws

theorem check_sound {stop i : ℕ} (ws : List ℕ) (ok : check stop i ws = true) :
    ∀ n, start i ≤ n → n < start stop → IsSumCubes 7 n := by
  induction ws generalizing i with
  | nil =>
    simp only [check,decide_eq_true_eq] at ok
    intro n lo hi
    have : start stop ≤ start i :=
      Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right ok 2) 3) _
    omega
  | cons w ws ih =>
    rw [check,Bool.and_eq_true] at ok
    intro n lo hi
    by_cases lt : n < start (i+1)
    · exact row_sound ok.1 lo lt
    exact ih ok.2 n (by omega) hi

end SevenGap
end ClassicalNumberTheory
