module

public import ClassicalNumberTheory.SevenCubesLift

/-!
# Checking the sparse gaps between successive seventh bases

Sliding the search intervals adds the necessary divisors 41 and 59. A row stores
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

/-- Five outer primes must divide any failure throughout the table range.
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

namespace SevenGap

def stride : ℕ := 261967203959

private theorem spacing {a b z n : ℕ} (za : a ≤ z) (zb : b ≤ z)
    (mz : 669992849 ∣ z) (az : 17 ∣ z-a) (bz : 23 ∣ z-b)
    (lo : z < n) (mult : 669992849 ∣ n) (ha : 17 ∣ n-a) (hb : 23 ∣ n-b) :
    stride ∣ n-z := by
  have x := Nat.dvd_sub mult mz
  have y : 17 ∣ n-z := by
    rw [show n-z = (n-a)-(z-a) by clear * - za lo; omega]
    exact Nat.dvd_sub ha az
  have w : 23 ∣ n-z := by
    rw [show n-z = (n-b)-(z-b) by clear * - zb lo; omega]
    exact Nat.dvd_sub hb bz
  have xy := (show Nat.Coprime 669992849 17 by decide).mul_dvd_of_dvd_of_dvd x y
  exact (show Nat.Coprime (669992849*17) 23 by decide).mul_dvd_of_dvd_of_dvd xy w

def witness (n m t : ℕ) : Bool :=
  decide (n%2 ≠ t^3%2 ∧ m%6 = 3 ∧ n ≡ t^3 [MOD m] ∧
    m^3+27*m+36*t^3 ≤ 36*n ∧ 18*n ≤ m^3+9*m+18*t^3)

/-- Fuel bounds the work per row. Running out with a candidate left fails. -/
def scan (stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,z,_ => decide (stop ≤ z+stride)
  | f+1,z,w => if stop ≤ z+stride then true else
      witness (z+stride) (w%2097152) (w/2097152%1048576) &&
        scan stop f (z+stride) (w/2199023255552)

theorem scan_sound {stop n : ℕ} (hi : n < stop) (f z w : ℕ)
    (ok : scan stop f z w = true) (lo : z < n) (dvd : stride ∣ n-z) :
    IsSumCubes 7 n := by
  induction f generalizing z w with
  | zero =>
    simp only [scan,decide_eq_true_eq] at ok
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dvd
    omega
  | succ f ih =>
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dvd
    rw [scan, ite_eq_right (by omega), Bool.and_eq_true] at ok
    by_cases hit : n = z+stride
    · have h := ok.1
      rw [← hit, witness, decide_eq_true_eq] at h
      exact isSumCubes_seven_of_opposite_cube h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    apply ih _ _ ok.2 (by omega)
    rw [← Nat.sub_sub]
    exact Nat.dvd_sub dvd (dvd_refl _)

def start (i : ℕ) := (i+2)^3+1290741

def row (i w : ℕ) : Bool :=
  let z := w%1152921504606846976
  decide (261380694067733991 ≤ start i ∧ start (i+1) ≤ 310994248459559809 ∧
    start (i+1) ≤ (i+2)^3+1488639000001 ∧
    (i+1)^3+1816413036043 ≤ (i+2)^3+1008726541952 ∧
    start (i+1) ≤ (i+1)^3+3686601000001 ∧
    (i+2)^3 ≤ z ∧ (i+1)^3 ≤ z ∧ z ≤ i^3+3686601000000 ∧
    669992849 ∣ z ∧ 17 ∣ z-(i+2)^3 ∧ 23 ∣ z-(i+1)^3) &&
  scan (start (i+1)) 2 z (w/1152921504606846976)

theorem row_sound {i w n : ℕ} (ok : row i w = true)
    (lo : start i ≤ n) (hi : n < start (i+1)) : IsSumCubes 7 n := by
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,b,c,d,e,za,zb,upper,mz,az,bz⟩,pass⟩ := ok
  by_contra bad
  have mult := seven_sliding_multiple (a.trans lo) (by omega) bad
  apply bad
  apply seven_bridge_of_gap (i := i) lo (by omega) d (by omega)
  intro top ha hb
  have gt := upper.trans_lt top
  exact scan_sound hi _ _ _ pass gt (spacing za zb mz az bz gt mult ha hb)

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
