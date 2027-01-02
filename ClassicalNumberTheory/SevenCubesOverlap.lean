module

public import ClassicalNumberTheory.SevenCubesWeighted

/-! Align the two weighted constructions at a single target. -/

@[expose] public section

namespace ClassicalNumberTheory

private theorem square_res (x : ℕ) :
    x^2%8 = 0 ∨ x^2%8 = 1 ∨ x^2%8 = 4 := by
  rw [Nat.pow_mod]
  have h : x%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases x%8 <;> decide

private theorem half_square (x : ℕ) (h : x^2%4 = 0) : x^2 = 4*(x/2)^2 := by
  have even : x%2 = 0 := by
    rw [Nat.pow_mod] at h
    have b : x%4 < 4 := Nat.mod_lt _ (by decide)
    rcases show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega with a|a|a|a <;> rw [a] at h <;> norm_num at h <;> omega
  have eq : x = 2*(x/2) := by omega
  calc
    x^2 = (2*(x/2))^2 := congrArg (·^2) eq
    _ = _ := by ring

/-- The two exceptional sets cannot differ by x² − 3y² in this order.
A difference of 2 modulo 8 is impossible. When both exponents are
positive we can divide the entire equation by four. -/
private theorem incompatible (i j u v x y : ℕ) :
    4^i*(16*j+10) + 3*y^2 ≠ 4^u*(16*v+14) + x^2 := by
  induction i generalizing u x y with
  | zero =>
    intro eq
    have sx := square_res x
    have sy := square_res y
    cases u with
    | zero =>
      simp only [pow_zero,one_mul] at eq
      have hx := half_square x (by omega)
      have hy := half_square y (by omega)
      have := square_res (x/2)
      have := square_res (y/2)
      omega
    | succ u =>
      rw [pow_zero,one_mul,pow_succ' 4,mul_assoc] at eq
      have aux : 4^u*(16*v+14) = 2*(4^u*(8*v+7)) := by ring
      omega
  | succ i ih =>
    intro eq
    have sx := square_res x
    have sy := square_res y
    cases u with
    | zero =>
      rw [pow_zero,one_mul,pow_succ' 4,mul_assoc] at eq
      have aux : 4^i*(16*j+10) = 2*(4^i*(8*j+5)) := by ring
      omega
    | succ u =>
      rw [pow_succ' 4,pow_succ' 4,mul_assoc,mul_assoc 4] at eq
      have hx := half_square x (by omega)
      have hy := half_square y (by omega)
      apply ih u (x/2) (y/2)
      omega

theorem weightedForm_overlap {k l x y : ℕ} (eq : k + 3*y^2 = l + x^2) :
    WeightedForm 72 k ∨ WeightedForm 20 l := by
  by_cases h : ∃ i j : ℕ, k = 4^i*(16*j+10)
  · refine .inr (.inl ⟨rfl,?_⟩)
    obtain ⟨i,j,rfl⟩ := h
    rintro ⟨u,v,rfl⟩
    exact incompatible i j u v x y eq
  exact .inl (.inr ⟨rfl,h⟩)

private theorem extract {n B a : ℕ} (pos : 0 < B)
    (lo : a ≤ n) (hi : n ≤ a + 162*B^3) (res : a ≡ n [MOD 18*B]) :
    ∃ k, k ≤ (3*B)^2 ∧ n = a + 18*B*k := by
  obtain ⟨k,h⟩ := (Nat.modEq_iff_dvd' lo).mp res
  refine ⟨k,?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 18*B by omega)
  rw [← h,show 18*B*(3*B)^2 = 162*B^3 by ring]
  omega

/-- Every target in the overlap belonging to the indicated progression
has a representation, with no extra parity or ternary-form test. -/
theorem isSumCubes_seven_overlap {n B t : ℕ} (pos : 0 < B)
    (res : t^3 ≡ n [MOD 18*B])
    (lo : t^3 + 1944*B^3 ≤ n) (hi : n ≤ t^3 + 2106*B^3)
    (lo' : (t+6*B)^3 + 540*B^3 ≤ n) (hi' : n ≤ (t+6*B)^3 + 702*B^3) :
    IsSumCubes 7 n := by
  have left : t^3 + 1944*B^3 ≡ n [MOD 18*B] := by
    rw [show 1944*B^3 = 18*B*(108*B^2) by ring]
    simpa [Nat.ModEq] using res
  have right : (t+6*B)^3 + 540*B^3 ≡ n [MOD 18*B] := by
    rw [show (t+6*B)^3 + 540*B^3 = t^3 + 18*B*(t^2 + 6*B*t + 42*B^2) by ring]
    simpa [Nat.ModEq] using res
  obtain ⟨k,hk,ek⟩ := extract pos lo (by omega) left
  obtain ⟨l,hl,el⟩ := extract pos lo' (by omega) right
  have delta : k + 3*(5*B)^2 = l + (t+3*B)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 18*B by omega)
    linarith only [ek,el]
  rcases weightedForm_overlap delta with h | h
  · rw [show n = t^3 + (72*(3*B)^3 + 6*(3*B)*k) by rw [ek]; ring]
    exact isSumCubes_seven_weighted t h hk
  rw [show n = (t+6*B)^3 + (20*(3*B)^3 + 6*(3*B)*l) by rw [el]; ring]
  exact isSumCubes_seven_weighted _ h hl

/-- Uniform subinterval of the overlap. A single root in [11B/2,23B/4]
serves the entire progression throughout the band. -/
theorem isSumCubes_seven_overlap_band {n B t : ℕ} (pos : 0 < B)
    (lower : 11*B ≤ 2*t) (upper : 4*t ≤ 23*B)
    (res : t^3 ≡ n [MOD 18*B])
    (lo : 2163*B^3 ≤ n) (hi : n ≤ 2222*B^3) : IsSumCubes 7 n := by
  have a := Nat.pow_le_pow_left lower 3
  have b := Nat.pow_le_pow_left upper 3
  have c := Nat.pow_le_pow_left (show 23*B ≤ 2*(t+6*B) by omega) 3
  have d := Nat.pow_le_pow_left (show 4*(t+6*B) ≤ 47*B by omega) 3
  exact isSumCubes_seven_overlap pos res (by linarith only [lo,b,Nat.zero_le (B^3)])
    (by linarith only [hi,a,Nat.zero_le (B^3)])
    (by linarith only [lo,d,Nat.zero_le (B^3)])
    (by linarith only [hi,c,Nat.zero_le (B^3)])

end ClassicalNumberTheory
