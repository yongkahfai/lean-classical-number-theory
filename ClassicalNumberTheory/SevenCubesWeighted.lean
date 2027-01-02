module

public import ClassicalNumberTheory.SevenCubesTail
public import ClassicalNumberTheory.RegularTernary
public import ClassicalNumberTheory.CubeIdentity

/-! Unequal centres for three pairs of cubes. -/

@[expose] public section

namespace ClassicalNumberTheory

private theorem pair_at (a x : ℕ) (h : x ≤ a) :
    IsSumCubes 2 (2*a^3 + 6*a*x^2) := by
  rw [← cube_add_cube_sub a x h]
  exact (isSumCubes_one_cube _).add (isSumCubes_one_cube _)

/-- Three pairs centred at A, bA and cA. -/
theorem isSumCubes_six_weighted {A b c x y z : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c)
    (bound : x^2 + b*y^2 + c*z^2 ≤ A^2) :
    IsSumCubes 6 (2*(1+b^3+c^3)*A^3 + 6*A*(x^2+b*y^2+c*z^2)) := by
  have hy := Nat.mul_le_mul_right (y^2) hb
  have hz := Nat.mul_le_mul_right (z^2) hc
  have le {u : ℕ} (h : u^2 ≤ A^2) := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp h
  have hx := pair_at A x (le (by omega))
  have py := pair_at (b*A) y ((le (by omega)).trans (Nat.le_mul_of_pos_left A hb))
  have pz := pair_at (c*A) z ((le (by omega)).trans (Nat.le_mul_of_pos_left A hc))
  convert (hx.add py).add pz using 1
  ring

/-- Each branch specifies the baseline and the exact obstruction for
its regular ternary form. -/
def WeightedForm (d k : ℕ) : Prop :=
  (d = 20 ∧ ¬ ∃ i j : ℕ, k = 4^i*(16*j+14)) ∨
  (d = 72 ∧ ¬ ∃ i j : ℕ, k = 4^i*(16*j+10))

theorem isSumCubes_seven_weighted {d k A : ℕ} (t : ℕ) (form : WeightedForm d k)
    (bound : k ≤ A^2) : IsSumCubes 7 (t^3 + (d*A^3 + 6*A*k)) := by
  refine ⟨t,_,rfl,?_⟩
  rcases form with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨x,y,z,eq⟩ := (regular_1_1_2_iff k).mpr h
    have e : k = x.natAbs^2 + 1*y.natAbs^2 + 2*z.natAbs^2 := by
      apply Int.ofNat_injective
      simpa [sq_abs] using eq.symm
    rw [e] at bound ⊢
    exact isSumCubes_six_weighted (by decide) (by decide) bound
  · obtain ⟨x,y,z,eq⟩ := (regular_1_2_3_iff k).mpr h
    have e : k = x.natAbs^2 + 2*y.natAbs^2 + 3*z.natAbs^2 := by
      apply Int.ofNat_injective
      simpa [sq_abs] using eq.symm
    rw [e] at bound ⊢
    exact isSumCubes_six_weighted (by decide) (by decide) bound

private theorem distinct_core {x y : ℕ} (hx : x%4 ≠ 0) (hy : y%4 ≠ 0) (ne : x ≠ y)
    (i u : ℕ) : 4^i*x ≠ 4^u*y := by
  induction i generalizing u with
  | zero =>
    cases u with
    | zero => simpa using ne
    | succ u => rw [pow_zero,one_mul,pow_succ',mul_assoc]; omega
  | succ i ih =>
    cases u with
    | zero => rw [pow_zero,one_mul,pow_succ',mul_assoc]; omega
    | succ u =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc 4]
      exact fun eq => ih u (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) eq)

/-- Removing common factors of four leaves distinct residues modulo 16. -/
theorem weightedForm_cases (k : ℕ) : WeightedForm 20 k ∨ WeightedForm 72 k := by
  by_cases bad : ∃ i j : ℕ, k = 4^i*(16*j+14)
  · refine .inr (.inr ⟨rfl,?_⟩)
    obtain ⟨i,j,rfl⟩ := bad
    rintro ⟨u,v,h⟩
    exact distinct_core (x := 16*j+14) (y := 16*v+10) (by omega) (by omega) (by omega) i u h
  exact .inl (.inl ⟨rfl,bad⟩)

/-- At least one of two targets separated by 52A³ is represented. -/
theorem seven_weighted_pair {A k : ℕ} (t : ℕ) (bound : k ≤ A^2) :
    IsSumCubes 7 (t^3 + (20*A^3 + 6*A*k)) ∨
    IsSumCubes 7 (t^3 + (72*A^3 + 6*A*k)) := by
  rcases weightedForm_cases k with h | h
  · exact .inl (isSumCubes_seven_weighted t h bound)
  · exact .inr (isSumCubes_seven_weighted t h bound)

/-- Combining both forms with Legendre gives at least two successes
among the three choices of baseline, with the same A, k and t. -/
theorem seven_weighted_triple {A k : ℕ} (t : ℕ) (bound : k ≤ A^2) :
    let P := fun d => IsSumCubes 7 (t^3 + (d*A^3 + 6*A*k))
    (P 6 ∧ P 20) ∨ (P 6 ∧ P 72) ∨ (P 20 ∧ P 72) := by
  dsimp only
  by_cases bad : ∃ i j : ℕ, k = 4^i*(8*j+7)
  · obtain ⟨i,j,rfl⟩ := bad
    refine .inr (.inr ⟨isSumCubes_seven_weighted t (.inl ⟨rfl,?_⟩) bound,
      isSumCubes_seven_weighted t (.inr ⟨rfl,?_⟩) bound⟩)
    · rintro ⟨u,v,h⟩
      exact distinct_core (x := 8*j+7) (y := 16*v+14) (by omega) (by omega) (by omega) i u h
    · rintro ⟨u,v,h⟩
      exact distinct_core (x := 8*j+7) (y := 16*v+10) (by omega) (by omega) (by omega) i u h
  have six : IsSumCubes 7 (t^3 + (6*A^3 + 6*A*k)) := by
    obtain ⟨x,y,z,eq⟩ := (legendre_sum_three_squares_iff k).mpr bad
    rw [eq] at bound ⊢
    rw [show 6*A^3 + 6*A*(x^2+y^2+z^2) = 6*A*(A^2+(x^2+y^2+z^2)) by ring]
    exact ⟨t,_,rfl,isSumCubes_six_of_sum_sq A x y z bound⟩
  rcases seven_weighted_pair t bound with h | h
  · exact .inl ⟨six,h⟩
  · exact .inr (.inl ⟨six,h⟩)

/-- A single congruence forces an odd quotient, allowed by both forms. -/
theorem isSumCubes_seven_weighted_window {n d A t : ℕ} (pos : 0 < A)
    (choice : d = 20 ∨ d = 72)
    (lo : t^3 + d*A^3 + 6*A ≤ n) (hi : n ≤ t^3 + (d+6)*A^3)
    (res : t^3 + d*A^3 + 6*A ≡ n [MOD 12*A]) : IsSumCubes 7 n := by
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' lo).mp res
  have eq : n = t^3 + (d*A^3 + 6*A*(2*j+1)) := by
    rw [← Nat.sub_add_cancel lo,hj]
    ring
  have bound : 2*j+1 ≤ A^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*A by omega)
    linarith only [eq,hi]
  rw [eq]
  apply isSumCubes_seven_weighted t _ bound
  have odd (c : ℕ) : ¬ ∃ i b : ℕ, 2*j+1 = 4^i*(16*b+2*c) := by
    rintro ⟨i,b,h⟩
    rw [mul_add, ← mul_assoc, ← mul_assoc] at h
    ring_nf at h
    omega
  rcases choice with rfl | rfl
  · exact .inl ⟨rfl,odd 7⟩
  · exact .inr ⟨rfl,odd 5⟩

def HasWeightedWindow (n : ℕ) : Prop :=
  ∃ A t d k : ℕ, WeightedForm d k ∧ k ≤ A^2 ∧ n = t^3 + (d*A^3 + 6*A*k)

/-- Both unequal-centre tests may be removed from the remaining cases. -/
theorem seven_classification_iff_weighted :
    (∀ n, IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions) ↔
    (∀ n, SevenRemaining n → ¬ HasWeightedWindow n → IsSumCubes 7 n) := by
  rw [seven_classification_iff_scaled]
  constructor
  · exact fun all n h _ => all n h
  intro tail n h
  by_cases win : HasWeightedWindow n
  · obtain ⟨A,t,d,k,form,bound,rfl⟩ := win
    exact isSumCubes_seven_weighted t form bound
  exact tail n h win

end ClassicalNumberTheory
