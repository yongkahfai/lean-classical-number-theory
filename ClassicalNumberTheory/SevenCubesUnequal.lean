module

public import ClassicalNumberTheory.SevenCubesOverlap

/-! Overlap at unequal scales avoids the fixed modulus-nine restriction. -/

@[expose] public section

namespace ClassicalNumberTheory

theorem seven_overlap_mod_nine {n B t : ℕ} (h : t^3 ≡ n [MOD 18*B]) :
    n%9 = 0 ∨ n%9 = 1 ∨ n%9 = 8 := by
  have r := h.of_dvd (show 9 ∣ 18*B from dvd_mul_of_dvd_left (by decide) B)
  unfold Nat.ModEq at r
  rw [← r,Nat.pow_mod]
  have lt := Nat.mod_lt t (by decide : 0 < 9)
  interval_cases t%9 <;> decide

private theorem bad_residue {k c : ℕ} (h : ∃ i j : ℕ, k = 4^i*(16*j+2*c)) :
    k%8 = (2*c)%8 ∨ k%8 = 0 := by
  obtain ⟨i,j,rfl⟩ := h
  cases i with
  | zero => simp only [pow_zero,one_mul]; omega
  | succ i =>
    right
    rw [show 4^(i+1)*(16*j+2*c) = 8*(4^i*(8*j+c)) by ring]
    exact Nat.mul_mod_right _ _

/-- For B odd, 5(t+5B)² − 363B² cannot be the difference of
five times a 20 obstruction and a 72 obstruction. -/
theorem weightedForm_five {k l x B : ℕ} (odd : B%2 = 1)
    (eq : 5*k + 363*B^2 = l + 5*x^2) : WeightedForm 20 k ∨ WeightedForm 72 l := by
  by_cases bad : ∃ i j : ℕ, k = 4^i*(16*j+14)
  · refine .inr (.inr ⟨rfl,?_⟩)
    intro other
    have hk := bad_residue (c := 7) bad
    have hl := bad_residue (c := 5) other
    have sq : B^2%8 = 1 := by
      rw [Nat.pow_mod]
      have lt := Nat.mod_lt B (by decide : 0 < 8)
      rcases show B%8 = 1 ∨ B%8 = 3 ∨ B%8 = 5 ∨ B%8 = 7 by omega with a|a|a|a <;> rw [a]
    have sx : x^2%8 = 0 ∨ x^2%8 = 1 ∨ x^2%8 = 4 := by
      rw [Nat.pow_mod]
      have lt := Nat.mod_lt x (by decide : 0 < 8)
      interval_cases x%8 <;> decide
    omega
  exact .inl (.inl ⟨rfl,bad⟩)

private theorem split_target {a n A : ℕ} (pos : 0 < A)
    (res : a ≡ n [MOD 6*A]) (lo : a ≤ n) (hi : n ≤ a + 6*A^3) :
    ∃ k, k ≤ A^2 ∧ n = a + 6*A*k := by
  obtain ⟨k,h⟩ := (Nat.modEq_iff_dvd' lo).mp res
  refine ⟨k,?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*A by omega)
  rw [← h,show 6*A*A^2 = 6*A^3 by ring]
  omega

/-- Use the 20 form at scale 5B and the 72 form at scale B. -/
theorem isSumCubes_seven_unequal {n B t : ℕ} (odd : B%2 = 1)
    (res : t^3 + 2500*B^3 ≡ n [MOD 30*B])
    (lo : t^3 + 2500*B^3 ≤ n) (hi : n ≤ t^3 + 3250*B^3)
    (lo' : (t+10*B)^3 + 72*B^3 ≤ n) (hi' : n ≤ (t+10*B)^3 + 78*B^3) :
    IsSumCubes 7 n := by
  have r : (t+10*B)^3 + 72*B^3 ≡ n [MOD 6*B] := by
    have small := res.of_dvd (show 6*B ∣ 30*B by exact ⟨5,by ring⟩)
    rw [show 2500*B^3 = 1072*B^3 + 6*B*(238*B^2) by ring,← add_assoc] at small
    rw [show (t+10*B)^3 + 72*B^3 = t^3 + 1072*B^3 + 6*B*(5*t^2+50*t*B) by ring]
    simpa [Nat.ModEq] using small
  rw [show 30*B = 6*(5*B) by ring] at res
  obtain ⟨k,hk,ek⟩ := split_target (by omega) res lo (by linarith only [hi])
  obtain ⟨l,hl,el⟩ := split_target (by omega) r lo' (by omega)
  have eq : 5*k + 363*B^2 = l + 5*(t+5*B)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 6*B by omega)
    linarith only [ek,el]
  rcases weightedForm_five odd eq with h | h
  · rw [show n = t^3 + (20*(5*B)^3 + 6*(5*B)*k) by rw [ek]; ring]
    exact isSumCubes_seven_weighted t h hk
  rw [show n = (t+10*B)^3 + (72*B^3 + 6*B*l) by rw [el]; ring]
  exact isSumCubes_seven_weighted _ h hl

/-- A common band for thirty consecutive choices of t. -/
theorem isSumCubes_seven_unequal_band {B n i : ℕ} (big : 10000 ≤ B)
    (odd : B%2 = 1) (small : i < 30)
    (res : (4*B+i)^3 + 2500*B^3 ≡ n [MOD 30*B])
    (lo : 2818*B^3 ≤ n) (hi : n ≤ 2822*B^3) : IsSumCubes 7 n := by
  have a := Nat.pow_le_pow_left (show 4*B+i ≤ 5*B by omega) 3
  have b := Nat.pow_le_pow_left (show 14*B ≤ 4*B+i+10*B by omega) 3
  have c := Nat.pow_le_pow_left (show 1000*(4*B+i+10*B) ≤ 14003*B by omega) 3
  have p := Nat.zero_le (B^3)
  exact isSumCubes_seven_unequal odd res (by linarith only [lo,a,p])
    (by linarith only [hi,p,Nat.zero_le ((4*B+i)^3)]) (by linarith only [lo,c,p])
    (by linarith only [hi,b])

private theorem residues : ∀ r : Fin 90, ∃ i : Fin 30, ∃ j : Fin 3,
    ((4+i.val)^3 + 2500 + 30*j.val)%90 = r.val := by decide +kernel

/-- In every residue class modulo 90 there is a progression of step
90B represented throughout the band. The first term lies in the band. -/
theorem seven_unequal_all_residues {B r : ℕ} (big : 10000 ≤ B)
    (unit : B%90 = 1) (hr : r < 90) :
    ∃ a, 2818*B^3 ≤ a ∧ a < 2818*B^3 + 90*B ∧ a ≤ 2822*B^3 ∧ a%90 = r ∧
      ∀ n, 2818*B^3 ≤ n → n ≤ 2822*B^3 → a ≡ n [MOD 90*B] → IsSumCubes 7 n := by
  obtain ⟨i,j,h⟩ := residues ⟨r,hr⟩
  let w := (4*B+i.val)^3 + 2500*B^3 + 30*B*j.val
  have rw90 : w%90 = r := by
    have hb : B ≡ 1 [MOD 90] := unit
    have ht := (((hb.mul_left 4).add_right i.val).pow 3).add ((hb.pow 3).mul_left 2500)
    have hw := ht.add ((hb.mul_left 30).mul_right j.val)
    exact Eq.trans hw (by simpa using h)
  let L := 2818*B^3
  let a := L + (w + 90*B*L - L)%(90*B)
  have pos : 0 < 90*B := by omega
  have lt : a < L + 90*B := Nat.add_lt_add_left (Nat.mod_lt _ pos) L
  have low : L ≤ a := Nat.le_add_right _ _
  have bound : L + 90*B ≤ 2822*B^3 := by
    have p := Nat.mul_le_mul_right B (Nat.pow_le_pow_left big 2)
    unfold L
    linarith only [p,Nat.zero_le B]
  have eq : a ≡ w [MOD 90*B] := by
    have le : L ≤ w + 90*B*L := (Nat.le_mul_of_pos_left L pos).trans (Nat.le_add_left _ _)
    unfold a Nat.ModEq
    rw [Nat.add_mod_mod,Nat.add_sub_of_le le,Nat.add_mul_mod_self_left]
  refine ⟨a,low,lt,lt.le.trans bound,?_,?_⟩
  · exact Eq.trans (eq.of_dvd (dvd_mul_right 90 B)) rw90
  intro n lo hi hn
  have hsmall := (eq.symm.trans hn).of_dvd (show 30*B ∣ 90*B by exact ⟨3,by ring⟩)
  apply isSumCubes_seven_unequal_band big (by omega) i.isLt _ lo hi
  simpa [w,Nat.ModEq] using hsmall

/-- Consecutive roots 4B and 4B+1 give consecutive targets when B ≡ 1
modulo five. The two progressions share the same interval. -/
theorem seven_unequal_neighbors {B n : ℕ} (big : 10000 ≤ B)
    (odd : B%2 = 1) (five : B%5 = 1)
    (res : (4*B)^3 + 2500*B^3 ≡ n [MOD 30*B])
    (lo : 2818*B^3 ≤ n) (hi : n < 2822*B^3) :
    IsSumCubes 7 n ∧ IsSumCubes 7 (n+1) := by
  refine ⟨isSumCubes_seven_unequal_band (i := 0) big odd (by decide) res lo hi.le,
    isSumCubes_seven_unequal_band (i := 1) big odd (by decide) ?_ (by omega) hi⟩
  have eq : (4*B+1)^3 + 2500*B^3 =
      (4*B)^3 + 2500*B^3 + 1 + 30*B*(8*(B/5)+2) := by
    have h : B = 5*(B/5)+1 := by omega
    linear_combination (48*B)*h
  rw [eq]
  simpa [Nat.ModEq] using res.add_right 1

end ClassicalNumberTheory
