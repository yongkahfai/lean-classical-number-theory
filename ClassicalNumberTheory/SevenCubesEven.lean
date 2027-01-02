module

public import ClassicalNumberTheory.SevenCubesCriterion
public import ClassicalNumberTheory.SevenCubesDescent
public import ClassicalNumberTheory.CubeIdentity

/-!
# Even targets with an even seventh cube

Use the paired cubes A ± x, A ± y, A ± z with m = 3A odd.
If n = 8t³ + m q, two residues of q modulo 8 make q/2 - A²
equal to 1 or 2 modulo 4. Legendre's obstruction then disappears.
This test only needs n modulo 8 and m modulo 4, independently of t.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- Allowed target residues for the even-cube test. -/
def EvenCubeResidue (r m : ℕ) : Prop :=
  r = 4 ∨ (r = 2 ∧ m % 4 = 3) ∨ (r = 6 ∧ m % 4 = 1)

private theorem quotient_residue {n m q t : ℕ} (hm : m % 6 = 3)
    (hr : EvenCubeResidue (n % 8) m) (eq : n = 8*t^3 + m*q) :
    q % 8 = 4 ∨ q % 8 = 6 := by
  have h : n % 8 = (m % 8 * (q % 8)) % 8 := by
    rw [eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, ← Nat.mul_mod]
  unfold EvenCubeResidue at hr
  rcases show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega with
    h1 | h1 | h1 | h1 <;> rw [h1] at h <;> omega

/-- An even seventh cube, with inclusive bounds on the six-cube remainder. -/
theorem isSumCubes_seven_even_window {n m t : ℕ}
    (hm : m % 6 = 3) (hr : EvenCubeResidue (n % 8) m)
    (ht : n ≡ 8*t^3 [MOD m])
    (lo : 2*m^3 + 72*t^3 ≤ 9*n) (hi : 9*n ≤ 4*m^3 + 72*t^3) :
    IsSumCubes 7 n := by
  let A := m / 3
  have ma : m = 3*A := by unfold A; omega
  have odd : A % 2 = 1 := by omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega : 8*t^3 ≤ n)).mp ht.symm
  have eq : n = 8*t^3 + m*q := by omega
  have res := quotient_residue hm hr eq
  have sq : A^2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases show A % 4 = 1 ∨ A % 4 = 3 by omega with h | h <;> rw [h]
  have low : 2*A^2 ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    rw [ma] at lo eq ⊢
    linarith
  have high : q ≤ 4*A^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    rw [ma] at hi eq ⊢
    linarith
  let k := q/2 - A^2
  have bound : k ≤ A^2 := by unfold k; omega
  have good : goodRes16 (k % 16) = true := by
    simp only [goodRes16, Bool.or_eq_true, beq_iff_eq]
    unfold k
    omega
  obtain ⟨x,y,z,hxyz⟩ := (legendre_sum_three_squares_iff k).mpr
    (not_four_pow_mul_of_goodRes16 good)
  have rep : IsSumCubes 6 (6*A*(A^2+k)) := by
    rw [hxyz] at bound ⊢
    exact isSumCubes_six_of_sum_sq A x y z bound
  refine (isSumCubes_succ_iff 6 n).mpr ⟨2*t, _, ?_, rep⟩
  rw [eq, ma, show q = 2*(A^2+k) by unfold k; omega]
  ring

/-- Use the same scaled root t for the two constructions. The odd cube
requires a half-period shift and the even cube uses t directly. -/
def SevenMixedAt (L U M r t : ℕ) : Prop :=
  SiksekAt L U M 1 ((t + M/2) % M) ∨
    ∃ m, m ∣ M ∧ m % 6 = 3 ∧ EvenCubeResidue r m ∧
      2*m^3 + 72*(t%m)^3 ≤ 9*L ∧ 9*U ≤ 4*m^3 + 72*(t%m)^3

theorem SevenMixedAt.represent {L U M t n : ℕ}
    (cover : SevenMixedAt L U M (n%8) t) (odd : M%2 = 1)
    (hn : n%2 = 0) (root : n ≡ 8*t^3 [MOD M])
    (hl : L ≤ n) (hu : n ≤ U) : IsSumCubes 7 n := by
  rcases cover with watson | ⟨m, hd, hm, hr, lo, hi⟩
  · have he : 2*((t+M/2)%M)+1 ≡ 2*t [MOD M] := by
      refine (((Nat.mod_modEq (t+M/2) M).mul_left 2).add_right 1).trans ?_
      rw [show 2*(t+M/2)+1 = 2*t+M by omega]
      simp [Nat.ModEq]
    apply watson.represent _ (by omega) hl hu
    rw [← show (2*t)^3 = 8*t^3 by ring] at root
    exact root.trans (he.pow 3).symm
  · exact isSumCubes_seven_even_window hm hr (siksek_root_of_dvd root hd) (by omega) (by omega)

/-- Different roots in a single period may use different constructions. -/
theorem isSumCubes_seven_of_mixed_cover {n L U M : ℕ} (hs : Squarefree M)
    (hp : ∀ p : ℕ, p.Prime → p ∣ M → p = 3 ∨ p % 6 = 5)
    (cover : ∀ t < M, SevenMixedAt L U M (n%8) t)
    (hn : n%2 = 0) (hl : L ≤ n) (hu : n ≤ U) : IsSumCubes 7 n := by
  obtain ⟨t, ⟨ht, hroot⟩, _⟩ := existsUnique_siksek_root hs hp n
  have odd : M % 2 = 1 := by
    by_contra h
    have := hp 2 Nat.prime_two (by omega)
    omega
  exact (cover t ht).represent odd hn hroot hl hu

/-- The descent cases never require the even residue 0 modulo 8. -/
theorem SevenTailCase.even_residues {n : ℕ} (kind : SevenTailCase n) (hn : n%2 = 0) :
    n%8 = 2 ∨ n%8 = 4 ∨ n%8 = 6 := by
  have no : ¬ 8 ∣ n := by
    rcases kind with free | ⟨p,e,hp,big,he,rfl⟩
    · exact free 2 Nat.prime_two
    have cop := (hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ 2 from
      fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)).symm
    have c : Nat.Coprime 8 (p^3) := (cop.pow_left 3).pow_right 3
    have check : ∀ x ∈ sevenCubeExceptions, ¬ 8 ∣ x := by decide +kernel
    exact fun h => check e he (c.dvd_of_dvd_mul_left h)
  omega

/-- A band beyond the previous cutoff. For example, m = 710007 works for
residues 2 and 4, and m = 710001 for residues 4 and 6. A small root
modulo the chosen m is still required. -/
theorem isSumCubes_seven_even_band {n m t : ℕ}
    (hl : 115128164368392425 ≤ n) (hu : n ≤ 159000000000000000)
    (hm : m % 6 = 3) (small : 710001 ≤ m) (large : m ≤ 710007)
    (hr : EvenCubeResidue (n%8) m) (ht : t ≤ 163000)
    (root : n ≡ 8*t^3 [MOD m]) : IsSumCubes 7 n := by
  apply isSumCubes_seven_even_window hm hr root
  · have := Nat.pow_le_pow_left ht 3
    have := Nat.pow_le_pow_left large 3
    omega
  · have := Nat.pow_le_pow_left small 3
    omega

end ClassicalNumberTheory
