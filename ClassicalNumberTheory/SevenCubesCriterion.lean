module

public import ClassicalNumberTheory.SevenCubesIdentity
public import ClassicalNumberTheory.SevenCubesRoot

/-!
# Siksek's multi-modulus criterion (Proposition 2.2)

Use integer root windows and cubed rational-neighborhood tests. The common
modulus may be any admissible multiple of the window moduli. Only integer
residues need covering. The near-rational case yields a perfect cube and
requires no parity hypothesis.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- An integer root within the strict radius around aM/q forces a cube. -/
theorem siksek_cube_near_rational {n M t a q : ℕ} (ht : n ≡ 8*t^3 [MOD M])
    (hq : 0 < q) (hsize : 2*q^3*n ≤ M)
    (hr : 16*(q*t - a*M)^3 < M) (hl : 16*(a*M - q*t)^3 < M) :
    IsSumCubes 1 n := by
  have hmod : q^3*n ≡ 8*(q*t)^3 [MOD M] := by
    rw [mul_pow, show 8*(q^3*t^3) = q^3*(8*t^3) by ring]
    exact ht.mul_left _
  have hz : a*M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  rw [mul_assoc] at hsize
  rcases le_total (a*M) (q*t) with h | h
  · let d := q*t - a*M
    have hd : d ≡ q*t [MOD M] := by
      simpa [d] using Nat.ModEq.sub h (Nat.zero_le (q*t)) (Nat.ModEq.refl (q*t)) hz
    have he : q^3*n = 8*d^3 :=
      (hmod.trans ((hd.pow 3).mul_left 8).symm).eq_of_lt_of_lt
        (by omega) (by unfold d; omega)
    rw [show 8*d^3 = (2*d)^3 by ring] at he
    have dvd : q^3 ∣ (2*d)^3 := ⟨n, he.symm⟩
    obtain ⟨c, hc⟩ := (Nat.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp dvd
    rw [hc, mul_pow] at he
    rw [Nat.mul_left_cancel (pow_pos hq 3) he]
    exact isSumCubes_one_cube _
  · let d := a*M - q*t
    have hd : q*t + d = a*M := Nat.add_sub_of_le h
    have hz' : (q*t)^3 + d^3 ≡ 0 [MOD M] := by
      have hsum : q*t + d ≡ 0 [MOD M] := hd ▸ hz
      have hprod := (hsum.mul_left (3*(q*t)*d)).symm.add (hsum.pow 3)
      simp only [mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_add, add_zero] at hprod
      have he : (q*t+d)^3 = 3*(q*t)*d*(q*t+d) + ((q*t)^3+d^3) := by ring
      rw [he] at hprod
      apply Nat.modEq_zero_iff_dvd.mpr
      simpa using hprod.symm
    have he : q^3*n + 8*d^3 ≡ 0 [MOD M] := by
      refine (hmod.add_right _).trans ?_
      simpa [mul_add] using hz'.mul_left 8
    have small : q^3*n + 8*d^3 < M := by unfold d; omega
    have eq := he.eq_of_lt_of_lt small (by omega)
    have hn : n = 0 := by
      by_contra hn
      have : 0 < q^3*n := Nat.mul_pos (pow_pos hq _) (Nat.pos_of_ne_zero hn)
      omega
    rw [hn]
    exact isSumCubes_one_cube 0

/-- A root residue covers the entire target interval via some divisor,
or lies in a rational neighborhood with small denominator. -/
def SiksekCover (L U M : ℕ) : Prop :=
  ∀ t < M,
    (∃ m, m ∣ M ∧ m % 6 = 3 ∧
      m^3 + 27*m + 288*(t % m)^3 ≤ 36*L ∧
      18*U ≤ m^3 + 9*m + 144*(t % m)^3) ∨
    (∃ a q, 0 < q ∧ 2*q^3*U ≤ M ∧
      16*(q*t - a*M)^3 < M ∧ 16*(a*M - q*t)^3 < M)

/-- Proposition 2.2, in a form requiring only integer inequalities. -/
theorem isSumCubes_seven_of_cover {n L U M : ℕ} (hs : Squarefree M)
    (hp : ∀ p : ℕ, p.Prime → p ∣ M → p = 3 ∨ p % 6 = 5)
    (cover : SiksekCover L U M) (hn : n % 2 = 1) (hl : L ≤ n) (hu : n ≤ U) :
    IsSumCubes 7 n := by
  obtain ⟨t, ⟨ht, hroot⟩, _⟩ := existsUnique_siksek_root hs hp n
  rcases cover t ht with ⟨m, hd, hm, low, high⟩ | ⟨a, q, hq, hsize, hr, hx⟩
  · exact isSumCubes_seven_of_root hn hm (siksek_root_of_dvd hroot hd) (by omega) (by omega)
  · exact (siksek_cube_near_rational hroot hq
      ((Nat.mul_le_mul_left _ hu).trans hsize) hr hx).mono (by decide)

end ClassicalNumberTheory
