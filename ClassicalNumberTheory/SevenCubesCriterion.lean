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
theorem cube_near_rational {n M t a q : ℕ} (ht : n ≡ t^3 [MOD M])
    (hq : 0 < q) (hsize : 2*q^3*n ≤ M)
    (hr : 2*(q*t - a*M)^3 < M) (hl : 2*(a*M - q*t)^3 < M) :
    IsSumCubes 1 n := by
  have hmod : q^3*n ≡ (q*t)^3 [MOD M] := by
    rw [mul_pow]
    exact ht.mul_left _
  have hz : a*M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  rw [mul_assoc] at hsize
  rcases le_total (a*M) (q*t) with h | h
  · let d := q*t - a*M
    have hd : d ≡ q*t [MOD M] := by
      simpa [d] using Nat.ModEq.sub h (Nat.zero_le (q*t)) (Nat.ModEq.refl (q*t)) hz
    have he : q^3*n = d^3 :=
      (hmod.trans (hd.pow 3).symm).eq_of_lt_of_lt
        (by omega) (by unfold d; omega)
    have dvd : q^3 ∣ d^3 := ⟨n, he.symm⟩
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
    have he : q^3*n + d^3 ≡ 0 [MOD M] := by
      refine (hmod.add_right _).trans ?_
      exact hz'
    have small : q^3*n + d^3 < M := by unfold d; omega
    have eq := he.eq_of_lt_of_lt small (by omega)
    have hn : n = 0 := by
      by_contra hn
      have : 0 < q^3*n := Nat.mul_pos (pow_pos hq _) (Nat.pos_of_ne_zero hn)
      omega
    rw [hn]
    exact isSumCubes_one_cube 0

/-- An integer root within the strict radius around aM/q forces a cube. -/
theorem siksek_cube_near_rational {n M t a q : ℕ} (ht : n ≡ 8*t^3 [MOD M])
    (hq : 0 < q) (hsize : 2*q^3*n ≤ M)
    (hr : 16*(q*t - a*M)^3 < M) (hl : 16*(a*M - q*t)^3 < M) :
    IsSumCubes 1 n := by
  apply cube_near_rational (t := 2*t) (a := 2*a) _ hq hsize
  · rw [show q*(2*t) - 2*a*M = 2*(q*t-a*M) by
      rw [Nat.mul_sub]; ring_nf, mul_pow]
    linarith
  · rw [show 2*a*M - q*(2*t) = 2*(a*M-q*t) by
      rw [Nat.mul_sub]; ring_nf, mul_pow]
    linarith
  · rwa [mul_pow, show (2:ℕ)^3 = 8 by rfl]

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

/-- Offset zero uses an even final cube for odd targets. Offset one
uses an odd final cube for even targets. -/
def SiksekAt (L U M b t : ℕ) : Prop :=
  (∃ m, m ∣ M ∧ m % 6 = 3 ∧
    m^3 + 27*m + 36*(2*(t % m)+b)^3 ≤ 36*L ∧
    18*U ≤ m^3 + 9*m + 18*(2*(t % m)+b)^3) ∨
  (∃ a q, 0 < q ∧ 2*q^3*U ≤ M ∧
    2*(q*(2*t+b) - a*M)^3 < M ∧ 2*(a*M - q*(2*t+b))^3 < M)

/-- A single covered root suffices, even without a global covering theorem. -/
theorem SiksekAt.represent {n L U M b t : ℕ} (good : SiksekAt L U M b t)
    (root : n ≡ (2*t+b)^3 [MOD M]) (hn : n % 2 + b = 1)
    (hl : L ≤ n) (hu : n ≤ U) : IsSumCubes 7 n := by
  rcases good with ⟨m, hd, hm, low, high⟩ | ⟨a, q, hq, hsize, hr, hx'⟩
  · have reduced := (root.of_dvd hd).trans
      ((((Nat.mod_modEq t m).mul_left 2).add_right b).pow 3).symm
    apply isSumCubes_seven_of_opposite_cube _ hm reduced (by omega) (by omega)
    rw [Nat.pow_mod, show (2*(t%m)+b)%2 = b by omega]
    rcases show b = 0 ∨ b = 1 by omega with h | h <;> rw [h] <;> norm_num <;> omega
  · exact (cube_near_rational root hq
      ((Nat.mul_le_mul_left _ hu).trans hsize) hr hx').mono (by decide)

/-- A common modulus suffices for either parity. The offset shifts the
root by half a period before reduction to each divisor. -/
theorem isSumCubes_seven_of_offset_cover {n L U M b : ℕ} (hs : Squarefree M)
    (hp : ∀ p : ℕ, p.Prime → p ∣ M → p = 3 ∨ p % 6 = 5)
    (cover : ∀ t < M, SiksekAt L U M b t) (hn : n % 2 + b = 1)
    (hl : L ≤ n) (hu : n ≤ U) : IsSumCubes 7 n := by
  obtain ⟨x, ⟨hx, hroot⟩, _⟩ := existsUnique_siksek_root hs hp n
  have odd : M % 2 = 1 := by
    by_contra h
    have := hp 2 Nat.prime_two (by omega)
    omega
  obtain ⟨t, ht, he⟩ : ∃ t < M, 2*t+b ≡ 2*x [MOD M] := by
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
    · exact ⟨x, hx, by simp [Nat.ModEq]⟩
    · refine ⟨(x+M/2) % M, Nat.mod_lt _ (by omega), ?_⟩
      refine (((Nat.mod_modEq (x+M/2) M).mul_left 2).add_right 1).trans ?_
      rw [show 2*(x+M/2)+1 = 2*x+M by omega]
      simp [Nat.ModEq]
  have root : n ≡ (2*t+b)^3 [MOD M] := by
    refine hroot.trans ?_
    rw [← show (2*x)^3 = 8*x^3 by ring]
    exact (he.pow 3).symm
  exact (cover t ht).represent root hn hl hu

end ClassicalNumberTheory
