module

public import ClassicalNumberTheory.SevenCubesWide
public import ClassicalNumberTheory.CubeRootMod

/-!
# Cube ascent with a second choice

Scaling a k-cube interval by p³ and adding one cube gives an interval
for k+1 cubes away from multiples of p. When the greedy residual hits
a multiple of p, try the preceding cube. The price is a two-step gap.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- Multiply all k bases by the same factor. -/
theorem IsSumCubes.scale {k n : ℕ} (h : IsSumCubes k n) (b : ℕ) :
    IsSumCubes k (b^3*n) := by
  induction k generalizing n with
  | zero => simp [(isSumCubes_zero_iff _).mp h, isSumCubes_zero_iff]
  | succ k ih =>
    obtain ⟨x, y, rfl, hy⟩ := (isSumCubes_succ_iff _ _).mp h
    exact ⟨b*x, b^3*y, by ring, ih hy⟩

/-- One cube fixes the residue modulo p³. In the worst case its base is p³-1. -/
theorem IsSumCubes.prime_ascent {k L H p n : ℕ}
    (h : ∀ a, L ≤ a → a ≤ H → IsSumCubes k a)
    (hp : Nat.Prime p) (h3 : p % 3 = 2) (hn : ¬ p ∣ n)
    (hl : p^3*L + (p^3-1)^3 ≤ n) (hu : n ≤ p^3*H) : IsSumCubes (k+1) n := by
  obtain ⟨d, hd, hr⟩ := exists_cube_root_mod_prime_pow hp h3 3 hn
  have small := Nat.pow_le_pow_left (show d ≤ p^3-1 by omega) 3
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' (show d^3 ≤ n by omega)).mp hr
  have pos := pow_pos hp.pos 3
  have low : L ≤ a := Nat.le_of_mul_le_mul_left (by omega) pos
  have high : a ≤ H := Nat.le_of_mul_le_mul_left (by omega) pos
  exact ⟨d, p^3*a, by omega, (h a low high).scale p⟩

/-- If the second interval excludes some residues, it suffices that the
two consecutive remainders cannot both be excluded. -/
theorem IsSumCubes.two_step_ascent {k L H U C : ℕ} (ok : ℕ → Prop)
    (base : ∀ a, L ≤ a → a ≤ H → IsSumCubes k a)
    (extra : ∀ a, H < a → a ≤ U → ok a → IsSumCubes k a)
    (avoid : ∀ i a, ¬ ok a → ok (a + (3*i^2 + 3*i + 1)))
    (range : L ≤ H) (gap : 6*(C-1)^2 + L + 1 ≤ U)
    (n : ℕ) (lo : L ≤ n) (hi : n ≤ C^3 + H) : IsSumCubes (k+1) n := by
  by_cases small : n ≤ H
  · exact (base n lo small).succ
  by_cases top : C^3 + L ≤ n
  · exact ⟨C, n-C^3, by omega, base _ (by omega) (by omega)⟩
  obtain ⟨i, h1, h2⟩ := exists_cube_bracket (D := n-L) (by omega)
  have lim : i+1 < C := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have dist : (i+2)^3 = i^3 + 6*(i+1)^2 + 2 := by ring
  have step : (i+1)^3 = i^3 + (3*i^2 + 3*i + 1) := by ring
  have := Nat.pow_le_pow_left (show i+1 ≤ C-1 by omega) 2
  let a := n - (i+1)^3
  have eq : n = (i+1)^3 + a := by unfold a; omega
  have low : L ≤ a := by unfold a; omega
  have high : a + (3*i^2 + 3*i + 1) ≤ U := by omega
  by_cases easy : a ≤ H
  · exact ⟨i+1, a, eq, base _ low easy⟩
  by_cases good : ok a
  · exact ⟨i+1, a, eq, extra _ (by omega) (by omega) good⟩
  exact ⟨i, a + (3*i^2 + 3*i + 1), by omega, extra _ (by omega) high (avoid i a good)⟩

theorem isSumCubes_six_1290741_4128083227 :
    ∀ n, 1290741 ≤ n → n ≤ 4128083227 → IsSumCubes 6 n :=
  IsSumCubes.ascent_of_le (c := 1603) isSumCubes_five_1290741_9000000 (by norm_num)

theorem isSumCubes_six_away_eleven {n : ℕ} (hn : ¬ 11 ∣ n)
    (hl : 4070613271 ≤ n) (hu : n ≤ 11979000000) : IsSumCubes 6 n :=
  IsSumCubes.prime_ascent isSumCubes_five_1290741_9000000 (by decide) (by decide) hn hl hu

private theorem skip_eleven (i a : ℕ) (h : ¬ ¬ 11 ∣ a) :
    ¬ 11 ∣ a + (3*i^2 + 3*i + 1) := by
  have check : ∀ j : Fin 11, ¬ 11 ∣ 3*j.val^2 + 3*j.val + 1 := by decide +kernel
  intro hd
  have gap := (Nat.dvd_add_right (not_not.mp h)).mp hd
  have he := Nat.mod_modEq i 11
  have hmod := (((he.pow 2).mul_left 3).add (he.mul_left 3)).add_right 1
  exact check ⟨i%11, Nat.mod_lt _ (by decide)⟩
    (Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr gap)))

theorem isSumCubes_seven_two_step (n : ℕ) (lo : 455 ≤ n) (hi : n ≤ 89198919315227) :
    IsSumCubes 7 n := by
  by_cases small : n ≤ 1290741
  · exact isSumCubes_seven_finite n lo (by omega)
  exact IsSumCubes.two_step_ascent (C := 44680) (U := 11979000000) (fun a => ¬ 11 ∣ a)
    isSumCubes_six_1290741_4128083227
    (fun _ h h' ha => isSumCubes_six_away_eleven ha (by omega) h')
    skip_eleven (by decide) (by decide) n (by omega) hi

theorem isSumCubes_seven_iff_two_step (n : ℕ) (hi : n ≤ 89198919315227) :
    IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions := by
  by_cases h : n ≤ 454
  · exact isSumCubes_seven_iff_le_454 n h
  · refine iff_of_true (isSumCubes_seven_two_step n (by omega) hi) ?_
    simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton]
    omega

end ClassicalNumberTheory
