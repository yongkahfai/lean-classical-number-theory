module

public import ClassicalNumberTheory.SevenCubesEven
public import ClassicalNumberTheory.SevenCubesSweep

/-!
# Scanning a common period with two choices of parity

Watson windows use a half-period shift. Legendre windows use the original
root and the residue of the target modulo eight. Every deleted block
is checked independently of the proposed endpoints.
-/

@[expose] public section

namespace ClassicalNumberTheory
namespace CubeSweep

instance (r m : ℕ) : Decidable (EvenCubeResidue r m) := by
  unfold EvenCubeResidue
  infer_instance

def mixedCheck (L U M r x y m : ℕ) : Bool :=
  (SiksekCert.window m).check L U M 1 (x+M/2) (y+M/2) ||
    decide (m ∣ M ∧ m%6 = 3 ∧ EvenCubeResidue r m ∧ x/m = y/m ∧
      2*m^3 + 72*(y%m)^3 ≤ 9*L ∧ 9*U ≤ 4*m^3 + 72*(x%m)^3)

theorem mixedCheck_sound {L U M r x y m t : ℕ}
    (ok : mixedCheck L U M r x y m = true) (lo : x ≤ t) (hi : t ≤ y) :
    SevenMixedAt L U M r t := by
  simp only [mixedCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with odd | ⟨hd, hm, hr, eq, low, high⟩
  · have hd : m ∣ M := by
      simp only [SiksekCert.check, decide_eq_true_eq] at odd
      exact odd.1
    exact .inl (SiksekCert.window_sound odd (Nat.add_le_add_right lo _)
      (Nat.add_le_add_right hi _) (Nat.mod_mod_of_dvd _ hd).symm)
  · have mid : t/m = y/m := le_antisymm (Nat.div_le_div_right hi)
      (eq ▸ Nat.div_le_div_right lo : y/m ≤ t/m)
    have bounds : x%m ≤ t%m ∧ t%m ≤ y%m := by
      simp only [Nat.mod_eq_sub_mul_div, eq, mid]
      omega
    refine .inr ⟨m, hd, hm, hr, ?_, ?_⟩
    · have := Nat.pow_le_pow_left bounds.2 3
      omega
    · have := Nat.pow_le_pow_left bounds.1 3
      omega

theorem mixedScan_sound {L U M r t : ℕ} (ws : Windows) (fuel : ℕ) (ht : t < M) :
    SevenMixedAt L U M r t ∨
      InCubeGaps (scan (mixedCheck L U M r) ws fuel 0 (M-1)) t :=
  scan_sound (fun _ _ _ => mixedCheck_sound) ws fuel _ _ (Nat.zero_le _) (by omega)

/-- Zero is used only as a Watson-only control. -/
def mixedWindows (r : ℕ) : Windows :=
  [(1307499,653750,841608)] ++
    (if r = 4 ∨ r = 6 then [(690477,0,173766)] else []) ++
    (if r = 2 ∨ r = 4 then [(740391,0,146075)] else [])

def mixedGaps (r : ℕ) :=
  scan (mixedCheck 115128164368392425 124000000000000000 61452453 r)
    (mixedWindows r) 360 0 61452452

def gapStats (gs : List (ℕ × ℕ)) : ℕ × ℕ :=
  (gs.length, (gs.map fun I => I.2 + 1 - I.1).sum)

theorem mixedGaps_stats :
    gapStats (mixedGaps 0) = (48,52623080) ∧
    gapStats (mixedGaps 2) = (109,42241091) ∧
    gapStats (mixedGaps 4) = (144,31639385) ∧
    gapStats (mixedGaps 6) = (111,39379300) := by
  decide +kernel

private theorem period_squarefree : Squarefree (61452453 : ℕ) := by
  change Squarefree (3 * (47 * (59 * (83 * 89))) : ℕ)
  refine (Nat.squarefree_mul (by decide)).mpr ⟨by decide +kernel, ?_⟩
  refine (Nat.squarefree_mul (by decide)).mpr ⟨by decide +kernel, ?_⟩
  refine (Nat.squarefree_mul (by decide)).mpr ⟨by decide +kernel, ?_⟩
  exact (Nat.squarefree_mul (by decide)).mpr ⟨by decide +kernel, by decide +kernel⟩

private theorem period_primes (p : ℕ) (hp : p.Prime) (hd : p ∣ 61452453) :
    p = 3 ∨ p%6 = 5 := by
  change p ∣ 3 * (47 * (59 * (83 * 89))) at hd
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 47),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 59),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 83),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 89)] at hd
  omega

end CubeSweep
open CubeSweep

theorem isSumCubes_seven_of_mixed_scan {n t : ℕ}
    (lo : 115128164368392425 ≤ n) (hi : n ≤ 124000000000000000)
    (even : n%2 = 0) (ht : t < 61452453) (root : n ≡ 8*t^3 [MOD 61452453])
    (outside : ¬ InCubeGaps (mixedGaps (n%8)) t) : IsSumCubes 7 n := by
  have good : SevenMixedAt 115128164368392425 124000000000000000 61452453 (n%8) t :=
    (mixedScan_sound (mixedWindows (n%8)) 360 ht).resolve_right outside
  exact good.represent (by decide) even root lo hi

/-- No supplied root is required to constrain a possible failure. -/
theorem seven_even_failure_in_gaps {n : ℕ}
    (lo : 115128164368392425 ≤ n) (hi : n ≤ 124000000000000000)
    (even : n%2 = 0) (bad : ¬ IsSumCubes 7 n) :
    ∃! t, t < 61452453 ∧ n ≡ 8*t^3 [MOD 61452453] ∧ InCubeGaps (mixedGaps (n%8)) t := by
  obtain ⟨t, ⟨ht, root⟩, unique⟩ := existsUnique_siksek_root period_squarefree period_primes n
  refine ⟨t, ⟨ht, root, ?_⟩, fun s hs => unique s ⟨hs.1, hs.2.1⟩⟩
  by_contra h
  exact bad (isSumCubes_seven_of_mixed_scan lo hi even ht root h)

end ClassicalNumberTheory
