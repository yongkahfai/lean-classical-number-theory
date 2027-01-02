module

public import ClassicalNumberTheory.SevenCubesCoverage

/-!
# A conservative integer version of Siksek's Algorithm 1

Each proposal (m,l,h) describes a periodic window [l,h] modulo m.
Jump to the end of a matching window, or to the next proposed start.
Validate each deletion for both offsets. A malformed proposal, failed
check or exhausted step budget can leave extra gaps but cannot hide one.
-/

@[expose] public section

namespace ClassicalNumberTheory
namespace CubeSweep

abbrev Windows := List (ℕ × ℕ × ℕ)

/-- Inclusive end of the next block, and a proposed modulus (zero for a gap). -/
def jump (x limit : ℕ) : Windows → ℕ × ℕ
  | [] => (limit, 0)
  | (m,l,h) :: ws =>
    let r := x % m
    if l ≤ r ∧ r ≤ h then (min limit (x + (h-r)), m)
    else
      let next := if r < l then x + (l-r) else x + (m-r) + l
      let j := jump x limit ws
      if j.2 = 0 then (min j.1 (next-1), 0) else j

def valid (L U M D x y m : ℕ) : Bool :=
  decide (0 < m ∧ m ∣ D) &&
  (SiksekCert.window m).check L U M 0 x y &&
  (SiksekCert.window m).check L U M 1 x y

/-- Scan with a caller-supplied test for deleting an inclusive block. -/
def scan (check : ℕ → ℕ → ℕ → Bool) (ws : Windows) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, x, y => if x ≤ y then [(x,y)] else []
  | fuel+1, x, y =>
    if x ≤ y then
      let j := jump x y ws
      let rest := scan check ws fuel (j.1+1) y
      if check x j.1 j.2 then rest else (x,j.1) :: rest
    else []

theorem scan_sound {P : Prop} {t : ℕ} {check : ℕ → ℕ → ℕ → Bool}
    (safe : ∀ a b m, check a b m = true → a ≤ t → t ≤ b → P)
    (ws : Windows) (fuel x y : ℕ) (lo : x ≤ t) (hi : t ≤ y) :
    P ∨ InCubeGaps (scan check ws fuel x y) t := by
  induction fuel generalizing x with
  | zero =>
    rw [scan, ite_eq_left (lo.trans hi)]
    exact .inr ⟨_, List.mem_singleton.mpr rfl, lo, hi⟩
  | succ fuel ih =>
    rw [scan, ite_eq_left (lo.trans hi)]
    dsimp only
    let j := jump x y ws
    by_cases h : t ≤ j.1
    · split
      next ok => exact .inl (safe _ _ _ ok lo h)
      next => exact .inr ⟨_, List.mem_cons_self, lo, h⟩
    · have tail := ih (j.1+1) (by omega)
      split
      · exact tail
      · rcases tail with done | ⟨I, mem, low, high⟩
        · exact .inl done
        exact .inr ⟨I, List.mem_cons_of_mem _ mem, low, high⟩

/-- A single gap list works for both parities. -/
def gaps (L U M D : ℕ) := scan (valid L U M D)

theorem sound {L U M D t b : ℕ} (hb : b ≤ 1) (ws : Windows) (fuel x y : ℕ)
    (lo : x ≤ t % D) (hi : t % D ≤ y) :
    SiksekAt L U M b t ∨ InCubeGaps (gaps L U M D ws fuel x y) (t % D) := by
  refine scan_sound (check := valid L U M D) ?_ ws fuel x y lo hi
  intro a z m ok low high
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hd := Nat.mod_mod_of_dvd t ok.1.1.2
  rcases show b = 0 ∨ b = 1 by omega with rfl | rfl
  · exact SiksekCert.window_sound ok.1.2 low high hd
  · exact SiksekCert.window_sound ok.2 low high hd

theorem stage (L U M D : ℕ) (hd : 0 < D) (ws : Windows) (fuel : ℕ)
    {b : ℕ} (hb : b ≤ 1) :
    CubeStage L U M b D (gaps L U M D ws fuel 0 (D-1)) := by
  intro t _
  have := Nat.mod_lt t hd
  exact sound hb ws fuel _ _ (Nat.zero_le _) (by omega)

/-- Scan just the translates of surviving gaps when extending a period. -/
def lifted (L U M D p : ℕ) (old : List (ℕ × ℕ)) (ws : Windows) (fuel : ℕ) :=
  old.flatMap fun I => (List.range p).flatMap fun k =>
    gaps L U M (D*p) ws fuel (I.1+D*k) (I.2+D*k)

theorem lift {L U M b D p : ℕ} {old : List (ℕ × ℕ)}
    (prev : CubeStage L U M b D old) (hd : 0 < D) (hp : 0 < p)
    (hb : b ≤ 1) (ws : Windows) (fuel : ℕ) :
    CubeStage L U M b (D*p) (lifted L U M D p old ws fuel) := by
  apply prev.lift hd hp
  intro I hi k hk t _ lo hu
  rcases sound (L := L) (U := U) (M := M) hb ws fuel _ _ lo hu with good | ⟨J, hj, a, c⟩
  · exact .inl good
  right
  exact ⟨J, List.mem_flatMap.mpr ⟨I, hi, List.mem_flatMap.mpr
    ⟨k, List.mem_range.mpr hk, hj⟩⟩, a, c⟩

/-- First two moduli above the original 27-band cutoff, with common factor 7323. -/
def firstGaps : List (ℕ × ℕ) :=
  gaps 20005961234702905 22478000000000000 79139661 79139661
    [(739623,0,100000), (783561,0,93000)] 420 0 79139660

theorem firstGaps_size : firstGaps.length = 182 ∧
    (firstGaps.map fun I => I.2 + 1 - I.1).sum = 60317892 := by
  decide +kernel

end CubeSweep

/-- Conditional on the root avoiding the remaining gaps. No primality or
squarefreeness assumption is needed when the root is supplied. -/
theorem isSumCubes_seven_of_sweep {n t b : ℕ}
    (hl : 20005961234702905 ≤ n) (hu : n ≤ 22478000000000000)
    (ht : t < 79139661) (hn : n % 2 + b = 1) (hr : n ≡ (2*t+b)^3 [MOD 79139661])
    (outside : ¬ InCubeGaps CubeSweep.firstGaps t) : IsSumCubes 7 n := by
  have stage : CubeStage 20005961234702905 22478000000000000 79139661 b 79139661
      CubeSweep.firstGaps :=
    CubeSweep.stage _ _ _ _ (by decide) [(739623,0,100000), (783561,0,93000)] 420 (by omega)
  rcases stage t ht with good | gap
  · exact good.represent hr hn hl hu
  · rw [Nat.mod_eq_of_lt ht] at gap
    exact (outside gap).elim

end ClassicalNumberTheory
