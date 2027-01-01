module

public import ClassicalNumberTheory.SevenCubesCertificates

/-!
# A periodic coverage invariant for the seven-cube sieve

Siksek (2016), §7, Lemma 7.1 and Algorithm 2. Work with inclusive integer
intervals. A stage can overestimate the remaining bad set. At each lift we
only check translates of the surviving intervals. Local windows are periodic,
but a rational neighborhood may only discharge a leaf at the final modulus.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- A list of closed intervals containing all residues still to be checked. -/
def InCubeGaps (gaps : List (ℕ × ℕ)) (x : ℕ) : Prop :=
  ∃ I ∈ gaps, I.1 ≤ x ∧ x ≤ I.2

/-- At period D, everything outside the listed gaps has a valid witness
at the final modulus M. This permits conservative rounding of gaps. -/
def CubeStage (L U M b D : ℕ) (gaps : List (ℕ × ℕ)) : Prop :=
  ∀ t < M, SiksekAt L U M b t ∨ InCubeGaps gaps (t % D)

theorem CubeStage.start (L U M b D : ℕ) (hd : 0 < D) :
    CubeStage L U M b D [(0,D-1)] := by
  intro t _
  have := Nat.mod_lt t hd
  exact .inr ⟨_, List.mem_singleton.mpr rfl, Nat.zero_le _, by dsimp; omega⟩

/-- Lift each surviving interval by all p translates. No primality or
disjointness assumption is needed. -/
theorem CubeStage.lift {L U M b D p : ℕ} {old new : List (ℕ × ℕ)}
    (prev : CubeStage L U M b D old) (hd : 0 < D) (hp : 0 < p)
    (step : ∀ I ∈ old, ∀ k < p, ∀ t < M,
      I.1 + D*k ≤ t % (D*p) → t % (D*p) ≤ I.2 + D*k →
      SiksekAt L U M b t ∨ InCubeGaps new (t % (D*p))) :
    CubeStage L U M b (D*p) new := by
  intro t ht
  rcases prev t ht with good | ⟨I, hi, low, high⟩
  · exact .inl good
  let y := t % (D*p)
  have hy : y < D*p := Nat.mod_lt _ (Nat.mul_pos hd hp)
  have hk : y/D < p := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm])
  have eq : t % D + D*(y/D) = y := by
    have e := Nat.mod_add_div y D
    rw [show y % D = t % D from Nat.mod_mod_of_dvd t (dvd_mul_right D p)] at e
    exact e
  exact step I hi (y/D) hk t ht (by change _ ≤ y; omega) (by change y ≤ _; omega)

/-- Close a tower by checking only the remaining intervals at full period. -/
theorem CubeStage.finish {L U M b : ℕ} {gaps : List (ℕ × ℕ)}
    (stage : CubeStage L U M b M gaps)
    (last : ∀ I ∈ gaps, ∃ c : SiksekCert, c.check L U M b I.1 I.2 = true) :
    ∀ t < M, SiksekAt L U M b t := by
  intro t ht
  rcases stage t ht with good | gap
  · exact good
  rw [Nat.mod_eq_of_lt ht] at gap
  obtain ⟨I, hi, low, high⟩ := gap
  obtain ⟨c, hc⟩ := last I hi
  exact c.check_sound hc t low high

/-- A certificate for a translated gap. -/
inductive CubePatch where
  | keep
  | window (m : ℕ)
  | split (cut : ℕ) (left right : CubePatch)

def CubePatch.check (L U M b D : ℕ) (gaps : List (ℕ × ℕ)) :
    CubePatch → ℕ → ℕ → Bool
  | .keep, lo, hi => gaps.any fun I => decide (I.1 ≤ lo ∧ hi ≤ I.2)
  | .window m, lo, hi =>
    decide (m ∣ D) && (SiksekCert.window m).check L U M b lo hi
  | .split k left right, lo, hi =>
    decide (lo ≤ k ∧ k < hi) && left.check L U M b D gaps lo k &&
      right.check L U M b D gaps (k+1) hi

theorem CubePatch.sound {L U M b D lo hi t : ℕ} {gaps : List (ℕ × ℕ)} (c : CubePatch)
    (hc : c.check L U M b D gaps lo hi = true)
    (hl : lo ≤ t % D) (hu : t % D ≤ hi) :
    SiksekAt L U M b t ∨ InCubeGaps gaps (t % D) := by
  induction c generalizing lo hi with
  | keep =>
    simp only [check, List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨I, hI, h1, h2⟩ := hc
    exact .inr ⟨I, hI, h1.trans hl, hu.trans h2⟩
  | split k left right ihl ihr =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : t % D ≤ k
    · exact ihl hc.1.2 hl h
    · exact ihr hc.2 (by omega) hu
  | window m =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact .inl (SiksekCert.window_sound hc.2 hl hu (Nat.mod_mod_of_dvd t hc.1))

/-- Kernel-checkable lift. The caller supplies a patch for each interval and translate. -/
theorem CubeStage.checkedLift {L U M b D p : ℕ} {old new : List (ℕ × ℕ)}
    (prev : CubeStage L U M b D old) (hd : 0 < D) (hp : 0 < p)
    (patch : ℕ × ℕ → ℕ → CubePatch)
    (ok : (old.all fun I => (List.range p).all fun k =>
      (patch I k).check L U M b (D*p) new (I.1 + D*k) (I.2 + D*k)) = true) :
    CubeStage L U M b (D*p) new := by
  apply prev.lift hd hp
  intro I hi k hk t _ hl hu
  simp only [List.all_eq_true, List.mem_range] at ok
  exact (patch I k).sound (ok I hi k hk) hl hu

/-- First window beyond the original T1.3.1 cutoff. The candidate d can
range from 0 through 17601. Both target parities are allowed. -/
theorem isSumCubes_seven_window_60063 {n d : ℕ}
    (hl : 11686266487505 ≤ n) (hu : n ≤ 12037839703891)
    (hd : d ≤ 17601) (hp : n % 2 ≠ d^3 % 2)
    (hc : n ≡ d^3 [MOD 60063]) : IsSumCubes 7 n := by
  apply isSumCubes_seven_of_opposite_cube hp (by decide) hc
  · have := Nat.pow_le_pow_left hd 3
    omega
  · omega

/-- First window beyond the wider finite cutoff. The candidate d can
range from 0 through 27001. Both target parities are allowed. -/
theorem isSumCubes_seven_window_90339 {n d : ℕ}
    (hl : 40892468475485 ≤ n) (hu : n ≤ 40959375979345)
    (hd : d ≤ 27001) (hp : n % 2 ≠ d^3 % 2)
    (hc : n ≡ d^3 [MOD 90339]) : IsSumCubes 7 n := by
  apply isSumCubes_seven_of_opposite_cube hp (by decide) hc
  · have := Nat.pow_le_pow_left hd 3
    omega
  · omega

end ClassicalNumberTheory
