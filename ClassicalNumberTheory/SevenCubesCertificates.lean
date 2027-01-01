module

public import ClassicalNumberTheory.SevenCubesCriterion

/-!
# Integer interval certificates for Siksek's criterion

A split at k covers [lo,k] and [k+1,hi]. A window must stay within a
single period of its modulus. A rational neighborhood is open at both
ends. Checking a tree costs work proportional to its size, independent
of how many residues its leaves cover.
-/

@[expose] public section

namespace ClassicalNumberTheory

/-- Witnesses for the residue interval passed to the verifier. -/
inductive SiksekCert where
  | window (m : ℕ)
  | near (a q : ℕ)
  | split (k : ℕ) (left right : SiksekCert)

/-- Boolean verifier with inclusive endpoints. Set b to 0 for odd targets, 1 for even targets. -/
def SiksekCert.check (L U M b : ℕ) : SiksekCert → ℕ → ℕ → Bool
  | .window m, lo, hi => decide (m ∣ M ∧ m % 6 = 3 ∧ lo / m = hi / m ∧
      m^3 + 27*m + 36*(2*(hi % m)+b)^3 ≤ 36*L ∧ 18*U ≤ m^3 + 9*m + 18*(2*(lo % m)+b)^3)
  | .near a q, lo, hi => decide (0 < q ∧ 2*q^3*U ≤ M ∧
      2*(q*(2*hi+b) - a*M)^3 < M ∧ 2*(a*M - q*(2*lo+b))^3 < M)
  | .split k left right, lo, hi =>
    decide (lo ≤ k ∧ k < hi) && left.check L U M b lo k && right.check L U M b (k+1) hi

/-- A window at t also witnesses any root with the same residue modulo m. -/
theorem SiksekCert.window_sound {L U M b lo hi m t x : ℕ}
    (hc : (SiksekCert.window m).check L U M b lo hi = true)
    (hl : lo ≤ t) (hh : t ≤ hi) (hx : t % m = x % m) : SiksekAt L U M b x := by
  simp only [check, decide_eq_true_eq] at hc
  obtain ⟨hd, hm, he, h1, h2⟩ := hc
  have eq : t/m = hi/m := le_antisymm (Nat.div_le_div_right hh)
    (he ▸ Nat.div_le_div_right hl : hi/m ≤ t/m)
  have low : lo % m ≤ t % m := by
    rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div (x := t), he, eq]
    omega
  have high : t % m ≤ hi % m := by
    rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div (x := hi), eq]
    omega
  rw [hx] at low high
  exact .inl ⟨m, hd, hm,
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left (by omega) 3)) _) h1,
    le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left (by omega) 3)) _)⟩

theorem SiksekCert.check_sound {L U M b : ℕ} (c : SiksekCert) {lo hi : ℕ}
    (hc : c.check L U M b lo hi = true) (t : ℕ) (hl : lo ≤ t) (hh : t ≤ hi) :
    SiksekAt L U M b t := by
  induction c generalizing lo hi with
  | window m =>
    exact window_sound hc hl hh rfl
  | near a q =>
    simp only [check, decide_eq_true_eq] at hc
    obtain ⟨hq, hu, hr, hx⟩ := hc
    have h1 := Nat.mul_le_mul_left q (show 2*lo+b ≤ 2*t+b by omega)
    have h2 := Nat.mul_le_mul_left q (show 2*t+b ≤ 2*hi+b by omega)
    exact .inr ⟨a, q, hq, hu,
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 3)) hr,
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 3)) hx⟩
  | split k left right ihl ihr =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : t ≤ k
    · exact ihl hc.1.2 hl h
    · exact ihr hc.2 (by omega) hh

theorem SiksekCert.cover {L U M b : ℕ} (c : SiksekCert)
    (hc : c.check L U M b 0 (M-1) = true) : ∀ t < M, SiksekAt L U M b t :=
  fun t ht => c.check_sound hc t (Nat.zero_le t) (by omega)

/-- A pair of certificates covers every integer in the target interval.
Both offsets must be checked, even if the modulus is the same. -/
theorem isSumCubes_seven_of_certificates {L U M n : ℕ} (hs : Squarefree M)
    (hp : ∀ p : ℕ, p.Prime → p ∣ M → p = 3 ∨ p % 6 = 5)
    (oddCert evenCert : SiksekCert)
    (ho : oddCert.check L U M 0 0 (M-1) = true)
    (he : evenCert.check L U M 1 0 (M-1) = true)
    (hl : L ≤ n) (hu : n ≤ U) : IsSumCubes 7 n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact isSumCubes_seven_of_offset_cover hs hp (evenCert.cover he) (by omega) hl hu
  · exact isSumCubes_seven_of_offset_cover hs hp (oddCert.cover ho) (by omega) hl hu

/-- Siksek Lemma 2.3 with the constants 2.63 and 2.92 cubed exactly.
The upper root bound can be closed in the integer formulation. -/
theorem siksek_tenth_window {K m t : ℕ} (hk : 100000 ≤ K)
    (hm : 263^3*K ≤ 100^3*m^3) (hM : 100^3*m^3 ≤ 292^3*K)
    (ht : 10*t ≤ m) :
    10*(m^3 + 27*m + 288*t^3) ≤ 36*(9*K) ∧ 18*K ≤ m^3 + 9*m + 144*t^3 := by
  have bound : m ≤ K / 100 := by
    by_contra! h
    have h1 : K < 100*m := by omega
    have h2 : 1000 < m := by omega
    have h3 := Nat.pow_le_pow_left (show 1000 ≤ m by omega) 2
    nlinarith [Nat.mul_le_mul_left m h3]
  constructor
  · linarith [Nat.pow_le_pow_left ht 3, show 100*m ≤ K by omega]
  · linarith [Nat.zero_le (t^3)]

end ClassicalNumberTheory
