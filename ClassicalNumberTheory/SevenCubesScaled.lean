module

public import ClassicalNumberTheory.SevenCubesGap

/-! Check scaled exceptions between the 59 and 71 windows. -/

@[expose] public section

namespace ClassicalNumberTheory.SevenScaled

/-- Skip a multiplier sharing a divisor with 30030 = 2·3·5·7·11·13.
Otherwise consume one 43-bit Watson witness, low digits first. -/
def scan (e : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,w => w == 0
  | k+1,a,w =>
    if a.gcd 30030 = 1 then
      SevenGap.witness (a^3*e) (w%4194304) (w/4194304%2097152) &&
        scan e k (a+1) (w/8796093022208)
    else scan e k (a+1) w

def Covers (e l u : ℕ) : Prop := ∀ a, l ≤ a → a < u → IsSumCubes 7 (a^3*e)

theorem scan_sound {e : ℕ} (he : e ∈ sevenCubeExceptions) (k i w : ℕ)
    (ok : scan e k i w = true) : Covers e i (i+k) := by
  induction k generalizing i w with
  | zero => intro a lo hi; omega
  | succ k ih =>
    intro a lo hi
    rw [scan] at ok
    split at ok
    · rw [Bool.and_eq_true] at ok
      by_cases hit : a = i
      · subst a
        have h := ok.1
        rw [SevenGap.witness, decide_eq_true_eq] at h
        exact isSumCubes_seven_of_opposite_cube h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      exact ih _ _ ok.2 a (by omega) (by omega)
    · rename_i ne
      by_cases hit : a = i
      · subst a
        have dvd := Nat.gcd_dvd_right i 30030
        have pos := Nat.pos_of_dvd_of_pos dvd (by decide)
        have bound := Nat.le_of_dvd (by decide) dvd
        exact isSumCubes_seven_exception_divisor he (Nat.gcd_dvd_left i 30030)
          (by omega) (by omega)
      exact ih _ _ ok a (by omega) (by omega)

theorem join {e a b c : ℕ} (l : Covers e a b) (r : Covers e b c) : Covers e a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  exact r i (by omega) hi

theorem bridge {e l u : ℕ} (h : Covers e (l+1) u)
    (left : l^3*e ≤ 757150426779000000) (right : 1016900674689518834 ≤ u^3*e)
    (a : ℕ) (lo : 757150426779000000 < a^3*e) (hi : a^3*e < 1016900674689518834) :
    IsSumCubes 7 (a^3*e) := by
  apply h a
  · by_contra! small
    exact lo.not_ge ((Nat.mul_le_mul_right e (Nat.pow_le_pow_left (Nat.le_of_lt_succ small) 3)).trans left)
  · by_contra! large
    exact hi.not_ge (right.trans (Nat.mul_le_mul_right e (Nat.pow_le_pow_left large 3)))

end ClassicalNumberTheory.SevenScaled
