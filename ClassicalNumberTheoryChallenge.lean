module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two ternary quadratic forms and the polygonal number theorem: statements

This is the statement file for the Palomar registry. Each `sorry` below is deliberate: the
proofs are in the `ClassicalNumberTheory` library, and `ClassicalNumberTheorySolution`
re-exports them under the same names. The library contains no `sorry`.

## What is stated

1. **Genus reduction.** A positive-definite integral ternary form of determinant `100`
   (respectively `6`) that satisfies the listed local conditions is equivalent over `ℤ` to
   `2X² + 5Y² + 10Z²` (respectively `X² + 2Y² + 3Z²`).
2. **Representation on congruence classes.** `2X² + 5Y² + 10Z²` represents every
   `M ≡ 7 (mod 40)`; `X² + 2Y² + 3Z²` represents every `M ≡ 11 (mod 24)` and every odd
   multiple of `3`, the latter with `X` and `Y` not both divisible by `3`.
3. **Fermat's polygonal number theorem**, proved by Cauchy: for `k ≥ 3`, every natural number
   is a sum of `k` `k`-gonal numbers. For `k ≥ 5`, four `k`-gonal numbers and at most `k - 4`
   ones are enough.

A symmetric integer matrix `G` stands for the form `v ↦ v ⬝ᵥ G.mulVec v`, so the cross terms
of the forms considered here are even.

## What is not stated

The results are classical and no mathematical novelty is claimed. Both ternary forms are
regular, and the full sets of integers they represent have long been known. Only the congruence
classes above are proved here, not those full characterizations.

## How the proofs work

For the representation theorems, Dirichlet's theorem on primes in arithmetic progressions
supplies an auxiliary prime, as in N. C. Ankeny's 1957 proof of the three-square theorem. The
prime gives a positive-definite Gram matrix of determinant `100` or `6` that represents `M`.
Genus reduction identifies its form with the diagonal one. Genus reduction itself uses only
integer arithmetic: a bound `27 * m³ ≤ 64 * det G` on the minimum `m`, obtained by binary
Gauss reduction, leaves finitely many values of `m`, and a second binary reduction settles each
one. Minkowski's convex body theorem is not used. Dirichlet's theorem is taken from Mathlib,
where its proof uses complex analysis.

The polygonal theorem follows M. B. Nathanson's 1987 proof for `n ≥ 141 * (k - 2)`. Smaller
`n` are covered by a table of representations checked by the Lean kernel. The case `k = 3` is
Gauss's theorem on three triangular numbers, also proved in the library, and `k = 4` is
Lagrange's four-square theorem from Mathlib.
-/

@[expose] public section

namespace ClassicalNumberTheory

open Matrix

/-! ### The form `2X² + 5Y² + 10Z²` -/

/-- **Genus reduction for `2X² + 5Y² + 10Z²`.** Let `G` be a symmetric positive-definite
`3 × 3` integer matrix of determinant `100`. Suppose that `G ≡ r₂ r₂ᵀ (mod 2)` and
`G ≡ 2 r₅ r₅ᵀ (mod 5)` for some integer vectors `r₂`, `r₅`, and that the form of `G` takes no
value congruent to `3` modulo `8`. Then `Pᵀ G P = diag(2, 5, 10)` for some integer matrix `P`
of determinant `±1`. -/
theorem genus_2_5_10_represents_diag
    (G : Matrix (Fin 3) (Fin 3) ℤ) (hsym : Gᵀ = G)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hdet : G.det = 100)
    (r₂ r₅ : Fin 3 → ℤ)
    (hr₂ : ∀ i j, G i j ≡ r₂ i * r₂ j [ZMOD 2])
    (hr₅ : ∀ i j, G i j ≡ 2 * r₅ i * r₅ j [ZMOD 5])
    (hmod8 : ∀ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 8 ≠ 3) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P.det.natAbs = 1 ∧ Pᵀ * G * P = Matrix.diagonal ![2, 5, 10] := by
  sorry

/-- **Representation by `2X² + 5Y² + 10Z²`.** Every natural number `M` with `M % 8 = 7` and
`M % 5 = 2`, that is `M ≡ 7 (mod 40)`, equals `2X² + 5Y² + 10Z²` for some integers `X`, `Y`,
`Z`. This covers one residue class modulo `40`, not every integer the form represents. -/
theorem dickson_2_5_10_of_mod_40 (M : ℕ) (h8 : M % 8 = 7) (h5 : M % 5 = 2) :
    ∃ X Y Z : ℤ, 2 * X ^ 2 + 5 * Y ^ 2 + 10 * Z ^ 2 = (M : ℤ) := by
  sorry

/-! ### The form `X² + 2Y² + 3Z²` -/

/-- **Genus reduction for `X² + 2Y² + 3Z²`.** Let `G` be a symmetric positive-definite `3 × 3`
integer matrix of determinant `6`. Suppose that its form takes an odd value, and that some
integer vector `v` has form value divisible by `3` while `G v` is not divisible by `3`. Then
`Pᵀ G P = diag(1, 2, 3)` for some integer matrix `P` of determinant `±1`. -/
theorem genus_1_2_3_represents_diag (G : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Gᵀ = G)
    (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ G.mulVec v)
    (hdet : G.det = 6)
    (hodd : ∃ v : Fin 3 → ℤ, (v ⬝ᵥ G.mulVec v) % 2 = 1)
    (hmod3 : ∃ v : Fin 3 → ℤ, (3 : ℤ) ∣ (v ⬝ᵥ G.mulVec v) ∧
      ¬ (∀ i : Fin 3, (3 : ℤ) ∣ (G.mulVec v) i)) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det.natAbs = 1 ∧
      Pᵀ * G * P = Matrix.diagonal ![1, 2, 3] := by
  sorry

/-- **Representation by `X² + 2Y² + 3Z²`, first class.** Every natural number `M` with
`M ≡ 11 (mod 24)` equals `X² + 2Y² + 3Z²` for some integers `X`, `Y`, `Z`. This covers one
residue class modulo `24`, not every integer the form represents. -/
theorem regular_1_2_3_of_mod_24 (M : ℕ) (h24 : M % 24 = 11) :
    ∃ X Y Z : ℤ, X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 = (M : ℤ) := by
  sorry

/-- **Representation by `X² + 2Y² + 3Z²`, odd multiples of three.** For every odd natural
number `m0`, the number `3 * m0` equals `U² + 2W² + 3V²` for some integers `U`, `W`, `V` with
`U` and `W` not both divisible by `3`. -/
theorem regular_1_2_3_of_three_mul_odd (m0 : ℕ) (hm0 : m0 % 2 = 1) :
    ∃ U W V : ℤ, U ^ 2 + 2 * W ^ 2 + 3 * V ^ 2 = (3 * m0 : ℤ) ∧
      ¬ ((3 : ℤ) ∣ U ∧ (3 : ℤ) ∣ W) := by
  sorry

/-! ### Polygonal numbers -/

/-- The `x`-th `k`-gonal number `(k - 2) * (x * (x - 1) / 2) + x`, for `k ≥ 2`. The division is
exact. Indexing starts at `0`, so the values for `x = 0, 1, 2` are `0, 1, k`. For `k = 3` and
`k = 4` these are the triangular numbers and the squares. -/
def polygonalNumber (k x : ℕ) : ℕ :=
  (k - 2) * (x * (x - 1) / 2) + x

/-- **Polygonal number theorem, strong form for `k ≥ 5`.** Every natural number is a sum of four
`k`-gonal numbers and a remainder `r ≤ k - 4`. Since `1` is a `k`-gonal number, the remainder is
a sum of at most `k - 4` further `k`-gonal numbers, each equal to `1`. -/
theorem cauchy_polygonal_strong (k n : ℕ) (hk : 5 ≤ k) :
    ∃ x1 x2 x3 x4 r : ℕ, r ≤ k - 4 ∧
      n = polygonalNumber k x1 + polygonalNumber k x2 +
          polygonalNumber k x3 + polygonalNumber k x4 + r := by
  sorry

/-- **Fermat's polygonal number theorem, proved by Cauchy.** For every `k ≥ 3`, every natural
number is a sum of `k` `k`-gonal numbers, where `0` is allowed as a summand. -/
theorem cauchy_polygonal_number_theorem (k n : ℕ) (hk : 3 ≤ k) :
    ∃ x : Fin k → ℕ, n = ∑ i : Fin k, polygonalNumber k (x i) := by
  sorry

end ClassicalNumberTheory
