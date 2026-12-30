# ClassicalNumberTheory

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25778092.svg)](https://doi.org/10.5281/zenodo.25778092)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)

Standalone, deduplicated Lean 4 (`v4.36.0`) formalizations of four classical results in additive number theory and ternary quadratic forms, extracted from [Conjecture-A160324](https://github.com/yongkahfai/Conjecture-A160324) into a single self-contained package:

- **Gauss's Eureka Theorem** — every natural number is a sum of three triangular numbers (`gauss_eureka`).
- **Legendre's Three-Square Theorem** — complete characterization of sums of three squares in `ℤ` and `ℕ` (`legendre_sum_three_squares_int_iff`, `legendre_sum_three_squares_iff`).
- **Fermat–Cauchy Polygonal Number Theorem** — every natural number is a sum of `k` `k`-gonal numbers for all `k ≥ 3` (`cauchy_polygonal_number_theorem`, plus strong 4-summand form `cauchy_polygonal_strong` for `k ≥ 5`).
- **Dickson Regularity for `2X² + 5Y² + 10Z²`** — every `M ≡ 7 (mod 40)` (`M % 8 = 7` and `M % 5 = 2`) is represented as `2X² + 5Y² + 10Z²` over `ℤ` (`dickson_2_5_10_of_mod_40`).

Every module compiles under `-DwarningAsError=true` with default `maxHeartbeats`, uses the Lean 4 module system (`module` + `public import` + `@[expose] public section`), and avoids `sorry`, `admit`, `native_decide`, `decide +native`, `set_option`, `termination_by`, and custom `axiom`.

**Author:** Jeff Yong Kah Fai (`yongkahfai`, ORCID: [`0009-0004-6461-3938`](https://orcid.org/0009-0004-6461-3938))  
**Source Repository:** <https://github.com/yongkahfai/lean-classical-number-theory>  
**Origin Project:** <https://github.com/yongkahfai/Conjecture-A160324>  
**Zenodo DOI:** <https://doi.org/10.5281/zenodo.25778092>  
**License:** Apache-2.0

---

## Usage in a Lake Project

Add the dependency to your `lakefile.toml` (pinning the matching Lean/Mathlib `v4.36.0` toolchain):

```toml
[[require]]
name = "ClassicalNumberTheory"
git = "https://github.com/yongkahfai/lean-classical-number-theory"
rev = "main"
```

Then import the umbrella module (or any individual submodule) in Lean 4:

```lean
import ClassicalNumberTheory

open ClassicalNumberTheory

#check gauss_eureka
#check legendre_sum_three_squares_iff
#check cauchy_polygonal_number_theorem
#check dickson_2_5_10_of_mod_40
```

All public declarations live under the single unified namespace `ClassicalNumberTheory`.

---

## Design Note: Pure-Integer Reduction (Zero `ℝ`, Zero `MeasureTheory`, Zero `FreeModule.PID`)

Rather than invoking Minkowski's convex body theorem on a real Euclidean ball or PID orthogonal-complement splitting over `ℤ`, `ClassicalNumberTheory.Unimodular` proves the elementary integer 3D Hermite inequality

$$27 m_1^3 \le 64 \det H$$

directly via 2D Gauss reduction on the scaled Schur complement (`hermite_three_bound`). For any positive-definite symmetric `3 × 3` integer matrix `G` with `det G = 1`, this immediately yields `m₁ = 1`, after which a single elementary shear matrix over `ℤ` clears row and column `0` and 2D Gauss reduction orthonormalizes the lower-right `2 × 2` block (`unimodular_three_exists_orthonormal`).

All three Ankeny (1957) Gram matrices (`N ≡ 3 mod 8`, `2M` with `M` odd, and `N ≡ 1, 5 mod 8`) verify positive-definiteness via exact integer sum-of-squares identities, eliminating every dependency on `ℝ`, `Real.sqrt`, `MeasureTheory`, and `FreeModule.PID` across the entire package.

---

## Module Architecture

```text
ClassicalNumberTheory.Unimodular       (574 lines)
 ├── ClassicalNumberTheory.GaussEureka      (517 lines)
 │    └── ClassicalNumberTheory.SumThreeSquares (556 lines)
 │         └── ClassicalNumberTheory.CauchyPolygonal (715 lines)
 └── ClassicalNumberTheory.Dickson2510      (743 lines)
            └────────────────────┬────────────────────┘
                       ClassicalNumberTheory.lean (26 lines)
```

| Module | LF Lines | Bytes | Summary |
| :--- | :---: | :---: | :--- |
| `ClassicalNumberTheory/Unimodular.lean` | `574` | `28,222` | 2D Gauss reduction, Bézout `SL(3, ℤ)` extension, elementary 3D Hermite bound (`27 * m₁³ ≤ 64 * det H`), real-free `det = 1 ⟹ G ≅ I₃` |
| `ClassicalNumberTheory/GaussEureka.lean` | `517` | `26,843` | Ankeny (1957) auxiliary prime construction for `N ≡ 3 (mod 8)` and `gauss_eureka` |
| `ClassicalNumberTheory/SumThreeSquares.lean` | `556` | `27,875` | `2M` (`M` odd), `N ≡ 1, 5 (mod 8)`, `4^a(8b + 7)` necessity and descent, full Legendre iff |
| `ClassicalNumberTheory/CauchyPolygonal.lean` | `715` | `37,341` | Standalone `tri` and 0-indexed `polygonalNumber`, Nathanson (1987) lemma, 291-node kernel-checked overlap chain, `∀ k ≥ 3, ∀ n : ℕ` |
| `ClassicalNumberTheory/Dickson2510.lean` | `743` | `38,610` | `det = 100` genus reduction and Ankeny Gram construction for `2X² + 5Y² + 10Z²` on `M ≡ 7 (mod 40)` |
| `ClassicalNumberTheory.lean` | `26` | `1,313` | Umbrella `public import` re-exporting all 5 submodules |
| **Total** | **`3,131`** | **`160,204`** | **6 library modules (`-DwarningAsError=true`, `0` warnings)** |

---

## Audited Headline Theorems & `#print axioms`

Verified by running `lake env lean scripts/check_axioms.lean` against the built package:

| Theorem | Module | Statement (Summary) | Axioms |
| :--- | :--- | :--- | :--- |
| `binary_gauss_reduce` | `Unimodular` | 2D Gauss reduction with `3 * (B' 0 0)² ≤ 4 * det B` | `[propext, Classical.choice, Quot.sound]` |
| `unimodular_two_exists_orthonormal` | `Unimodular` | Pos-def symmetric `2 × 2` (`det = 1`) is congruent to `1` | `[propext, Classical.choice, Quot.sound]` |
| `hermite_three_bound` | `Unimodular` | `27 * (H 0 0)³ ≤ 64 * det H` for minimal `H 0 0` | `[propext, Classical.choice, Quot.sound]` |
| `unimodular_three_exists_orthonormal` | `Unimodular` | Pos-def symmetric `3 × 3` (`det = 1`) is congruent to `1` | `[propext, Classical.choice, Quot.sound]` |
| `unimodular_three_represents_sq` | `Unimodular` | Values of pos-def unimodular `3 × 3` forms are sums of 3 squares | `[propext, Classical.choice, Quot.sound]` |
| `sum_three_squares_of_mod_eight_eq_three` | `GaussEureka` | `N % 8 = 3 → ∃ x y z : ℤ, N = x² + y² + z²` | `[propext, Classical.choice, Quot.sound]` |
| `gauss_eureka` | `GaussEureka` | `∀ Q : ℕ, ∃ a b c : ℕ, Q = T(a) + T(b) + T(c)` | `[propext, Classical.choice, Quot.sound]` |
| `sum_three_squares_of_two_mul_odd` | `SumThreeSquares` | `M % 2 = 1 → ∃ s t u : ℤ, 2 * M = s² + t² + u²` | `[propext, Classical.choice, Quot.sound]` |
| `sum_three_squares_of_mod_eight_eq_one_or_five` | `SumThreeSquares` | `N % 8 ∈ {1, 5} → ∃ x y z : ℤ, N = x² + y² + z²` | `[propext, Classical.choice, Quot.sound]` |
| `not_sum_three_squares_of_four_pow_mul_eight_add_seven` | `SumThreeSquares` | `¬∃ x y z : ℤ, 4^a(8b + 7) = x² + y² + z²` | `[propext, Classical.choice, Quot.sound]` |
| `legendre_sum_three_squares_int_iff` | `SumThreeSquares` | `(∃ x y z : ℤ, N = x² + y² + z²) ↔ ¬∃ a b, N = 4^a(8b + 7)` | `[propext, Classical.choice, Quot.sound]` |
| `legendre_sum_three_squares_iff` | `SumThreeSquares` | `(∃ x y z : ℕ, N = x² + y² + z²) ↔ ¬∃ a b, N = 4^a(8b + 7)` | `[propext, Classical.choice, Quot.sound]` |
| `cauchy_polygonal_strong` | `CauchyPolygonal` | `∀ k ≥ 5, ∀ n, n = p_k(x₁) + p_k(x₂) + p_k(x₃) + p_k(x₄) + r` (`r ≤ k - 4`) | `[propext, Classical.choice, Quot.sound]` |
| `cauchy_polygonal_number_theorem` | `CauchyPolygonal` | `∀ k ≥ 3, ∀ n, ∃ x : Fin k → ℕ, n = ∑ i, p_k(x i)` | `[propext, Classical.choice, Quot.sound]` |
| `genus_2_5_10_represents_diag` | `Dickson2510` | Pos-def genus-`(2, 5, 10)` form (`det = 100`) is congruent to `diag(2, 5, 10)` | `[propext, Classical.choice, Quot.sound]` |
| `dickson_2_5_10_of_mod_40` | `Dickson2510` | `M % 8 = 7 ∧ M % 5 = 2 → ∃ X Y Z : ℤ, 2X² + 5Y² + 10Z² = M` | `[propext, Classical.choice, Quot.sound]` |

---

## Local Verification

```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```

See [`.github/workflows/lean_ci.yml`](.github/workflows/lean_ci.yml) for the full CI check including the comment-stripped forbidden-token and zero-`ℝ`/`MeasureTheory`/`Real`/`FreeModule.PID` audit.

---

## References

- N. C. Ankeny, *Sums of Three Squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
- M. B. Nathanson, *A Short Proof of Cauchy's Polygonal Number Theorem*, Proc. Amer. Math. Soc. **99** (1987), 22–24.
- L. E. Dickson, *Modern Elementary Theory of Numbers*, Univ. of Chicago Press (1939).

---

## AI-Assistance Disclosure

The Lean 4 formalizations and extraction/refactoring in this repository were developed with assistance from AI coding agents (Google Antigravity / Gemini). Every theorem statement and proof term is mechanically checked by the Lean `v4.36.0` kernel with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
