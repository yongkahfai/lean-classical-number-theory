module

public import ClassicalNumberTheory.Unimodular
public import ClassicalNumberTheory.GaussEureka
public import ClassicalNumberTheory.SumThreeSquares
public import ClassicalNumberTheory.CauchyPolygonal
public import ClassicalNumberTheory.Dickson2510
public import ClassicalNumberTheory.RegularForm123
public import ClassicalNumberTheory.RegularTernary
public import ClassicalNumberTheory.CubeAscent
public import ClassicalNumberTheory.CubeTables
public import ClassicalNumberTheory.CubeRootMod
public import ClassicalNumberTheory.CubeIdentity
public import ClassicalNumberTheory.NineCubes
public import ClassicalNumberTheory.EightCubesTable
public import ClassicalNumberTheory.SevenCubesTable
public import ClassicalNumberTheory.EightCubesSieve
public import ClassicalNumberTheory.EightCubesFill
public import ClassicalNumberTheory.EightCubesLarge
public import ClassicalNumberTheory.EightCubes
public import ClassicalNumberTheory.SevenCubesIdentity
public import ClassicalNumberTheory.SevenCubesRoot
public import ClassicalNumberTheory.SevenCubesCriterion
public import ClassicalNumberTheory.SevenCubesCertificates
public import ClassicalNumberTheory.SevenCubesCoverage
public import ClassicalNumberTheory.SevenCubesWide
public import ClassicalNumberTheory.SevenCubesAscent
public import ClassicalNumberTheory.SevenCubesBands
public import ClassicalNumberTheory.SevenCubesSweep
public import ClassicalNumberTheory.SevenCubesDescent
public import ClassicalNumberTheory.SevenCubesEven
public import ClassicalNumberTheory.SevenCubesMixedSweep
public import ClassicalNumberTheory.SevenCubesThreeStep
public import ClassicalNumberTheory.SevenCubesDensity
public import ClassicalNumberTheory.SevenCubesFourModuli
public import ClassicalNumberTheory.SevenCubesManyModuli
public import ClassicalNumberTheory.SevenCubesClusters
public import ClassicalNumberTheory.SevenCubesAsymptotic
public import ClassicalNumberTheory.SevenCubesShort
public import ClassicalNumberTheory.SevenCubesLift
public import ClassicalNumberTheory.SevenCubesGap
public import ClassicalNumberTheory.SevenCubesGapTable
public import ClassicalNumberTheory.SevenCubesShift17
public import ClassicalNumberTheory.SevenCubes345
public import ClassicalNumberTheory.SevenCubes345Sieve
public import ClassicalNumberTheory.SevenCubesShiftTable
public import ClassicalNumberTheory.SevenCubesScaled
public import ClassicalNumberTheory.SevenCubesScaledTable
public import ClassicalNumberTheory.SevenCubesTail
public import ClassicalNumberTheory.SevenCubesWeighted
public import ClassicalNumberTheory.SevenCubesOverlap
public import ClassicalNumberTheory.SevenCubesUnequal
public import ClassicalNumberTheory.SevenCubesProgressions

/-!
# ClassicalNumberTheory

Standalone, deduplicated Lean 4 formalizations of classical additive number-theory
theorems. The 3D Hermite bound (`27 * m₁³ ≤ 64 * det G`) and the genus-reduction lemmas do
not use real analysis, Minkowski's convex body theorem, or PID module splitting. The
representation theorems use Mathlib's Dirichlet theorem on primes in arithmetic progressions
and so depend on real and complex analysis.

- `ClassicalNumberTheory.Unimodular`: 2D Gauss reduction, Bézout `SL(3, ℤ)` extension,
  elementary 3D Hermite bound, and unimodular orthonormalization for `det = 1`.
- `ClassicalNumberTheory.GaussEureka`: Ankeny (1957) proof for `N ≡ 3 (mod 8)` and
  Gauss's Eureka theorem.
- `ClassicalNumberTheory.SumThreeSquares`: `2 * M` (`M` odd), `N ≡ 1, 5 (mod 8)`,
  `4^a * (8b + 7)` necessity, and Legendre's complete three-square theorem.
- `ClassicalNumberTheory.CauchyPolygonal`: Fermat–Cauchy polygonal number theorem for
  all `k ≥ 3` and `n : ℕ` (Nathanson 1987 + 291-node pure-kernel small-`n` chain).
- `ClassicalNumberTheory.Dickson2510`: genus reduction and congruence-class representation
  theorem for `2X² + 5Y² + 10Z²` on `M ≡ 7 (mod 40)`.
- `ClassicalNumberTheory.RegularForm123`: genus reduction and congruence-class representation
  theorems for `X² + 2Y² + 3Z²` on `M ≡ 11 (mod 24)` and `3 * m0` (`m0` odd, non-radical).
- `ClassicalNumberTheory.RegularTernary`: characterizations of the natural numbers represented
  by `X² + Y² + 2Z²` and `X² + 2Y² + 3Z²`, from the three-square theorem.
- `ClassicalNumberTheory.CubeAscent`: sums of `k` cubes and Dickson's greedy cube ascent.
- `ClassicalNumberTheory.CubeTables`: kernel-checked tables of sums of cubes up to `40000`,
  and the lower bounds for `23` and `239` (not sums of eight cubes).
- `ClassicalNumberTheory.CubeRootMod`: cube roots modulo `p ^ k` for primes `p ≡ 2 (mod 3)`.
- `ClassicalNumberTheory.CubeIdentity`: six-cube identity and Dickson's residue lemma
  modulo `96`.
- `ClassicalNumberTheory.NineCubes`: Wieferich–Kempner nine-cube theorem (Dickson 1928, §3)
  and `g(3) = 9`.
- `ClassicalNumberTheory.EightCubesTable`: kernel-checked table of sums of five cubes on
  `[1290741, 5290741]`.
- `ClassicalNumberTheory.EightCubesSieve`: Legendre-sieve bound for the least prime
  `p ≡ 5 (mod 6)` not dividing `n`.
- `ClassicalNumberTheory.EightCubesFill`: products of distinct primes `≡ 5 (mod 6)` in every
  window `(x, 23x/20]`, `x ≥ 83`.
- `ClassicalNumberTheory.EightCubesLarge`: eight cubes for `n ≥ 12 · 83³ · 101⁶`.
- `ClassicalNumberTheory.EightCubes`: Dickson's eight-cube theorem (1939): every natural
  number except `23` and `239` is a sum of eight cubes.
- `ClassicalNumberTheory.SevenCubesTable`: exact seven-cube exceptions through 11686266487504.
- `ClassicalNumberTheory.SevenCubesIdentity`: Watson's identity and Siksek's single-modulus criterion.
- `ClassicalNumberTheory.SevenCubesRoot`: Unique scaled cube roots for squarefree moduli and their restrictions.
- `ClassicalNumberTheory.SevenCubesCriterion`: Integer form of the multi-modulus criterion in Siksek (2016), Proposition 2.2.
- `ClassicalNumberTheory.SevenCubesCertificates`: Sound interval certificates and the one-tenth window of Siksek Lemma 2.3.
- `ClassicalNumberTheory.SevenCubesCoverage`: Periodic gap lifting, checked sieve steps and a test family modulo 90339.
- `ClassicalNumberTheory.SevenCubesWide`: Restricted five-cube table and exact seven-cube classification through 40892468475484.
- `ClassicalNumberTheory.SevenCubesAscent`: Prime scaling and a two-step ascent through 89198919315227.
- `ClassicalNumberTheory.SevenCubesBands`: Translated three-cube tables and ascent modulo 17.
- `ClassicalNumberTheory.SevenCubesSweep`: Automatic periodic interval scan for both offsets.
- `ClassicalNumberTheory.SevenCubesDescent`: Least counterexamples and scaled exceptions.
- `ClassicalNumberTheory.SevenCubesEven`: Even seventh cubes and mixed root covers.
- `ClassicalNumberTheory.SevenCubesMixedSweep`: Verified mixed scan for even targets.
- `ClassicalNumberTheory.SevenCubesThreeStep`: Three-step ascent across a gap by scaling modulo 23.
- `ClassicalNumberTheory.SevenCubesDensity`: Unbounded counts in prefixes and short intervals.
- `ClassicalNumberTheory.SevenCubesFourModuli`: Four simultaneous Watson moduli and a 31 percent prefix bound.
- `ClassicalNumberTheory.SevenCubesManyModuli`: Large prefix and dyadic counts using 54 simultaneous moduli.
- `ClassicalNumberTheory.SevenCubesClusters`: Prime clusters and arbitrarily long runs of seven-cube sums.
- `ClassicalNumberTheory.SevenCubesAsymptotic`: Natural density one for sums of seven nonnegative cubes.
- `ClassicalNumberTheory.SevenCubesShort`: Uniform short-interval bounds and runs between consecutive squares.
- `ClassicalNumberTheory.SevenCubesLift`: Two lifts, sparse gap checks and stronger least-failure constraints.
- `ClassicalNumberTheory.SevenCubesGap`: Shifted prime sieve and checked arithmetic progressions.
- `ClassicalNumberTheory.SevenCubesGapTable`: 100472 certified intervals with 161545 Watson witnesses.
- `ClassicalNumberTheory.SevenCubesShift17`: Shifted inner searches modulo 17 and a two-remainder sieve.
- `ClassicalNumberTheory.SevenCubes345`: Five cubes through 345 million above the known threshold and two longer six-cube intervals.
- `ClassicalNumberTheory.SevenCubes345Sieve`: Six outer primes and reconstructed congruence points.
- `ClassicalNumberTheory.SevenCubesShiftTable`: 91500 certified intervals with 17815 Watson witnesses.
- `ClassicalNumberTheory.SevenCubesScaled`: Small-divisor sieve and packed Watson checks for scaled exceptions.
- `ClassicalNumberTheory.SevenCubesScaledTable`: 326343 multiplier and exception pairs between the 59 and 71 windows.
- `ClassicalNumberTheory.SevenCubesTail`: Reduction of the full classification to the surviving targets.
- `ClassicalNumberTheory.SevenCubesWeighted`: Three paired-cube constructions and a two-out-of-three guarantee.
- `ClassicalNumberTheory.SevenCubesOverlap`: Two weighted representations aligned at one target.
- `ClassicalNumberTheory.SevenCubesUnequal`: Progressions in every residue class modulo 90 and consecutive pairs.
- `ClassicalNumberTheory.SevenCubesProgressions`: Explicit gaps in progressions and consecutive pairs between positive squares.
-/
