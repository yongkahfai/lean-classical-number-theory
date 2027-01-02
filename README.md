# ClassicalNumberTheory

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25778091.svg)](https://doi.org/10.5281/zenodo.25778091)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)

Standalone, deduplicated Lean 4 (`v4.36.0`) formalizations of classical additive number-theory theorems and congruence-class representation results for ternary quadratic forms, extracted from [Conjecture-A160324](https://github.com/yongkahfai/Conjecture-A160324) into a single self-contained package:

- **Gauss's Eureka Theorem** — every natural number is a sum of three triangular numbers (`gauss_eureka`).
- **Legendre's Three-Square Theorem** — complete characterization of sums of three squares in `ℤ` and `ℕ` (`legendre_sum_three_squares_int_iff`, `legendre_sum_three_squares_iff`).
- **Fermat–Cauchy Polygonal Number Theorem** — every natural number is a sum of `k` `k`-gonal numbers for all `k ≥ 3` (`cauchy_polygonal_number_theorem`, plus strong 4-summand form `cauchy_polygonal_strong` for `k ≥ 5`).
- **Congruence-Class Representation Theorem for `2X² + 5Y² + 10Z²`** — representation of `M ≡ 7 (mod 40)` (`M % 8 = 7` and `M % 5 = 2`) over `ℤ` (`dickson_2_5_10_of_mod_40`), not a complete characterization of all integers represented by the form.
- **Congruence-Class Representation Theorems for `X² + 2Y² + 3Z²`** — representation of `M ≡ 11 (mod 24)` over `ℤ` (`regular_1_2_3_of_mod_24`) and non-radical representation of all odd multiples of `3` (`M = 3 * m0`, `m0 % 2 = 1`, with `(U, W) ≢ (0, 0) mod 3`, `regular_1_2_3_of_three_mul_odd`). On their own these two do not characterize the represented integers; the next item does.
- **Characterizations of `X² + Y² + 2Z²` and `X² + 2Y² + 3Z²` (on `main`, added after `v0.4.0`)** — a natural number `n` is represented over `ℤ` by `X² + Y² + 2Z²` iff `n ≠ 4^a(16b + 14)` (`regular_1_1_2_iff`), and by `X² + 2Y² + 3Z²` iff `n ≠ 4^a(16b + 10)` (`regular_1_2_3_iff`). Both are deduced from Legendre's three-square theorem; the second follows Kenta Kitamura's earlier Lean 4 reduction through `6n`. Earlier Lean 4 proofs of both results exist (see [Ternary forms](#ternary-forms-earlier-lean-4-proofs)).
- **Wieferich–Kempner Nine-Cube Theorem (`v0.3.0`)** — every natural number is a sum of nine cubes of natural numbers (`wieferich_kempner_nine_cubes`), `23` and `239` are not sums of eight cubes (`not_sum_eight_cubes_23`, `not_sum_eight_cubes_239`), and hence `g(3) = 9` (`waring_g_three`). The large-number argument follows Dickson (1928, §3) with the fixed prime `5` and needs no result on primes in short intervals; the range up to `9 · 5¹²` is covered by kernel-checked tables up to `40000` and three greedy ascent steps.
- **Dickson's Eight-Cube Theorem (`v0.4.0`)** — every natural number except `23` and `239` is a sum of eight cubes of natural numbers (`dickson_eight_cubes`, `dickson_eight_cubes_iff`). For `n ≥ 12 · 83³ · 101⁶` the proof uses an elementary products route: the modulus in Dickson's identity is `g^j · Q`, where `g` is the least prime `≡ 5 (mod 6)` not dividing `n` (bounded by a Legendre sieve) and `Q` is a product of distinct primes `≡ 5 (mod 6)` in a window `(x, 23x/20]` (a fill lemma proved with Euclid's argument), so this step needs no result on primes in short intervals or arithmetic progressions. The range below is covered by a kernel-checked table of sums of five cubes on `[1290741, 5290741]`, the tables up to `40000`, and greedy ascent steps.
- **Seven cubes on a finite interval (T1.3.1, unreleased)** — for `0 ≤ n ≤ 575,930,368,001,290,740`, the only exceptions to representation as seven nonnegative cubes are **15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454**. See [SevenCubesShiftTable](ClassicalNumberTheory/SevenCubesShiftTable.lean). The bound is inclusive. Formalizing the unrestricted theorem remains future work.

Every library module compiles under `-DwarningAsError=true` with default `maxHeartbeats` (`200000`), uses the Lean 4 module system (`module` + `public import` + `@[expose] public section`), and avoids `sorry`, `admit`, `native_decide`, `decide +native`, `set_option`, `termination_by`, and custom `axiom`.

> **AI-Assistance Disclosure:** The Lean 4 formalizations, extraction, and refactoring in this repository were developed with assistance from AI coding agents (Gemini and Google Antigravity) alongside human design, review, and coordination. Claude Code assisted with a later review, with documentation and CI edits, and with the Palomar registry files. The `v0.3.0` cube modules (`CubeAscent`, `CubeTables`, `CubeRootMod`, `CubeIdentity`, `NineCubes`) were written by Claude Code (Anthropic) from the author's plan and Dickson's 1928 paper, and reviewed by the author. The `v0.4.0` eight-cube modules (`EightCubesTable`, `EightCubesSieve`, `EightCubesFill`, `EightCubesLarge`, `EightCubes`) were written by Claude Code (Anthropic) from the author's milestone plan and Dickson's papers. The products route used there for large `n` (the modulus `g^j · Q`, the sieve bound for `g`, and the fill lemma) was proposed by Claude Code in a feasibility report on 31 December 2026; the author chose the theorem, set the rules and milestones, and decided to adopt this route. The `RegularTernary` module was written by Claude Code (Anthropic) from the author's milestone plan, following Kenta Kitamura's published reduction. Every theorem statement and proof term is mechanically checked by the Lean `v4.36.0` kernel with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. No independent human expert has reviewed the formalization.

OpenAI Codex wrote and tested the seven-cube modules on this research branch.

**Author:** Jeff Yong Kah Fai (`yongkahfai`, ORCID: [`0009-0004-6461-3938`](https://orcid.org/0009-0004-6461-3938))  
**Source Repository:** <https://github.com/yongkahfai/lean-classical-number-theory>  
**Origin Project:** <https://github.com/yongkahfai/Conjecture-A160324>  
**Zenodo Concept DOI (all versions):** <https://doi.org/10.5281/zenodo.25778091>  
**Zenodo Version DOI (`v0.4.0`):** <https://doi.org/10.5281/zenodo.25839184>  
**Technical Whitepaper (eight-cube theorem, `v0.4.0`):** [PDF](docs/WHITEPAPER_EIGHT_CUBES.pdf) and [LaTeX source](docs/WHITEPAPER_EIGHT_CUBES.tex) (project documentation drafted with Claude Code; not peer reviewed)  
**License:** Apache-2.0

---

## Seven-cube research branch

The finite theorem and the large-number criteria have different scopes. The exact classification ends at 575,930,368,001,290,740. For larger odd targets, `isSumCubes_seven_of_cover` implements [Siksek, Proposition 2.2](https://msp.org/ant/2016/10-10/ant-v10-n10-p03-p.pdf) using integer inequalities. The offset variant takes the seventh cube to be `(2t+b)³`. For an odd target use `b = 0`. For an even target use `b = 1`, shifting the scaled root by `⌊M/2⌋` modulo the odd common modulus. In either case the quotient in Watson’s construction is odd.

For a full interval, `isSumCubes_seven_of_certificates` requires two checks of `SiksekCert.check L U M b 0 (M-1)`, one per offset. Each window must stay within one period. Rational neighborhoods have strict endpoints. Splits cover adjacent integer intervals. Run `lake env lean -DwarningAsError=true scripts/check_seven.lean` for small end-to-end tests and rejection cases. Full-scale coverage certificates and the infinite tail remain open tasks in this library.

The first finite proof reached 11,686,266,487,504. To extend it, the kernel checks that bases from 0 to 164 suffice for sums of five cubes on [1290741, 9000000]. Two greedy ascents with parameters 1526 and 34451 gave the earlier bound of 40,892,468,475,484. With parameter 1603 the six-cube interval reaches 4,128,083,227. Scaling five bases by 11 and choosing a sixth base modulo 1331 extends coverage through 11,979,000,000 for numbers coprime to 11. For the seventh cube, one of two consecutive bases always leaves a remainder coprime to 11. The restricted table only certifies positive representations. The small exception proof uses a complete table.

The two-step argument with 11 reached 89,198,919,315,227. To go further, `CubeTables.five_of_pairShifts` checks 112 consecutive bands of 3,000,000 targets each, starting at 9,000,001. Each pair of cubes translates a three-cube table. The first 27 bands use a table through 4,000,000 with bases through 158. The remaining 85 bands use a table through 5,000,000 with bases through 170. Bitwise OR combines the translated tables. The kernel checks every bit in each band. Run `python3 scripts/seven_bands.py` to regenerate the packed pairs. Python is optional and the proof does not rely on the generator's correctness.

With five cubes through 90,000,000, ordinary ascent reaches 160,901,687,672 for six cubes. Scaling by 17 extends the six-cube range to 442,170,000,000 away from multiples of 17. Two-step ascent with parameter 271468 gives `isSumCubes_seven_iff_bands` through 20,005,961,234,702,904.

The extended five-cube interval [1,290,741, 240,000,000] allows two ordinary ascents with parameters 8920 and 486474. These give six cubes through 709,972,288,000 and the exact classification `isSumCubes_seven_iff_extended` through 115,128,164,368,392,424.

The next 21 bands extend five cubes to 303,000,000. With parameter 10028, ordinary ascent gives six cubes through 1,008,726,541,952. Scaling by 23 gives a separate six-cube interval from 1,816,413,036,043 through 3,686,601,000,000 away from multiples of 23. When the greedy remainder exceeds the first bound, the next two choices of base put the remainder inside the second interval. Their difference is a gap between consecutive cubes, which is never divisible by 23. With parameter 640018 this gives `isSumCubes_seven_iff_three_step` through 262,167,127,748,627,784.

[SevenCubesLift](ClassicalNumberTheory/SevenCubesLift.lean) extends the classification through **262,178,407,906,592,692**. For an outer prime p distinct from 23 and congruent to 2 modulo 3, take a cube root d of the target modulo p³ when p does not divide the target. The lifts d and d+p³ have distinct cubes modulo 23. One gives a quotient suitable for the restricted six-cube interval whenever both lifts satisfy the size bounds.

Combining the two-lift test for 47 and ordinary ascent for 71 and 83 forces any failure from 455 through 361,034,325,356,582,272 to be divisible by 276971. For each seventh base j from 640018 through 640027, the remaining gap requires 17 to divide n−j³ and 23 to divide n−(j−1)³. The three simultaneous conditions space candidates 108,295,661 apart. Six candidates survive across the ten gaps. Each has a separate Watson certificate checked by the Lean kernel.

[SevenCubesGap](ClassicalNumberTheory/SevenCubesGap.lean) shifts the two lifts for 41 to d + 5·41³ and d + 6·41³. Every failure in [237,480,308,090,372,139, 295,006,969,320,245,125] must therefore also be divisible by 41. The required divisor becomes 11,355,811 and the spacing after the tests for 17 and 23 becomes 4,440,122,101.

The sliding version permits the search to begin at any integer s. For 59, one complete period [s,s+59³) suffices because the six-cube interval through 1,008,726,541,952 has no residue restriction. Six overlapping choices of s give coverage away from multiples of 59. Using a further shift for 41, `seven_sliding_multiple` forces any failure in [261,380,694,067,733,991, 310,994,248,459,559,808] to be divisible by 41 × 47 × 59 × 71 × 83 = 669,992,849. After the 17 and 23 conditions the stride is 261,967,203,959. On the original 6,304 rows this reduces the witness count from 51,898 to 872.

For the second group of rows, `seven_outer_multiple` uses 53 in place of 59 and shifts the pair of periods for 41 again. Between 296,819,966,329,950,488 and 351,420,227,521,000,000 inclusive, each failure must be divisible by 41 × 47 × 53 × 71 × 83 = 601,857,983. The two tests overlap, so we can switch at the first target of base 676892 without splitting a row.

At base 704424 the largest first remainder exceeds 17³ × 303,000,000. The proof drops the condition modulo 17 and checks the full progression for the second remainder modulo 23. During the transition the stride is smaller. Starting at base 704969, the 89 test applies to the whole row. The proof uses a shifted search for 47 and two overlapping searches for 71. For 41, if the quotient (n − t³)/41³ exceeds 3,686,601,000,000, then t ≤ 533800. Replacing t by t + 3 × 41³ preserves the cube congruence and puts the new quotient inside the unconditional six-cube interval. The increase in the cube is largest at the upper endpoint, so one inequality there controls the entire shift.

Together these tests force every failure in [350,355,822,698,119,261, 406,186,501,993,000,000] to be divisible by 41 × 47 × 53 × 71 × 83 × 89 = 53,565,360,487. With the condition modulo 23, each row from base 704969 through 740499 has at most two candidates.

| Seventh bases | Stride | Rows | Watson witnesses |
| --- | ---: | ---: | ---: |
| 640028–676891 | 261,967,203,959 | 36,864 | 30,493 |
| 676892–704423 | 235,326,471,353 | 27,532 | 70,989 |
| 704424–704968 | 13,842,733,609 | 545 | 30,825 |
| 704969–717999 | 1,232,003,291,201 | 13,031 | 9,143 |
| 718000–740499 | 1,232,003,291,201 | 22,500 | 20,095 |

[SevenCubesGapTable](ClassicalNumberTheory/SevenCubesGapTable.lean) covers the next 100,472 seventh bases from 640028 through 740499. Each row stores the preceding congruent integer in 60 bits followed by a 41-bit pair (m,t) for each surviving target. Batches pack up to 128 rows into one integer, with the earliest row in the least significant bits. The kernel checks all 161,545 pairs, the spacing and the interval boundaries. If a row stops while a candidate remains, the check fails. Reproduce the table from the repository root with `python3 scripts/generate_seven_gap.py` and verify it with `lake build ClassicalNumberTheory.SevenCubesGapTable`. The generator uses the Python standard library and is outside the trusted proof.

[SevenCubesShift17](ClassicalNumberTheory/SevenCubesShift17.lean) restores the test modulo 17 by searching for a cube root in a shifted interval of length 17³. Starting the search at 0, 5500, 6500, 7000, 7200, 7300 and 7400 gives overlapping six-cube intervals through 1,893,863,000,000 away from multiples of 17. This covers the first remainder throughout the next 34,500 rows. If it fails, the first remainder must be divisible by 17 and the second by 23.

The outer tests force every failure in [406,045,955,126,290,741, 465,484,375,001,290,740] to be divisible by 47 × 53 × 71 × 83 × 89. The test for 71 uses two lifts to avoid 17. The same argument for 59 starts the search at 325000 in the first band. From base 762000 onward, the earlier test for 59 avoiding 23 applies. Only the band from 750800 to 761999 omits 59.

| Seventh bases | Stride | Rows | Watson witnesses |
| --- | ---: | ---: | ---: |
| 740500–750799 | 30,139,007,343,283 | 10,300 | 242 |
| 750800–761999 | 510,830,632,937 | 11,200 | 15,487 |
| 762000–774999 | 30,139,007,343,283 | 13,000 | 348 |
| 775000–831999 | 30,139,007,343,283 | 57,000 | 1,738 |

[SevenCubes345](ClassicalNumberTheory/SevenCubes345.lean) adds 14 five-cube bands through 345,000,000. With the search starting at 7400 for 17 and at zero for 23, the respective six-cube upper bounds become 2,100,209,000,000 and 4,197,615,000,000. Each bound still requires the remainder to avoid the corresponding prime.

[SevenCubes345Sieve](ClassicalNumberTheory/SevenCubes345Sieve.lean) uses six overlapping searches for 47. In the final band a failure must be divisible by 47 × 53 × 59 × 71 × 83 × 89 = 77,081,860,213. Combining this divisor with the two remainder conditions leaves at most one candidate per row. Lean reconstructs the preceding point from the row index and verifies its congruences independently. Only the Watson witness needs to be supplied when a candidate survives.

[SevenCubesShiftTable](ClassicalNumberTheory/SevenCubesShiftTable.lean) checks all 17,815 witnesses and joins these rows to the previous classification. The preceding congruent point can now lie below both cubes, so the checker compares residues directly to avoid truncated subtraction. Reproduce with `python3 -B scripts/generate_seven_shift17.py` and verify with `lake build ClassicalNumberTheory.SevenCubesShiftTable`.

Lake disables asynchronous elaboration inside library modules to keep the large kernel checks sequential. When checking SevenCubesBands directly, use `lake env lean -DElab.async=false ClassicalNumberTheory/SevenCubesBands.lean`.

### Natural density one

[SevenCubesAsymptotic](ClassicalNumberTheory/SevenCubesAsymptotic.lean) proves `seven_density_one`. Write E(N) for the number of integers in [0,N) that are not sums of seven nonnegative cubes. For every positive integer d there is a threshold T such that **d E(N) < N for every N ≥ T**. This integer formulation permits a sparse infinite exceptional set. It does not settle the exact classification beyond the finite cutoff.

The interval version `seven_interval_density_one` bounds the number of exceptions in [B,B+L) by less than L/d for all sufficiently large L, uniformly for B ≤ aL with any fixed natural number a. Taking a = 1 and B = L includes every sufficiently large dyadic interval.

The key is to reuse the same prime cluster at every scale. Starting with the divisor cover, each extension multiplies its reach by at least five. For n ≥ 12 the sieve bound satisfies Yk(n+2) ≤ 5 Yk(n), so the extension pays for one new prime and one additional reserved prime. After preparing 8r slots, choose a narrow cluster above the starting product. Further extensions avoid the entire cluster. This gives a terminal block with at most a 2⁻ʳ fraction of exceptions at every sufficiently large endpoint. Strong induction then gives 2ʳ E(N) ≤ N + C for a constant C depending only on r.

### Short intervals and consecutive squares

[SevenCubesShort](ClassicalNumberTheory/SevenCubesShort.lean) proves that for each fixed r, **every sufficiently large pair of consecutive squares strictly encloses a run of r consecutive seven-cube sums**. The starting point can vary with the pair of squares. The proof gives no numerical threshold.

The general result applies to [B,N) of positive length L = N−B. For each positive integer d there is a constant C depending only on d such that if L³ ≥ CN, fewer than L/d integers in the interval are exceptions. To prove this, `SevenCover.terminal_width` bounds the cube of each block length by a constant times its endpoint. The proof removes complete blocks until it reaches the left boundary or the fixed initial segment. For each precision r, the remaining error satisfies

    (max(2ʳ E − L, 0))³ ≤ Kᵣ N

where E counts exceptions in [B,N). In particular, the estimate is uniform in B.

For any m, a possibly larger constant works for every pattern of at most m nonnegative offsets bounded by L/2. More than L/4 distinct starting positions translate the entire pattern into seven-cube sums inside the interval. Each exception rules out at most m starts. Taking consecutive offsets gives `seven_short_runs`. The open gap between n² and (n+1)² contains 2n integers, so the length condition holds for all sufficiently large n.

### Arbitrarily long runs of seven-cube sums

[SevenCubesClusters](ClassicalNumberTheory/SevenCubesClusters.lean) proves `seven_consecutive`. For every length r and cutoff A, there exists B > A such that every integer in [B,B+r) is a sum of seven nonnegative cubes. The theorem gives no upper bound on the next such B and leaves open the possibility of isolated exceptions.

The argument uses only integer estimates.

1. If every sufficiently large dyadic interval contained at most m primes congruent to 5 modulo 6, the number of such primes below X would grow by at most m at each doubling. The multiples of primes above the cutoff X would account for at most 2mY/X integers up to Y. For suitable X and Y this contradicts the finite sieve lower bound for integers congruent to 5 modulo 6 with no smaller class prime factor.
2. Split a prime-rich interval into 100 equal parts. One part supplies as many distinct primes as needed with 1200k ≤ 101p and p < 12k for a common k. Choose a further class prime Q larger than their product P. The interval starting at 1800(kQ)³ of length 6PQ satisfies all the Watson inequalities.
3. With 8s primes, `seven_dense_intervals` gives an uncovered fraction at most 2⁻ˢ. Taking s = r+1 and length greater than 2r leaves a valid starting point, since each missed integer spoils at most r starts.

### Unbounded counts for seven cubes

[SevenCubesManyModuli](ClassicalNumberTheory/SevenCubesManyModuli.lean) proves two lower bounds for sums of seven nonnegative cubes.

| Interval | Condition | Minimum number of distinct sums | Lean theorem |
| --- | --- | --- | --- |
| [0,N) | N ≥ 456 × 10³⁷¹ | ⌈99N/100⌉ | `seven_prefix_count_99` |
| [N,2N) | N ≥ 10³⁷⁵ | ⌈99N/100⌉ | `seven_dyadic_count_99` |

The proof reserves 54 primes from 41039 to 42023. The Chinese remainder theorem bounds the number of indices whose residues are all at least 3693. This gives at least 99.3% coverage in each complete block. For [0,N), the four-modulus bound handles the remaining prefix. For [N,2N), a bound on the block width controls the loss at the left endpoint. Neither count rules out individual exceptions.

#### Error bounds for arbitrary factor lists

Let P be the product of m factors p, and let PQ be a squarefree product of class primes. Suppose every factor satisfies the two Watson inequalities in `ManyModuli.count_window` for the same B, Q and residue cutoff k. In the interval [B,B+6PQ), at most 6Q × ∏ max(p−k,0) integers remain uncovered.

If each p ≤ 12k, the uncovered fraction is at most (11/12)ᵐ. Since 2 × 11⁸ ≤ 12⁸, `ManyModuli.count_halving` bounds it by 1/2ʳ whenever m ≥ 8r. The result applies to a supplied block. The density-one argument above constructs such a block at every sufficiently large endpoint.

#### Four moduli for all prefixes

[SevenCubesFourModuli](ClassicalNumberTheory/SevenCubesFourModuli.lean) proves `seven_prefix_count_31`. For every natural number N, at least ⌈31N/100⌉ distinct integers in [0,N) are sums of seven nonnegative cubes. The finite classification supplies the induction base.

Let P be the product of 641, 647, 653 and 659. A strengthened fill lemma reserves these primes while selecting Q, so that PQ remains a product of distinct class primes. In a block of length 6PQ, index targets by t and write j = ⌊t/(6Q)⌋. If j modulo any reserved prime p is below 58, the base t modulo 6pQ is below 348Q and the Watson inequalities hold for modulus 3pQ. The Chinese remainder theorem bounds the number of missed indices by 6Q × 583 × 589 × 595 × 601. Injectivity converts the count of successful indices to a count of distinct targets.

The four-modulus argument improves the prefix bound. The single-modulus argument below also applies to short intervals with an arbitrary left endpoint.

#### Single-modulus count

[SevenCubesDensity](ClassicalNumberTheory/SevenCubesDensity.lean) proves `seven_prefix_count`. For every natural number N, at least ⌈N/10⌉ distinct integers in [0,N) are sums of seven nonnegative cubes. This counts targets, allowing zero, without an upper cutoff. It leaves open which individual integers above the finite range are represented.

For N ≥ 857681 take the largest x with 3x³ ≤ 2N. The fill lemma supplies a product Q of distinct primes congruent to 5 modulo 6 with x < Q ≤ 23x/20. In the last 6Q integers before N, take the representative of each residue d³ + 3Q modulo 6Q for 0 ≤ d ≤ ⌊3Q/5⌋. Cubing is injective modulo 3Q, and the shift by 3Q ensures the opposite parity needed by Watson’s identity. These targets account for more than a tenth of the block. Strong induction handles the preceding prefix.

For any interval [B,N) with 2N ≤ 3K³, `seven_interval_count` guarantees at least (N − B − 7K)/10 targets. The 7K allowance bounds the length of a partial block at the left edge. For example, the last 10¹¹ integers before 10³⁰ contain at least 3 × 10⁹ represented integers.

### Descent beyond the verified interval

[SevenCubesTail](ClassicalNumberTheory/SevenCubesTail.lean) proves `seven_classification_iff_scaled`. The full classification is equivalent to representing every target satisfying `SevenRemaining`. A least failure above 454 must exceed 575,930,368,001,290,740, satisfy every applicable test in `SevenLiftObstructions`, miss every Watson window and have one of the following forms.

- No prime cube divides it.
- It exceeds 1,319,475,050,511,000,000 and equals p³ e for a prime p ≥ 142709 and one of the 17 known exceptions e.

[SevenCubesDescent](ClassicalNumberTheory/SevenCubesDescent.lean) gives the two alternatives by scaling from a smaller quotient. For a ≥ 2, the 83 and 59 tests in [SevenCubesLift](ClassicalNumberTheory/SevenCubesLift.lean) cover a³ e through 757,150,426,779,000,000. The 71 test begins at 1,016,900,674,689,518,834. No exception is divisible by 71. If 71 divides a, scaling a representation of 71³ e suffices.

[SevenCubesScaledTable](ClassicalNumberTheory/SevenCubesScaledTable.lean) covers the open gap between those tests for all 17 exceptions. Of 326,343 pairs (a,e), 263,757 have gcd(a,30030) > 1 and follow from the small-divisor theorem. Each remaining pair has a 43-bit Watson witness. Reproduce the table with `python3 scripts/generate_seven_scaled.py` and verify it with `lake build ClassicalNumberTheory.SevenCubesTail`. Since 142708³ × 454 fits the new bound, `isSumCubes_seven_scaled_divisor` also covers arbitrarily large multipliers with a divisor from 2 through 142708.

### Three choices of centres for paired cubes

[SevenCubesWeighted](ClassicalNumberTheory/SevenCubesWeighted.lean) proves `seven_weighted_triple`. For natural numbers A, t and k with k ≤ A², at least two of the three choices d = 6, 20, 72 give a sum of seven nonnegative cubes at t³ + dA³ + 6Ak. The result has no size cutoff.

| d | Centres of the three pairs | Form representing k | Obstruction for this form |
| ---: | --- | --- | --- |
| 6 | A, A, A | x² + y² + z² | 4ⁱ(8j + 7) |
| 20 | A, A, 2A | x² + y² + 2z² | 4ⁱ(16j + 14) |
| 72 | A, 2A, 3A | x² + 2y² + 3z² | 4ⁱ(16j + 10) |

Each pair contributes (B+x)³ + (B−x)³ = 2B³ + 6Bx². The bound on k keeps all bases nonnegative. After stripping factors of four, the three obstruction sets are disjoint. At most one construction can therefore fail.

For a single target, `isSumCubes_seven_weighted_window` uses A > 0 and d = 20 or 72. It suffices that n lies between t³ + dA³ + 6A and t³ + (d+6)A³ inclusive and is congruent to the lower endpoint modulo 12A. This forces k to be odd. For example, 26 passes with A = 1, t = 0 and d = 20, although no Watson window exists for 26. The reduction `seven_classification_iff_weighted` excludes both weighted constructions from the remaining proof obligation using their full obstruction tests.

### Two constructions for one target

[SevenCubesOverlap](ClassicalNumberTheory/SevenCubesOverlap.lean) sets A = 3B with B positive. Use the seventh base t for d = 72 and t + 6B for d = 20. Both constructions give the same residue t³ modulo 18B. The theorem `isSumCubes_seven_overlap` covers that residue in the intersection of the following closed intervals.

- [t³ + 1944B³, t³ + 2106B³]
- [(t + 6B)³ + 540B³, (t + 6B)³ + 702B³]

The two quotients k and ℓ satisfy k − ℓ = (t + 3B)² − 3(5B)². If both forms failed, k would equal 4ⁱ(16j + 10) and ℓ would equal 4ᵘ(16v + 14). When exactly one exponent is zero, their difference is 2 modulo 8, impossible for x² − 3y². When both are positive, x and y must both be even and the equation descends by four. When both are zero, dividing by four would give 3 modulo 4, also impossible.

For 11B ≤ 2t and 4t ≤ 23B, `isSumCubes_seven_overlap_band` covers **every n ≡ t³ (mod 18B)** from 2163B³ through 2222B³. No parity condition is needed. With B = 4 and t = 22, the targets 139240 and 138664 have quotient pairs (58,102) and (50,94) respectively. Both pairs are even. In the first pair the 72 construction fails, and in the second the 20 construction fails. The congruence remains essential to the proof, so this does not give full interval coverage.

### Progressions in all 90 residue classes

The congruence modulo 18B above forces n modulo 9 to be 0, 1 or 8. [SevenCubesUnequal](ClassicalNumberTheory/SevenCubesUnequal.lean) removes that restriction by using the 20 form at scale 5B with seventh base t and the 72 form at scale B with seventh base t + 10B. The quotients satisfy 5k − ℓ = 5(t + 5B)² − 363B². If both forms failed, the left side modulo 8 would be 0, 4 or 6. For odd B the right side is 1, 2 or 5.

For odd B ≥ 10000, choose t from 4B through 4B + 29. Every n in [2818B³, 2822B³] with n ≡ t³ + 2500B³ modulo 30B is a sum of seven nonnegative cubes. Two consequences are formalized.

- When B ≡ 1 modulo 90, `seven_unequal_all_residues` supplies a progression of step 90B in **each** residue class modulo 90. The first term is in the first 90B integers of the band. Other members of the same residue class modulo 90 may still be uncovered.
- When B ≡ 1 modulo 5, `seven_unequal_neighbors` pairs the choices 4B and 4B + 1. For B = 9999991 this proves representability of 2817992391406848197945264 and its successor. Their residues modulo 9 are 2 and 3, so neither can use the earlier congruence modulo 18B.

### Explicit gaps for arbitrary progressions

[SevenCubesProgressions](ClassicalNumberTheory/SevenCubesProgressions.lean) allows any positive step M, including multiples of 30. If N ≥ 2818(10000M + 1)³, then every residue r modulo M has a seven-cube sum a ≥ N with (a − N)³ < 10NM³. In particular, `seven_progression_hit` gives an index i with i³ < 10N for which N + Mi is represented. This controls the waiting time along the progression. It leaves open whether i = 0 works.

Choose B by rounding the integer cube root of N/2818 down to 1 modulo 2M. The band still contains the next 30MB integers starting at N. The thirty roots in the unequal-scale construction cover every residue modulo 30. Once the initial residue matches r modulo 30, advancing by 30B changes the target by 30 modulo 30M because B ≡ 1 modulo M. This aligns the desired progression without requiring M and 30 to be coprime.

For every N ≥ 455, `seven_nearby_pair` gives a ≥ N with (a − N)³ < 10N such that both a and a + 1 are represented. The proof uses the finite classification for N below its upper endpoint and the neighboring roots with M = 5 above it. Consequently **every two consecutive positive squares strictly enclose two consecutive seven-cube sums**. The distance estimate suffices for n ≥ 22 between n² and (n + 1)². For 1 ≤ n ≤ 21 the first two interior integers work except at n = 7, where the proof uses 51 and 52.

### Even targets with either parity of the seventh cube

[SevenCubesEven](ClassicalNumberTheory/SevenCubesEven.lean) proves that an even target in the two descent cases has residue 2, 4 or 6 modulo 8. Write `n = 8t³ + m q` with `m = 3A` odd. For residue 4 any such modulus works in the residue test. For residue 2 require `m ≡ 3 (mod 4)`, and for residue 6 require `m ≡ 1 (mod 4)`. Then `q/2 − A²` is 1 or 2 modulo 4. When the remainder is between `6A³` and `12A³`, Legendre’s theorem supplies three squares with bases at most A, giving six paired cubes.

The theorem `isSumCubes_seven_of_mixed_cover` permits each root to use either the even cube or the shifted Watson criterion. The tests apply both choices to 116,296,091,002,840,004. The even-window argument through 159,000,000,000,000,000 requires a qualifying small root. The three-step proof independently covers the entire band.

### Mixed scan inside the new finite range

[SevenCubesMixedSweep](ClassicalNumberTheory/SevenCubesMixedSweep.lean) treats even targets from 115,128,164,368,392,425 through 124,000,000,000,000,000. The common period is 61,452,453. The control uses the shifted Watson window modulo 1,307,499. The mixed runs also use the eligible even windows modulo 690,477 and 740,391.

| Scan | Remaining intervals | Sum of their lengths | Root residues covered at least |
|---|---:|---:|---:|
| Watson only | 48 | 52,623,080 | 8,829,373 |
| Mixed, n mod 8 = 2 | 109 | 42,241,091 | 19,211,362 |
| Mixed, n mod 8 = 4 | 144 | 31,639,385 | 29,813,068 |
| Mixed, n mod 8 = 6 | 111 | 39,379,300 | 22,073,153 |

The kernel checks the interval counts and summed lengths. Subtracting those lengths from the period gives conservative coverage bounds even without assuming disjointness. These are counts of root residues. The theorem `seven_even_failure_in_gaps` proves that any even failure in the band must have its unique scaled root in a surviving interval. No claim of complete coverage follows.

### Automatic scan inside the extended range

[SevenCubesSweep](ClassicalNumberTheory/SevenCubesSweep.lean) implements a conservative version of Siksek’s Algorithm 1. It checks each proposed deletion for both offsets and retains any unchecked suffix. `CubeSweep.lift` applies the scan to translated gaps at the next period.

For 20,005,961,234,702,905 through 22,478,000,000,000,000 the first scan uses moduli 739623 and 783561. Of 79,139,661 root residues, 18,821,769 are covered. The remaining 182 intervals have total length 60,317,892. The theorem `isSumCubes_seven_of_sweep` requires a matching root outside those intervals. The independent ascent proof now covers this entire interval, including targets missed by the scan.

### Historical test window inside the extended range

For `40892468475485 ≤ n ≤ 40959375979345`, the theorem `isSumCubes_seven_window_90339` applies whenever some `0 ≤ d ≤ 27001` has opposite parity to `n` and satisfies `d³ ≡ n (mod 90339)`. This sufficient condition covers a subset of the interval. The test suite also verifies a tower step from period 90339 to 451695, with five remaining gaps. A tower may overestimate its gaps. Closing it requires checking every surviving interval.

## Related Formalizations & Prior Work

These classical theorems have significant prior and concurrent formalizations in interactive theorem provers:

- **Isabelle/HOL AFP `Three_Squares`** — <https://www.isa-afp.org/entries/Three_Squares.html> (established Archive of Formal Proofs entry formalizing Legendre's three-square theorem in Isabelle/HOL).
- **Isabelle/HOL AFP `Polygonal_Number_Theorem`** — <https://www.isa-afp.org/entries/Polygonal_Number_Theorem.html> (Archive of Formal Proofs entry formalizing the polygonal number theorem in Isabelle/HOL, covering the same result as `cauchy_polygonal_number_theorem`).
- **Lean 4 `arclabs561/geometry-of-numbers`** — <https://github.com/arclabs561/geometry-of-numbers> (formalizes three-square and polygonal-number results using Minkowski's geometry of numbers and `native_decide` for Cauchy tables; by contrast, the 3D Hermite and genus-reduction lemmas of `ClassicalNumberTheory` use integer arithmetic instead of Minkowski's theorem, and its tables avoid `native_decide`; its representation theorems do use Mathlib's Dirichlet theorem).
- **Lean 4 `jtraverso/three-squares-gauss-legendre`** — <https://github.com/jtraverso/three-squares-gauss-legendre> (three-square theorem using Minkowski's theorem, registered as [PALOMAR-2026-11-07-000011](https://palomar-registry.org/entry?id=PALOMAR-2026-11-07-000011&version=1)).
- **Meta `facebookresearch/atlas-lean` PR `#35989`** — <https://github.com/facebookresearch/atlas-lean/pull/35989> (merged December 2026; Lean 4 proof of the smallest positive integer not represented by each of four diagonal ternary forms, including `X² + 2Y² + 3Z²`; a different question from the congruence classes proved here).
- **`lefttosolve2/open-math-agents` PR `#211303`** — <https://github.com/lefttosolve2/open-math-agents/pull/211303> (merged December 2026; Lean 4 proof of the harder, sufficiency direction of Legendre's three-square theorem: every natural number not of the form `4^a(8b + 7)` is a sum of three squares).
- **Meta `facebookresearch/atlas-lean` PR `#10002`** — <https://github.com/facebookresearch/atlas-lean/pull/10002> (merged November 2026; Lean 4 proof of `wieferich_g_three`: every natural number is a sum of nine cubes, and some natural number, namely `23`, is not a sum of eight, so `g(3) = 9`). It predates `v0.3.0` and is the closest prior formalization found so far of `wieferich_kempner_nine_cubes` and `waring_g_three`. Like this library, it combines the three-square theorem, shifted-bitset tables checked with `decide +kernel`, and a cube ascent; its large-number argument is different. It does not include the eight-cube theorem.
- **Isabelle/HOL AFP `Wieferich_Kempner`** — <https://www.isa-afp.org/entries/Wieferich_Kempner.html> (J. Chen, 2024; every nonnegative integer is a sum of nine nonnegative cubes, following Nathanson's *Additive Number Theory: The Classical Bases* and building on the AFP `Three_Squares` entry). It concerns nine cubes only and does not include the eight-cube theorem.
- **Meta `facebookresearch/atlas-lean` PR `#32032`** — <https://github.com/facebookresearch/atlas-lean/pull/32032> (merged December 2026; Lean 4 proof that `239` needs nine cubes, stated as `IsLeast {s | IsSumOfCubes s 239} 9`, with no claim about other exceptions).
- **`yunyougu50-create/waring-lean4`** — <https://github.com/yunyougu50-create/waring-lean4> (Lean 4 Waring formalization whose README reports a proof that `23` needs nine cubes, `g(3) ≥ 9`, and states that the upper bound `g(3) ≤ 9` is not included; not independently checked here).
- **`lean-eval` problem `wieferich_g_three`** — <https://lean-lang.org/eval/problems/wieferich_g_three/> (Lean benchmark statement of `g(3) = 9`; on 2026-12-31 the problem page showed the statement with `sorry` and no accepted proof, and the leaderboard was not checked). PR `#10002` above proves a statement adapted from this problem.
- **`tomato414941/truth-mines` PR `#39`** — <https://github.com/tomato414941/truth-mines/pull/39> (merged 11 December 2026; Lean 4). It proves that `23` and `239` are not sums of eight cubes, that every integer in `[455, 8042]` is a sum of seven cubes and `454` is not (`siksek_seven_cubes_sharp_threshold_454`), that every integer in `[8043, 64336]` is a sum of six cubes (`isSumOfCubes_six_8043_to_64336`), and a cube ascent lemma (`dickson_cube_ascent`). It predates `v0.3.0` and overlaps with `CubeTables` and `CubeAscent`; its tables count representations with the digits of a large power, not with bitsets. Its range statements are finite. Read at the merge commit `a7e3292`, not rebuilt here; on 1 January 2027 these files were no longer at the same path on that repository's `main`.
- **`lefttosolve2/open-math-agents` PR `#113220`** — <https://github.com/lefttosolve2/open-math-agents/pull/113220> (merged 9 December 2026; Lean 4). It reduces a question on partitions into cubes (OEIS A379399) to two hypotheses, one of which (`H1`) is Dickson's eight-cube theorem for `n > 239`. The theorem is assumed there, not proved.

The cube entries above concern nine cubes, single exceptions, or finite ranges, or assume the eight-cube theorem; `dickson_eight_cubes` (every `n ∉ {23, 239}` is a sum of eight cubes) is not proved in any of them. This list may be incomplete, and no claim of priority is made.

### Ternary forms: earlier Lean 4 proofs

Full Lean 4 results for every ternary form treated in this library exist elsewhere, and they predate `RegularTernary`:

- **`KitaKen1/lean-eval-conway-schneeberger-fifteen`** (Kenta Kitamura) — <https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen> (August 2026; Lean 4 proof of the Conway–Schneeberger fifteen theorem). It contains the full characterization of `X² + 2Y² + 3Z²` (`represents_123_iff`) and the sufficiency direction for `X² + Y² + 2Z²` (`represents_112`), along with other ternary forms. `RegularTernary` follows its reduction of `X² + 2Y² + 3Z²` to three squares through `6n`.
- **S. D. Kominers, *A Fibonacci Analogue of the Fifteen Theorem*** — [Hexagon 2611.00357](https://hexagonmath.org/2611.00357v1), with Lean 4 code at <https://github.com/scduko/Fibonacci-Universality-Criterion> (November 2026). It contains full characterizations of `X² + Y² + 3Z²`, `X² + 2Y² + 3Z²` (`regular123_criterion`), and `X² + 2Y² + 5Z²`.
- **Meta `facebookresearch/atlas-lean` PR `#32145`** — <https://github.com/facebookresearch/atlas-lean/pull/32145> (merged December 2026). It contains full characterizations of `X² + Y² + 2Z²` (`dickson_one_one_two`) and `X² + 2Y² + 2Z²` (`dickson_one_two_two`).
- **`lefttosolve2/open-math-agents` PR `#342411`** — <https://github.com/lefttosolve2/open-math-agents/pull/342411> (merged 23 December 2026). It proves regularity (`n` is represented whenever it is represented modulo every positive integer) for 95 diagonal ternary forms listed by Jones and Pall, including `X² + Y² + 2Z²`, `X² + 2Y² + 3Z²`, and `2X² + 5Y² + 10Z²`; its final statement uses 90 of them.
- **`lefttosolve2/open-math-agents` PR `#334339`** — <https://github.com/lefttosolve2/open-math-agents/pull/334339> (merged 30 December 2026). It proves regularity of the same 95 forms by the same method, for a different final statement.

The last two entries state regularity rather than explicit congruence conditions; no explicit condition for `2X² + 5Y² + 10Z²` was found in the sources checked. All five entries were read at source but not rebuilt here. What this library proved up to `v0.4.0` is narrower: genus-reduction lemmas at determinants `6` and `100`, representation of `M ≡ 7 (mod 40)` by `2X² + 5Y² + 10Z²`, and representation by `X² + 2Y² + 3Z²` of `M ≡ 11 (mod 24)` and of odd multiples of `3`, the latter with `X` and `Y` not both divisible by `3`. `RegularTernary` completes the last form and `X² + Y² + 2Z²` within this library; for `2X² + 5Y² + 10Z²` only the one class is proved here.

**Mathematical background for eight cubes.** Baer (1913) proved that every integer from about `2.26 · 10¹⁵` on is a sum of eight cubes, and Dickson (1939) completed the theorem by extending a table to `123000` and reaching Baer's bound with the greedy algorithm. The products route used here takes the place of Baer's large-number argument, with a larger bound (about `7.28 · 10¹⁸`) and a larger table. A stronger theorem is known: Siksek (2016) proved that every integer greater than `454` is a sum of seven cubes. That result is not formalized here.

`ClassicalNumberTheory` is offered as a self-contained, deduplicated, zero-`native_decide` Lean 4 library package. Its 3D Hermite and genus-reduction lemmas do not use real analysis, Minkowski's convex body theorem, or `FreeModule.PID`. Its representation theorems, including the three-square theorem, use Mathlib's Dirichlet theorem and so depend on real and complex analysis.

---

## Usage in a Lake Project

Add the dependency to your `lakefile.toml` (pinning the matching Lean/Mathlib `v4.36.0` toolchain):

```toml
[[require]]
name = "ClassicalNumberTheory"
git = "https://github.com/yongkahfai/lean-classical-number-theory"
rev = "v0.4.0"
```

Then import the umbrella module (or any individual submodule) in Lean 4:

```lean
import ClassicalNumberTheory

open ClassicalNumberTheory

#check gauss_eureka
#check legendre_sum_three_squares_iff
#check cauchy_polygonal_number_theorem
#check dickson_2_5_10_of_mod_40
#check regular_1_2_3_of_mod_24
#check regular_1_2_3_of_three_mul_odd
#check wieferich_kempner_nine_cubes
#check not_sum_eight_cubes_23
#check waring_g_three
#check dickson_eight_cubes
#check dickson_eight_cubes_iff
```

All public declarations live under the single unified namespace `ClassicalNumberTheory`.

---

## Design Note: Pure-Integer Reduction and Analytic Dependencies

Rather than invoking Minkowski's convex body theorem on a real Euclidean ball or PID orthogonal-complement splitting over `ℤ`, `ClassicalNumberTheory.Unimodular` proves the elementary integer 3D Hermite inequality

$$27 m_1^3 \le 64 \det H$$

directly via 2D Gauss reduction on the scaled Schur complement (`hermite_three_bound`). For any positive-definite symmetric `3 × 3` integer matrix `G` with `det G = 1`, this immediately yields `m₁ = 1`, after which a single elementary shear matrix over `ℤ` clears row and column `0` and 2D Gauss reduction orthonormalizes the lower-right `2 × 2` block (`unimodular_three_exists_orthonormal`).

All Ankeny (1957) Gram matrices (`N ≡ 3 mod 8`, `2M` with `M` odd, `N ≡ 1, 5 mod 8`, `2X² + 5Y² + 10Z²` on `M ≡ 7 mod 40`, and `X² + 2Y² + 3Z²` on `M ≡ 11 mod 24` and `3 * odd`) verify positive-definiteness via exact integer sum-of-squares identities, so the reduction steps written in this package use integer arithmetic instead of Minkowski's theorem.

**Analytic dependencies.** The package as a whole is not free of real analysis. Two layers must be kept apart:

- *Reduction lemmas.* `hermite_three_bound`, `unimodular_three_exists_orthonormal`, `genus_1_2_3_represents_diag`, and `genus_2_5_10_represents_diag` do not use real analysis or Minkowski's theorem. Tracing every constant their proofs use finds no `Real`, `Complex`, `LSeries`, or Dirichlet theorem. This is a statement about these proofs, not about the modules that contain them: `Dickson2510` and `RegularForm123` also import Dirichlet's theorem.
- *Representation theorems.* The theorems on three squares, three triangular numbers, polygonal numbers, and ternary forms (`2X² + 5Y² + 10Z²`, `X² + 2Y² + 3Z²`, `X² + Y² + 2Z²`) use Mathlib's Dirichlet theorem on primes in arithmetic progressions (`Mathlib.NumberTheory.LSeries.PrimesInAP`), which transitively imports `LSeries`, `Real`, and `Complex`. Importing this package therefore also loads `Mathlib.Analysis` and `Mathlib.MeasureTheory` modules.

CI enforces a narrower, textual rule: no code in this package refers directly to `ℝ`, `Real.sqrt`, `MeasureTheory`, `Mathlib.Analysis`, or `FreeModule.PID`.

**Cube modules (`v0.3.0`).** `CubeAscent`, `CubeTables`, and `CubeRootMod` do not import `SumThreeSquares` and so do not depend on the Dirichlet theorem (they still load some `Mathlib.Analysis` modules through general Mathlib imports such as `Mathlib.Tactic`). `CubeIdentity` and `NineCubes` use `legendre_sum_three_squares_iff` from `SumThreeSquares`, so `wieferich_kempner_nine_cubes` and `waring_g_three` depend transitively on `Mathlib.NumberTheory.LSeries.PrimesInAP`. The new arguments themselves (Dickson's residue lemma modulo `96`, cube roots modulo `5 ^ n`, the integer cube bracket, and the greedy ascent) are elementary. The finite tables are evaluated by the Lean kernel with `decide +kernel` (no `native_decide`), using reversed bitsets so that adding a cube is a right shift.

**Eight-cube modules (`v0.4.0`).** `EightCubesTable`, `EightCubesSieve`, and `EightCubesFill` do not import `SumThreeSquares` and so do not depend on the Dirichlet theorem (they load general Mathlib modules such as `Mathlib.Tactic`). `EightCubesLarge` uses Dickson's residue lemma from `CubeIdentity`, which rests on the three-square theorem, so `eight_cubes_of_ge_B`, `dickson_eight_cubes`, and `dickson_eight_cubes_iff` depend transitively on `Mathlib.NumberTheory.LSeries.PrimesInAP`. The new arguments (the Legendre sieve with error `2^|F|`, the bound `∏ p ≥ 4 / (3|F| + 4) · ∏ (p - 1)` from `p_i ≥ 3i + 2`, the fill lemma, cube roots modulo `g^j · Q` by the Chinese remainder theorem, and the window inequality `(7 + 22³ / g^(3j-3)) · (23/20)³ ≤ 12`) are elementary. The five-cube table is evaluated by the kernel with `decide +kernel`; building `EightCubesTable` takes about `2.7 GB` of memory, so CI builds it in a separate step before the rest of the package.

---

## Module Architecture

```text
ClassicalNumberTheory.Unimodular        (574 lines)
 ├── ClassicalNumberTheory.GaussEureka       (517 lines)
 │    └── ClassicalNumberTheory.SumThreeSquares (556 lines)
 │         ├── ClassicalNumberTheory.CauchyPolygonal (715 lines)
 │         └── ClassicalNumberTheory.RegularTernary  (186 lines)
 ├── ClassicalNumberTheory.Dickson2510       (743 lines)
 └── ClassicalNumberTheory.RegularForm123  (1,145 lines)

ClassicalNumberTheory.CubeAscent        (127 lines, Mathlib only)
 └── ClassicalNumberTheory.CubeTables        (196 lines)
ClassicalNumberTheory.CubeRootMod       (69 lines, Mathlib only)
ClassicalNumberTheory.CubeIdentity      (148 lines, CubeAscent + SumThreeSquares)
 └── ClassicalNumberTheory.NineCubes         (178 lines, CubeIdentity + CubeRootMod + CubeTables)
ClassicalNumberTheory.EightCubesTable   (45 lines, CubeTables)
 └── ClassicalNumberTheory.SevenCubesTable (66 lines)
ClassicalNumberTheory.EightCubesSieve   (572 lines, Mathlib only)
 └── ClassicalNumberTheory.EightCubesFill    (289 lines)
      └── ClassicalNumberTheory.EightCubesLarge (204 lines, + CubeIdentity + CubeRootMod)
           └── ClassicalNumberTheory.EightCubes (74 lines, + EightCubesTable)
            └────────────────────┬────────────────────┘
ClassicalNumberTheory.SevenCubesIdentity (96 lines)
ClassicalNumberTheory.SevenCubesRoot (83 lines)
ClassicalNumberTheory.SevenCubesCriterion (145 lines)
ClassicalNumberTheory.SevenCubesCertificates (104 lines)
ClassicalNumberTheory.SevenCubesCoverage (133 lines)
ClassicalNumberTheory.SevenCubesWide (51 lines)
ClassicalNumberTheory.SevenCubesAscent (105 lines)
ClassicalNumberTheory.SevenCubesBands (595 lines)
ClassicalNumberTheory.SevenCubesSweep (133 lines)
ClassicalNumberTheory.SevenCubesDescent (120 lines)
ClassicalNumberTheory.SevenCubesEven (132 lines)
ClassicalNumberTheory.SevenCubesMixedSweep (112 lines)
ClassicalNumberTheory.SevenCubesThreeStep (251 lines)
ClassicalNumberTheory.SevenCubesDensity (208 lines)
ClassicalNumberTheory.SevenCubesFourModuli (274 lines)
ClassicalNumberTheory.SevenCubesManyModuli (364 lines)
ClassicalNumberTheory.SevenCubesClusters (267 lines)
ClassicalNumberTheory.SevenCubesAsymptotic (285 lines)
ClassicalNumberTheory.SevenCubesShort (173 lines)
ClassicalNumberTheory.SevenCubesLift (466 lines)
ClassicalNumberTheory.SevenCubesGap (304 lines)
ClassicalNumberTheory.SevenCubesGapTable (4635 lines)
ClassicalNumberTheory.SevenCubesShift17 (194 lines)
ClassicalNumberTheory.SevenCubes345 (126 lines)
ClassicalNumberTheory.SevenCubes345Sieve (91 lines)
ClassicalNumberTheory.SevenCubesShiftTable (3626 lines)
ClassicalNumberTheory.SevenCubesScaled (64 lines)
ClassicalNumberTheory.SevenCubesScaledTable (3931 lines)
ClassicalNumberTheory.SevenCubesTail (75 lines)
ClassicalNumberTheory.SevenCubesWeighted (147 lines)
ClassicalNumberTheory.SevenCubesOverlap (122 lines)
ClassicalNumberTheory.SevenCubesUnequal (146 lines)
ClassicalNumberTheory.SevenCubesProgressions (170 lines)
                       ClassicalNumberTheory.lean (107 lines)
```

| Module | LF Lines | Bytes | Summary |
| :--- | :---: | :---: | :--- |
| `ClassicalNumberTheory/Unimodular.lean` | `574` | `28,222` | 2D Gauss reduction, Bézout `SL(3, ℤ)` extension, elementary 3D Hermite bound (`27 * m₁³ ≤ 64 * det H`), `det = 1 ⟹ G ≅ I₃` by integer arithmetic |
| `ClassicalNumberTheory/GaussEureka.lean` | `517` | `26,839` | Ankeny (1957) auxiliary prime construction for `N ≡ 3 (mod 8)` and `gauss_eureka` |
| `ClassicalNumberTheory/SumThreeSquares.lean` | `556` | `27,885` | `2M` (`M` odd), `N ≡ 1, 5 (mod 8)`, `4^a(8b + 7)` necessity and descent, full Legendre iff |
| `ClassicalNumberTheory/CauchyPolygonal.lean` | `715` | `37,327` | Standalone `tri` and 0-indexed `polygonalNumber`, Nathanson (1987) lemma, 291-node kernel-checked overlap chain, `∀ k ≥ 3, ∀ n : ℕ` |
| `ClassicalNumberTheory/Dickson2510.lean` | `743` | `38,625` | `det = 100` genus reduction and congruence-class representation for `2X² + 5Y² + 10Z²` on `M ≡ 7 (mod 40)` |
| `ClassicalNumberTheory/RegularForm123.lean` | `1,145` | `58,366` | `det = 6` genus reduction and congruence-class representation for `X² + 2Y² + 3Z²` on `M ≡ 11 (mod 24)` and `3 * odd` (non-radical) |
| `ClassicalNumberTheory/RegularTernary.lean` | `186` | `8,650` | `X² + Y² + 2Z²` and `X² + 2Y² + 3Z²` characterized through three squares at `2n` and `6n` (after Kitamura) |
| `ClassicalNumberTheory/CubeAscent.lean` | `127` | `5,927` | `IsSumCubes`, eight- and nine-cube unfolding, greedy cube ascent (Dickson 1928, Lemma 3, integer form), integer cube bracket |
| `ClassicalNumberTheory/CubeTables.lean` | `196` | `7,891` | Reversed-bitset kernel tables up to `40000` (`decide +kernel`), soundness and completeness of the tables, `23` and `239` not sums of eight cubes |
| `ClassicalNumberTheory/CubeRootMod.lean` | `69` | `3,217` | Cube roots modulo `M` when `3 ∤ φ M`, and modulo `p ^ k` for primes `p ≡ 2 (mod 3)` |
| `ClassicalNumberTheory/CubeIdentity.lean` | `148` | `7,026` | Six-cube identity, six cubes from `6 A (A² + k)`, Dickson's residue lemma modulo `96` with `γ ≤ 22` |
| `ClassicalNumberTheory/NineCubes.lean` | `178` | `8,308` | Dickson 1928 §3 for `s > 9 · 5¹²`, ascent below, `wieferich_kempner_nine_cubes`, `waring_g_three` |
| `ClassicalNumberTheory/EightCubesTable.lean` | `45` | `1,577` | Kernel-checked five-cube table on `[1290741, 5290741]` (`decide +kernel`, about 2.7 GB to build), sharp control at `1290740` |
| `ClassicalNumberTheory/EightCubesSieve.lean` | `572` | `25,727` | Trial-division primality, Legendre sieve with error `2^|F|`, `p_i ≥ 3i + 2` product bound, bound on the least prime `≡ 5 (mod 6)` not dividing `n` |
| `ClassicalNumberTheory/EightCubesFill.lean` | `289` | `12,333` | Products of distinct primes `≡ 5 (mod 6)`, 42-step divisor chain, doubling, Euclid's argument, fill lemma for `x ≥ 83` |
| `ClassicalNumberTheory/EightCubesLarge.lean` | `204` | `9,877` | Cube roots modulo `g^j · Q` (Chinese remainder theorem), window inequality, eight cubes for `n ≥ 12 · 83³ · 101⁶` |
| `ClassicalNumberTheory/EightCubes.lean` | `74` | `3,100` | Ascents `5 → 8` and `6 → 8` from the tables, `dickson_eight_cubes`, `dickson_eight_cubes_iff` |
| `ClassicalNumberTheory/SevenCubesTable.lean` | `66` | `2,643` | Checks all 455 small cases, extends the six-cube table to 50000 and joins the overlapping ascent intervals |
| `ClassicalNumberTheory/SevenCubesIdentity.lean` | `96` | `3,950` | Watson's identity and Siksek's single-modulus criterion |
| `ClassicalNumberTheory/SevenCubesRoot.lean` | `83` | `3,646` | Unique scaled cube roots for squarefree moduli and their restrictions |
| `ClassicalNumberTheory/SevenCubesCriterion.lean` | `145` | `6,426` | Integer form of the multi-modulus criterion in Siksek (2016), Proposition 2.2 |
| `ClassicalNumberTheory/SevenCubesCertificates.lean` | `104` | `4,714` | Sound interval certificates and the one-tenth window of Siksek Lemma 2.3 |
| `ClassicalNumberTheory/SevenCubesCoverage.lean` | `133` | `5,548` | Periodic gap lifting, checked sieve steps and a test family modulo 90339 |
| `ClassicalNumberTheory/SevenCubesWide.lean` | `51` | `1,890` | Restricted five-cube table and exact seven-cube classification through 40892468475484 |
| `ClassicalNumberTheory/SevenCubesAscent.lean` | `105` | `4,748` | Prime scaling and a two-step ascent through 89198919315227 |
| `ClassicalNumberTheory/SevenCubesBands.lean` | `595` | `185,777` | Translated three-cube tables and ascent modulo 17 |
| `ClassicalNumberTheory/SevenCubesSweep.lean` | `133` | `5,290` | Automatic periodic interval scan for both offsets |
| `ClassicalNumberTheory/SevenCubesDescent.lean` | `120` | `5,033` | Least counterexamples and scaled exceptions |
| `ClassicalNumberTheory/SevenCubesEven.lean` | `132` | `5,606` | Even seventh cubes and mixed root covers |
| `ClassicalNumberTheory/SevenCubesMixedSweep.lean` | `112` | `4,764` | Verified mixed scan for even targets |
| `ClassicalNumberTheory/SevenCubesThreeStep.lean` | `251` | `53,220` | Three-step ascent across a gap by scaling modulo 23 |
| `ClassicalNumberTheory/SevenCubesDensity.lean` | `208` | `8,883` | Unbounded counts in prefixes and short intervals |
| `ClassicalNumberTheory/SevenCubesFourModuli.lean` | `274` | `12,291` | Four simultaneous Watson moduli and a 31 percent prefix bound |
| `ClassicalNumberTheory/SevenCubesManyModuli.lean` | `364` | `16,620` | Large prefix and dyadic counts using 54 simultaneous moduli |
| `ClassicalNumberTheory/SevenCubesClusters.lean` | `267` | `11,774` | Prime clusters and arbitrarily long runs of seven-cube sums |
| `ClassicalNumberTheory/SevenCubesAsymptotic.lean` | `285` | `12,329` | Natural density one for sums of seven nonnegative cubes |
| `ClassicalNumberTheory/SevenCubesShort.lean` | `173` | `7,114` | Uniform short-interval bounds and runs between consecutive squares |
| `ClassicalNumberTheory/SevenCubesLift.lean` | `466` | `22,810` | Two lifts, sparse gap checks and stronger least-failure constraints |
| `ClassicalNumberTheory/SevenCubesGap.lean` | `304` | `14,203` | Shifted prime sieve and checked arithmetic progressions |
| `ClassicalNumberTheory/SevenCubesGapTable.lean` | `4,635` | `3,904,129` | 100472 certified intervals with 161545 Watson witnesses |
| `ClassicalNumberTheory/SevenCubesShift17.lean` | `194` | `9,506` | Shifted inner searches modulo 17 and a two-remainder sieve |
| `ClassicalNumberTheory/SevenCubes345.lean` | `126` | `33,790` | Five cubes through 345 million above the known threshold and two longer six-cube intervals |
| `ClassicalNumberTheory/SevenCubes345Sieve.lean` | `91` | `4,210` | Six outer primes and reconstructed congruence points |
| `ClassicalNumberTheory/SevenCubesShiftTable.lean` | `3,626` | `1,572,965` | 91500 certified intervals with 17815 Watson witnesses |
| `ClassicalNumberTheory/SevenCubesScaled.lean` | `64` | `2,318` | Small-divisor sieve and packed Watson checks for scaled exceptions |
| `ClassicalNumberTheory/SevenCubesScaledTable.lean` | `3,931` | `874,782` | 326343 multiplier and exception pairs between the 59 and 71 windows |
| `ClassicalNumberTheory/SevenCubesTail.lean` | `75` | `3,307` | Reduction of the full classification to the surviving targets |
| `ClassicalNumberTheory/SevenCubesWeighted.lean` | `147` | `6,297` | Three paired-cube constructions and a two-out-of-three guarantee |
| `ClassicalNumberTheory/SevenCubesOverlap.lean` | `122` | `4,780` | Two weighted representations aligned at one target |
| `ClassicalNumberTheory/SevenCubesUnequal.lean` | `146` | `6,627` | Progressions in all classes modulo 90 and consecutive pairs |
| `ClassicalNumberTheory/SevenCubesProgressions.lean` | `170` | `7,685` | Explicit gaps in progressions and pairs between positive squares |
| `ClassicalNumberTheory.lean` | `129` | `9,055` | Umbrella `public import` re-exporting all 51 submodules |
| **Total** | **`24,261`** | **`7,149,627`** | **52 library modules (`-DwarningAsError=true`, `0` warnings)** |

---

## Audited Headline Theorems & `#print axioms`

Verified by running `lake env lean scripts/check_axioms.lean` against the built package (`244` audited theorems):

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
| `genus_1_2_3_represents_diag` | `RegularForm123` | Pos-def `det = 6` form (odd value + non-radical mod-3 isotropic vector) ≅ `diag(1, 2, 3)` | `[propext, Classical.choice, Quot.sound]` |
| `regular_1_2_3_of_mod_24` | `RegularForm123` | `M % 24 = 11 → ∃ X Y Z : ℤ, X² + 2Y² + 3Z² = M` | `[propext, Classical.choice, Quot.sound]` |
| `regular_1_2_3_of_three_mul_odd` | `RegularForm123` | `m0 % 2 = 1 → ∃ U W V : ℤ, U² + 2W² + 3V² = 3*m0 ∧ ¬(3 ∣ U ∧ 3 ∣ W)` | `[propext, Classical.choice, Quot.sound]` |
| `regular_1_1_2_iff` | `RegularTernary` | `(∃ X Y Z : ℤ, X² + Y² + 2Z² = n) ↔ ¬∃ a b, n = 4^a(16b + 14)` | `[propext, Classical.choice, Quot.sound]` |
| `regular_1_2_3_iff` | `RegularTernary` | `(∃ X Y Z : ℤ, X² + 2Y² + 3Z² = n) ↔ ¬∃ a b, n = 4^a(16b + 10)` | `[propext, Classical.choice, Quot.sound]` |
| `IsSumCubes.ascent` | `CubeAscent` | `[lo, hi]` sums of `k` cubes and gaps `3i² + 3i + 1 ≤ hi + 1 - lo` (`i < c`) ⟹ `[lo, c³ + hi]` sums of `k + 1` cubes | `[propext, Quot.sound]` |
| `isSumCubes_six_8043_40000` | `CubeTables` | `8043 ≤ n ≤ 40000 → n` is a sum of 6 cubes | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_455_8042` | `CubeTables` | `455 ≤ n ≤ 8042 → n` is a sum of 7 cubes | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_eight_le_454` | `CubeTables` | `n ≤ 454`, `n ≠ 23, 239 → n` is a sum of 8 cubes | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_nine_le_454` | `CubeTables` | `n ≤ 454 → n` is a sum of 9 cubes | `[propext, Classical.choice, Quot.sound]` |
| `not_sum_eight_cubes_23` | `CubeTables` | `¬∃ a₁ … a₈ : ℕ, 23 = a₁³ + ⋯ + a₈³` | `[propext, Classical.choice, Quot.sound]` |
| `not_sum_eight_cubes_239` | `CubeTables` | `¬∃ a₁ … a₈ : ℕ, 239 = a₁³ + ⋯ + a₈³` | `[propext, Classical.choice, Quot.sound]` |
| `exists_cube_root_mod_of_totient` | `CubeRootMod` | `0 < M`, `3 ∤ φ M`, `gcd(n, M) = 1 → ∃ d < M, d³ ≡ n [MOD M]` | `[propext, Classical.choice, Quot.sound]` |
| `exists_cube_root_mod_prime_pow` | `CubeRootMod` | `p` prime, `p % 3 = 2`, `p ∤ n → ∃ d < p^k, d³ ≡ n [MOD p^k]` | `[propext, Classical.choice, Quot.sound]` |
| `six_mul_cube_identity` | `CubeIdentity` | `x, y, z ≤ m → 6m(m² + x² + y² + z²) = ∑ (m ± x)³ + (m ± y)³ + (m ± z)³` | `[propext]` |
| `exists_six_cubes_of_six_mul` | `CubeIdentity` | `k ≤ A²`, `k ≠ 4^a(8b + 7) → 6A(A² + k)` is a sum of 6 cubes | `[propext, Classical.choice, Quot.sound]` |
| `exists_cube_add_six_mul_sum_three_sq` | `CubeIdentity` | `gcd(E, 6) = 1`, `N ≥ 22³E → ∃ γ ≤ 22, x y z, N = Eγ³ + 6(x² + y² + z²)` | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_nine_of_large` | `NineCubes` | `s > 9 · 5¹² → s` is a sum of 9 cubes | `[propext, Classical.choice, Quot.sound]` |
| `wieferich_kempner_nine_cubes` | `NineCubes` | `∀ n : ℕ, ∃ a₁ … a₉ : ℕ, n = a₁³ + ⋯ + a₉³` | `[propext, Classical.choice, Quot.sound]` |
| `waring_g_three` | `NineCubes` | The least `k` such that every `n` is a sum of `k` cubes is `9` (stated with `sInf`) | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_five_1290741_5290741` | `EightCubesTable` | `1290741 ≤ n ≤ 5290741 → n` is a sum of 5 cubes | `[propext, Classical.choice, Quot.sound]` |
| `not_isSumCubes_five_1290740` | `EightCubesTable` | `1290740` is not a sum of 5 cubes (sharp lower end of the table) | `[propext, Classical.choice, Quot.sound]` |
| `exists_classPrime_le_Yk` | `EightCubesSieve` | Outside any `k ≥ 1` primes `≡ 5 (mod 6)` there is one `≤ 3(3k + 4)2^(k-1) + 1` | `[propext, Classical.choice, Quot.sound]` |
| `sieve_bound` | `EightCubesSieve` | `n ≥ 12 · 83³ · 101⁶`, `g` least prime `≡ 5 (mod 6)` with `g ∤ n` ⟹ `12 · 83³ · g⁹ ≤ n` (`g < 23`), `12 · 83³ · g⁶ ≤ n` (`g ≥ 23`) | `[propext, Classical.choice, Quot.sound]` |
| `exists_classProd_fill` | `EightCubesFill` | `x ≥ 83 → ∃ Q`, product of distinct primes `≡ 5 (mod 6)`, `x < Q ∧ 20Q ≤ 23x` | `[propext, Classical.choice, Quot.sound]` |
| `exists_cube_root_mod_classProd` | `EightCubesLarge` | `g ≡ 5 (mod 6)` prime, `g ∤ n`, `Q` as above ⟹ `∃ d, d³ ≡ n [MOD g^a · Q]` | `[propext, Classical.choice, Quot.sound]` |
| `eight_cubes_of_ge_B` | `EightCubesLarge` | `n ≥ 7283561068220327844 → n` is a sum of 8 cubes | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_eight` | `EightCubes` | `n ≠ 23, 239 → n` is a sum of 8 cubes | `[propext, Classical.choice, Quot.sound]` |
| `dickson_eight_cubes` | `EightCubes` | `n ≠ 23 → n ≠ 239 → ∃ a₁ … a₈ : ℕ, n = a₁³ + ⋯ + a₈³` | `[propext, Classical.choice, Quot.sound]` |
| `dickson_eight_cubes_iff` | `EightCubes` | `IsSumCubes 8 n ↔ n ≠ 23 ∧ n ≠ 239` | `[propext, Classical.choice, Quot.sound]` |
| `sevenCubeExceptions_card` | `SevenCubesTable` | The exception set has cardinality 17 | `[propext, Quot.sound]` |
| `isSumCubes_seven_iff_le_454` | `SevenCubesTable` | Exact classification on [0, 454] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_finite` | `SevenCubesTable` | Seven cubes on [455, 11686266487504] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_of_le` | `SevenCubesTable` | Exact classification on [0, 11686266487504] | `[propext, Classical.choice, Quot.sound]` |
| `exists_three_pronic` | `SevenCubesIdentity` | Every even natural number is a sum of three products x(x+1) | `[propext, Classical.choice, Quot.sound]` |
| `watson_siksek_identity` | `SevenCubesIdentity` | Siksek (2016), equation (4) | `[propext, Quot.sound]` |
| `isSumCubes_watson` | `SevenCubesIdentity` | Six paired cubes and a seventh even cube | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_of_root` | `SevenCubesIdentity` | Lemma 2.1 with integer bounds on the root | `[propext, Classical.choice, Quot.sound]` |
| `existsUnique_siksek_root` | `SevenCubesRoot` | Unique root of 8t³ ≡ n for squarefree M with primes 3 or 5 mod 6 | `[propext, Classical.choice, Quot.sound]` |
| `siksek_root_of_dvd` | `SevenCubesRoot` | The common root reduces to a root for every divisor | `[propext]` |
| `siksek_cube_near_rational` | `SevenCubesCriterion` | The rational-neighborhood alternative forces a cube | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_of_cover` | `SevenCubesCriterion` | Coverage of all root residues implies seven cubes for odd targets in the interval | `[propext, Classical.choice, Quot.sound]` |
| `SiksekCert.check_sound` | `SevenCubesCertificates` | Every accepted interval covers each residue between its endpoints | `[propext, Quot.sound]` |
| `SiksekCert.cover` | `SevenCubesCertificates` | Checking the entire period yields the coverage hypothesis | `[propext, Quot.sound]` |
| `siksek_tenth_window` | `SevenCubesCertificates` | Exact integer bounds for roots up to m/10 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_watson_cube` | `SevenCubesIdentity` | Watson construction with an arbitrary last cube | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_of_opposite_cube` | `SevenCubesIdentity` | Integer criterion for a final cube of opposite parity | `[propext, Classical.choice, Quot.sound]` |
| `cube_near_rational` | `SevenCubesCriterion` | Unscaled rational-neighborhood criterion | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_of_offset_cover` | `SevenCubesCriterion` | Cover of the appropriate offset gives a representation | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_of_certificates` | `SevenCubesCertificates` | Two verified certificates cover all targets in the interval | `[propext, Classical.choice, Quot.sound]` |
| `SiksekCert.window_sound` | `SevenCubesCertificates` | Window witnesses transfer along congruent residues | `[propext, Quot.sound]` |
| `CubeStage.start` | `SevenCubesCoverage` | Start with a full period of possible gaps | `[propext, Quot.sound]` |
| `CubeStage.lift` | `SevenCubesCoverage` | Every still-uncovered residue lifts from a translated gap | `[propext, Quot.sound]` |
| `CubeStage.finish` | `SevenCubesCoverage` | Check the final gaps to close a period | `[propext, Quot.sound]` |
| `CubePatch.sound` | `SevenCubesCoverage` | Each accepted patch preserves the coverage invariant | `[propext, Quot.sound]` |
| `CubeStage.checkedLift` | `SevenCubesCoverage` | Verify every translate by a finite list traversal | `[propext, Quot.sound]` |
| `isSumCubes_seven_window_90339` | `SevenCubesCoverage` | Both parities in the 90339 window, conditional on the root | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_window_60063` | `SevenCubesCoverage` | Both parities in the explicit 60063 window, conditional on the root | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_five_1290741_8280057` | `SevenCubesWide` | Five cubes throughout [1290741, 9000000] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_1290741_3561839633` | `SevenCubesWide` | Six cubes throughout [1290741, 3561839633] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_wide` | `SevenCubesWide` | Seven cubes throughout [455, 40892468475484] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_wide` | `SevenCubesWide` | Exact classification through 40892468475484 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_five_1290741_9000000` | `SevenCubesWide` | Five cubes through 9,000,000 from 1,290,741 | `[propext, Classical.choice, Quot.sound]` |
| `IsSumCubes.scale` | `SevenCubesAscent` | Scale every base by the same natural number | `[propext]` |
| `IsSumCubes.prime_ascent` | `SevenCubesAscent` | Scaled interval away from multiples of p | `[propext, Classical.choice, Quot.sound]` |
| `IsSumCubes.two_step_ascent` | `SevenCubesAscent` | Greedy ascent with an alternative when a residue is excluded | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_1290741_4128083227` | `SevenCubesAscent` | Six cubes throughout [1290741, 4128083227] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_away_eleven` | `SevenCubesAscent` | Six cubes throughout [4070613271, 11979000000] away from multiples of 11 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_two_step` | `SevenCubesAscent` | Seven cubes throughout [455, 89198919315227] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_two_step` | `SevenCubesAscent` | Exact classification through 89198919315227 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `CubeTables.five_of_pairShifts` | `SevenCubesBands` | Soundness of packed pair certificates | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_five_bands` | `SevenCubesBands` | Five cubes throughout [1290741, 90000000] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_bands` | `SevenCubesBands` | Six cubes throughout [1290741, 160901687672] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_away_seventeen` | `SevenCubesBands` | Extended six-cube range away from multiples of 17 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_bands` | `SevenCubesBands` | Seven cubes throughout [455, 20005961234702904] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_bands` | `SevenCubesBands` | Exact classification through 20005961234702904 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_five_extended` | `SevenCubesBands` | Five cubes throughout [1290741, 240000000] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_extended` | `SevenCubesBands` | Six cubes throughout [1290741, 709972288000] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_extended` | `SevenCubesBands` | Seven cubes throughout [455, 115128164368392424] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_extended` | `SevenCubesBands` | Exact classification through 115128164368392424 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `SiksekAt.represent` | `SevenCubesCriterion` | A covered root gives seven cubes | `[propext, Classical.choice, Quot.sound]` |
| `CubeSweep.sound` | `SevenCubesSweep` | All deletions are witnessed for both offsets | `[propext, Quot.sound]` |
| `CubeSweep.stage` | `SevenCubesSweep` | Scan one full period | `[propext, Quot.sound]` |
| `CubeSweep.lift` | `SevenCubesSweep` | Rescan only translated gaps | `[propext, Quot.sound]` |
| `CubeSweep.firstGaps_size` | `SevenCubesSweep` | 182 remaining intervals of total length 60317892 | `[propext]` |
| `isSumCubes_seven_of_sweep` | `SevenCubesSweep` | Represent targets whose supplied root avoids the remaining gaps | `[propext, Classical.choice, Quot.sound]` |
| `seven_least_failure` | `SevenCubesDescent` | Two possible forms of a least failure above 454 | `[propext, Classical.choice, Quot.sound]` |
| `seven_classification_iff_tail` | `SevenCubesDescent` | Reduction to cube-free targets and prime cubes times exceptions | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_exception_scale` | `SevenCubesDescent` | Scaled exceptions with a divisor of the multiplier in [2, 83273] | `[propext, Classical.choice, Quot.sound]` |
| `seven_classification_iff_remaining` | `SevenCubesDescent` | Further restrict the tail to targets missed by Watson windows | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_even_window` | `SevenCubesEven` | Even-cube criterion from three squares | `[propext, Classical.choice, Quot.sound]` |
| `SevenMixedAt.represent` | `SevenCubesEven` | Use either parity at a given root | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_of_mixed_cover` | `SevenCubesEven` | Mixed root cover for even targets | `[propext, Classical.choice, Quot.sound]` |
| `SevenTailCase.even_residues` | `SevenCubesEven` | Reduction to residues 2, 4 and 6 modulo 8 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_even_band` | `SevenCubesEven` | Conditional band with even seventh cube beyond the previous cutoff | `[propext, Classical.choice, Quot.sound]` |
| `CubeSweep.scan_sound` | `SevenCubesSweep` | Generic interval scan preserves unverified targets | `[propext, Quot.sound]` |
| `CubeSweep.mixedCheck_sound` | `SevenCubesMixedSweep` | Each accepted block has a Watson or Legendre witness | `[propext, Classical.choice, Quot.sound]` |
| `CubeSweep.mixedScan_sound` | `SevenCubesMixedSweep` | Mixed scan retains all roots without a witness | `[propext, Classical.choice, Quot.sound]` |
| `CubeSweep.mixedGaps_stats` | `SevenCubesMixedSweep` | Counts and total interval lengths for four scans | `[propext]` |
| `isSumCubes_seven_of_mixed_scan` | `SevenCubesMixedSweep` | Seven cubes for every even target with a covered root | `[propext, Classical.choice, Quot.sound]` |
| `seven_even_failure_in_gaps` | `SevenCubesMixedSweep` | Unique scaled root in the surviving intervals for any even failure | `[propext, Classical.choice, Quot.sound]` |
| `IsSumCubes.three_step_ascent` | `SevenCubesThreeStep` | Ascent with a gap between the base and auxiliary ranges | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_five_303M` | `SevenCubesThreeStep` | Five cubes throughout [1290741, 303000000] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_three_step` | `SevenCubesThreeStep` | Six cubes throughout [1290741, 1008726541952] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_away_twenty_three` | `SevenCubesThreeStep` | Six cubes throughout [1816413036043, 3686601000000] away from multiples of 23 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_three_step` | `SevenCubesThreeStep` | Seven cubes throughout [455, 262167127748627784] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_three_step` | `SevenCubesThreeStep` | Exact classification through 262167127748627784 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `sevenBlockTarget_injective` | `SevenCubesDensity` | Distinct small bases give distinct targets in each block | `[propext, Classical.choice, Quot.sound]` |
| `seven_dense_block` | `SevenCubesDensity` | More than one tenth of a terminal block is representable | `[propext, Classical.choice, Quot.sound]` |
| `seven_interval_count` | `SevenCubesDensity` | Interval count with a cube-root boundary term | `[propext, Classical.choice, Quot.sound]` |
| `seven_prefix_count` | `SevenCubesDensity` | At least one tenth of every prefix, without a cutoff | `[propext, Classical.choice, Quot.sound]` |
| `FillState.step_bounded` | `EightCubesFill` | Bounded prime in the fill construction | `[propext, Classical.choice, Quot.sound]` |
| `ClassProd.siksek_modulus` | `SevenCubesDensity` | Admissibility of three times a class product | `[propext, Classical.choice, Quot.sound]` |
| `sevenBlockTarget_mod` | `SevenCubesDensity` | Parity and cube congruence of each target | `[propext, Quot.sound]` |
| `sevenBlockTarget_cube` | `SevenCubesDensity` | Target congruence modulo three times the product | `[propext, Quot.sound]` |
| `FourModuli.fill` | `SevenCubesFourModuli` | Fill while reserving four class primes | `[propext, Classical.choice, Quot.sound]` |
| `FourModuli.count` | `SevenCubesFourModuli` | Count the complement of simultaneous misses | `[propext, Classical.choice, Quot.sound]` |
| `FourModuli.block` | `SevenCubesFourModuli` | Terminal block with at least 31 percent coverage | `[propext, Classical.choice, Quot.sound]` |
| `seven_prefix_count_31` | `SevenCubesFourModuli` | At least 31 percent of every prefix | `[propext, Classical.choice, Quot.sound]` |
| `FourModuli.inject` | `SevenCubesFourModuli` | Injectivity on the entire period | `[propext, Classical.choice, Quot.sound]` |
| `FourModuli.represent_of_hit` | `SevenCubesFourModuli` | Watson criterion for a divisor window | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.fill` | `SevenCubesManyModuli` | Fill while reserving 54 class primes | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.count_bad` | `SevenCubesManyModuli` | CRT bound for simultaneous misses | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.count_period` | `SevenCubesManyModuli` | Full-period index count for any factor list | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.count_window` | `SevenCubesManyModuli` | Distinct seven-cube sums in a common Watson window | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.geometric` | `SevenCubesManyModuli` | Product bound from a uniform missed fraction | `[propext]` |
| `ManyModuli.count_geometric` | `SevenCubesManyModuli` | Geometric error bound for a full block | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.count_halving` | `SevenCubesManyModuli` | One halving per eight qualifying factors | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.count` | `SevenCubesManyModuli` | At least 993 per thousand indices hit | `[propext, Classical.choice, Quot.sound]` |
| `ManyModuli.block` | `SevenCubesManyModuli` | Terminal block with controlled width | `[propext, Classical.choice, Quot.sound]` |
| `seven_prefix_count_many` | `SevenCubesManyModuli` | Prefix count with a constant error term | `[propext, Classical.choice, Quot.sound]` |
| `seven_prefix_count_99` | `SevenCubesManyModuli` | 99 percent for sufficiently large prefixes | `[propext, Classical.choice, Quot.sound]` |
| `seven_dyadic_count_99` | `SevenCubesManyModuli` | 99 percent for sufficiently large dyadic intervals | `[propext, Classical.choice, Quot.sound]` |
| `ClassCluster.dyadic` | `SevenCubesClusters` | Unbounded class prime counts in dyadic intervals | `[propext, Classical.choice, Quot.sound]` |
| `ClassCluster.narrow` | `SevenCubesClusters` | Exactly m distinct class primes in a narrow window | `[propext, Classical.choice, Quot.sound]` |
| `seven_dense_intervals` | `SevenCubesClusters` | Arbitrarily long intervals with arbitrarily small relative error | `[propext, Classical.choice, Quot.sound]` |
| `seven_consecutive` | `SevenCubesClusters` | Arbitrarily long runs of seven-cube sums beyond any cutoff | `[propext, Classical.choice, Quot.sound]` |
| `SevenCover.reserve` | `SevenCubesAsymptotic` | Reserve an arbitrary fixed cluster at every scale | `[propext, Classical.choice, Quot.sound]` |
| `SevenCover.terminal` | `SevenCubesAsymptotic` | High coverage in a block ending at any large endpoint | `[propext, Classical.choice, Quot.sound]` |
| `mem_sevenMissing` | `SevenCubesAsymptotic` | Exact membership in the exceptional set below N | `[propext, Classical.choice, Quot.sound]` |
| `seven_missing_bound` | `SevenCubesAsymptotic` | Global exception bound with fixed additive error | `[propext, Classical.choice, Quot.sound]` |
| `seven_density_one` | `SevenCubesAsymptotic` | Natural density one for seven-cube sums | `[propext, Classical.choice, Quot.sound]` |
| `seven_interval_density_one` | `SevenCubesAsymptotic` | Uniform density one for intervals with bounded start-to-length ratio | `[propext, Classical.choice, Quot.sound]` |
| `SevenCover.terminal_width` | `SevenCubesAsymptotic` | Cube-root bound on terminal block length | `[propext, Classical.choice, Quot.sound]` |
| `seven_short_error` | `SevenCubesShort` | Uniform error on arbitrary intervals | `[propext, Classical.choice, Quot.sound]` |
| `seven_short_density` | `SevenCubesShort` | Exception fractions at the cube-root scale | `[propext, Classical.choice, Quot.sound]` |
| `seven_short_patterns` | `SevenCubesShort` | Many translates of any bounded-size offset pattern | `[propext, Classical.choice, Quot.sound]` |
| `seven_short_runs` | `SevenCubesShort` | Complete runs in every qualifying interval | `[propext, Classical.choice, Quot.sound]` |
| `seven_runs_between_squares` | `SevenCubesShort` | Runs strictly between consecutive squares | `[propext, Classical.choice, Quot.sound]` |
| `seven_two_lifts` | `SevenCubesLift` | Avoid one cubic residue modulo 23 using two lifts | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_two_lifts` | `SevenCubesLift` | Scale a restricted six-cube interval by an outer prime | `[propext, Classical.choice, Quot.sound]` |
| `seven_lift_obstructions` | `SevenCubesLift` | Seven necessary divisibility tests for failures above 454 | `[propext, Classical.choice, Quot.sound]` |
| `seven_missing_multiple` | `SevenCubesLift` | Every failure from 455 through 361034325356582272 is divisible by 276971 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_lift` | `SevenCubesLift` | Seven cubes throughout [455, 262178407906592692] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_lift` | `SevenCubesLift` | Exact classification through 262178407906592692 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_exception_lift` | `SevenCubesLift` | Scaled exceptions with multiplier at least two and target at most 757150426779000000 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_exception_divisor` | `SevenCubesLift` | Scaled exceptions for any multiplier with a divisor in [2,118588] | `[propext, Classical.choice, Quot.sound]` |
| `seven_least_failure_lift` | `SevenCubesLift` | Refined cube-free or scaled-exception alternatives | `[propext, Classical.choice, Quot.sound]` |
| `seven_shifted_roots` | `SevenCubesLift` | Select one of two translated cube roots | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_relay` | `SevenCubesLift` | Translate a root to reach the unconditional six-cube interval | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_shifted_lifts` | `SevenCubesLift` | Ascent from a translated pair of lifts | `[propext, Classical.choice, Quot.sound]` |
| `seven_bridge_of_gap` | `SevenCubesLift` | Reduction to the simultaneous gap conditions | `[propext, Classical.choice, Quot.sound]` |
| `seven_shifted_multiple` | `SevenCubesGap` | Extra factor 41 for failures in the shifted interval | `[propext, Classical.choice, Quot.sound]` |
| `seven_root_from` | `SevenCubesLift` | Cube root in a complete period with arbitrary start | `[propext, Classical.choice, Quot.sound]` |
| `seven_roots_from` | `SevenCubesLift` | Two periods avoiding one residue modulo 23 | `[propext, Classical.choice, Quot.sound]` |
| `IsSumCubes.ascent_from` | `SevenCubesLift` | Translate an unrestricted interval by one period | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_lifts_from` | `SevenCubesLift` | Translate the restricted interval by two periods | `[propext, Classical.choice, Quot.sound]` |
| `seven_sliding_multiple` | `SevenCubesGap` | Five required prime divisors in the sliding interval | `[propext, Classical.choice, Quot.sound]` |
| `seven_outer_multiple` | `SevenCubesGap` | Five required prime divisors after switching to 53 | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.scanStep_sound` | `SevenCubesGap` | Check an arithmetic progression with an arbitrary step | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.rowFor_sound` | `SevenCubesGap` | Reduce a row to a verified divisibility rule and progression | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.outerRow_sound` | `SevenCubesGap` | Check one row using the 53 window | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.packed_sound` | `SevenCubesGap` | Check consecutive rows packed into one integer | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.scan_sound` | `SevenCubesGap` | Verify every candidate along a progression | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.row_sound` | `SevenCubesGap` | Verify one interval between consecutive bases | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.check_sound` | `SevenCubesGap` | Verify a contiguous batch of rows | `[propext, Classical.choice, Quot.sound]` |
| `seven_six_prime_multiple` | `SevenCubesGap` | Six required prime factors in the 89 window | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.wideRow_sound` | `SevenCubesGap` | Check a gap without assuming the 17 condition | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.transition_sound` | `SevenCubesGap` | Verify the transition to six outer primes | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.sixPrime_sound` | `SevenCubesGap` | Verify a row with the six-prime divisor | `[propext, Classical.choice, Quot.sound]` |
| `seven_gap_table` | `SevenCubesGapTable` | Complete coverage from the first new target to the end of the table | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_gap` | `SevenCubesGapTable` | Seven cubes throughout [455, 406045955126290740] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_gap` | `SevenCubesGapTable` | Exact classification through 406045955126290740 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `SevenScaled.scan_sound` | `SevenCubesScaled` | Check a multiplier interval with a small-divisor sieve | `[propext, Classical.choice, Quot.sound]` |
| `SevenScaled.join` | `SevenCubesScaled` | Join adjacent multiplier intervals | `[propext, Quot.sound]` |
| `SevenScaled.bridge` | `SevenCubesScaled` | Transfer multiplier bounds to bounds on the target | `[propext]` |
| `SevenScaled.gap` | `SevenCubesScaledTable` | Cover scaled exceptions between the 59 and 71 windows | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_scaled` | `SevenCubesTail` | Scaled exceptions with multiplier at least two through 1319475050511000000 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_scaled_divisor` | `SevenCubesTail` | Any multiplier with a divisor in [2,142708] | `[propext, Classical.choice, Quot.sound]` |
| `seven_least_failure_scaled` | `SevenCubesTail` | Necessary conditions for the least failure above 454 | `[propext, Classical.choice, Quot.sound]` |
| `seven_classification_iff_scaled` | `SevenCubesTail` | Equivalence with coverage of SevenRemaining | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_weighted` | `SevenCubesWeighted` | Six cubes from three pairs with unequal centres | `[propext, Quot.sound]` |
| `isSumCubes_seven_weighted` | `SevenCubesWeighted` | Seven cubes from either regular ternary form | `[propext, Classical.choice, Quot.sound]` |
| `weightedForm_cases` | `SevenCubesWeighted` | Disjoint obstructions for the two weighted forms | `[propext, Classical.choice, Quot.sound]` |
| `seven_weighted_pair` | `SevenCubesWeighted` | At least one of two targets separated by 52A³ | `[propext, Classical.choice, Quot.sound]` |
| `seven_weighted_triple` | `SevenCubesWeighted` | At least two successes among three choices of centres | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_weighted_window` | `SevenCubesWeighted` | Odd quotient test for either weighted form | `[propext, Classical.choice, Quot.sound]` |
| `seven_classification_iff_weighted` | `SevenCubesWeighted` | Reduce the tail to targets missed by both weighted forms | `[propext, Classical.choice, Quot.sound]` |
| `weightedForm_overlap` | `SevenCubesOverlap` | Exclude simultaneous obstructions by descent modulo four | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_overlap` | `SevenCubesOverlap` | Cover one progression in the overlap of two weighted intervals | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_overlap_band` | `SevenCubesOverlap` | Uniform progression bound from 2163B³ through 2222B³ | `[propext, Classical.choice, Quot.sound]` |
| `seven_overlap_mod_nine` | `SevenCubesUnequal` | Necessary residues for the overlap modulo 18B | `[propext]` |
| `weightedForm_five` | `SevenCubesUnequal` | Incompatible obstructions at scales 5B and B | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_unequal` | `SevenCubesUnequal` | Representation in the unequal-scale overlap | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_unequal_band` | `SevenCubesUnequal` | Common band for thirty consecutive roots | `[propext, Classical.choice, Quot.sound]` |
| `seven_unequal_all_residues` | `SevenCubesUnequal` | A progression in every residue class modulo 90 | `[propext, Classical.choice, Quot.sound]` |
| `seven_unequal_neighbors` | `SevenCubesUnequal` | Consecutive represented targets from adjacent roots | `[propext, Classical.choice, Quot.sound]` |
| `seven_progression_band` | `SevenCubesProgressions` | Align the unequal-scale progression with a prescribed residue | `[propext, Classical.choice, Quot.sound]` |
| `seven_short_residue` | `SevenCubesProgressions` | Explicit distance bound in each residue class | `[propext, Classical.choice, Quot.sound]` |
| `seven_progression_hit` | `SevenCubesProgressions` | Bound the index of a represented term independently of the admissible step | `[propext, Classical.choice, Quot.sound]` |
| `seven_nearby_pair` | `SevenCubesProgressions` | A pair starting within the cube root of 10N for N ≥ 455 | `[propext, Classical.choice, Quot.sound]` |
| `seven_pair_between_squares` | `SevenCubesProgressions` | A consecutive pair strictly between any consecutive positive squares | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_shift17` | `SevenCubesShift17` | Six cubes away from multiples of 17 through 1893863000000 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_shift17` | `SevenCubesShift17` | Two lifts avoiding the inner prime 17 | `[propext, Classical.choice, Quot.sound]` |
| `seven_shift17_multiple` | `SevenCubesShift17` | Five required outer primes through 465484375001290740 | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.shifted_sound` | `SevenCubesShift17` | Verify shifted rows using direct congruences | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.before59_sound` | `SevenCubesShift17` | Six outer primes using 59 with inner prime 17 | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.between59_sound` | `SevenCubesShift17` | Five outer primes between the two 59 windows | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.after59_sound` | `SevenCubesShift17` | Six outer primes using 59 with inner prime 23 | `[propext, Classical.choice, Quot.sound]` |
| `seven_shift_table` | `SevenCubesShiftTable` | Contiguous extension for bases 740500 through 831999 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_shift_table` | `SevenCubesShiftTable` | Seven cubes throughout [455, 575930368001290740] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_seven_iff_shift_table` | `SevenCubesShiftTable` | Exact classification through 575930368001290740 inclusive | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.shiftedWith_sound` | `SevenCubesShift17` | Two-remainder checker with variable six-cube bounds | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_five_345M` | `SevenCubes345` | Five cubes throughout [1290741, 345000000] | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_345_17` | `SevenCubes345` | Six cubes away from multiples of 17 through 2100209000000 | `[propext, Classical.choice, Quot.sound]` |
| `isSumCubes_six_345_23` | `SevenCubes345` | Six cubes away from multiples of 23 in [1816413036043, 4197615000000] | `[propext, Classical.choice, Quot.sound]` |
| `seven_345_multiple` | `SevenCubes345Sieve` | Six required prime factors from 465484375001290741 through 575930368001290740 | `[propext, Classical.choice, Quot.sound]` |
| `SevenGap.row345_sound` | `SevenCubes345Sieve` | Check a row with a reconstructed preceding point | `[propext, Classical.choice, Quot.sound]` |

---

## Palomar Registry Files

These files package seven of the theorems above for the [Palomar registry](https://palomar-registry.org/). They were added after the `v0.2.1` tag and do not change the library.

| File | Purpose |
| :--- | :--- |
| `ClassicalNumberTheoryChallenge.lean` | Statements only, with one deliberate `sorry` per theorem |
| `ClassicalNumberTheorySolution.lean` | Re-exports the library proofs under the same names |
| `comparator.json` | Theorems to compare and the permitted axioms |
| `formalization.yaml` | Description, sources, prior work, scope and AI involvement |

The seven theorems are the genus reduction and representation theorems for `2X² + 5Y² + 10Z²` and `X² + 2Y² + 3Z²`, and the two forms of the polygonal number theorem. The three-square theorem is left out because another author has already registered it. The two Lean modules are not default build targets, so `lake build` and projects that import `ClassicalNumberTheory` do not compile them.

---

## Local Verification

```bash
lake exe cache get
lake build ClassicalNumberTheory.EightCubesTable
lake build ClassicalNumberTheory.SevenCubesWide
lake build
lake env lean -DwarningAsError=true scripts/check_seven.lean
lake env lean scripts/check_axioms.lean
```

To check the Palomar files, run `lake comparator` on Linux with `bubblewrap` installed, or run the [Palomar preflight workflow](.github/workflows/palomar_preflight.yml), which uses the registry's own checks.

See [`.github/workflows/lean_ci.yml`](.github/workflows/lean_ci.yml) for the full CI workflow (enforcing `set -euo pipefail` across all shell steps, separate builds for the two five-cube tables, an axiom audit requiring exactly `244` theorems that use only `propext`, `Classical.choice`, and `Quot.sound`, a comment-stripped forbidden-token scan, and a check that no code refers directly to `ℝ`/`MeasureTheory`/`Real`/`Mathlib.Analysis`/`FreeModule.PID`).

---

## References

- N. C. Ankeny, *Sums of Three Squares*, Proc. Amer. Math. Soc. **8** (1957), 316–319.
- M. B. Nathanson, *A Short Proof of Cauchy's Polygonal Number Theorem*, Proc. Amer. Math. Soc. **99** (1987), 22–24.
- L. E. Dickson, *Modern Elementary Theory of Numbers*, Univ. of Chicago Press (1939).
- B. W. Jones and G. Pall, *Regular and Semi-Regular Positive Ternary Quadratic Forms*, Acta Math. **70** (1940), 165–191.
- L. E. Dickson, *All Integers except 23 and 239 Are Sums of Eight Cubes*, Bull. Amer. Math. Soc. **45** (1939), 588–591.
- L. E. Dickson, *Simpler Proofs of Waring's Theorem on Cubes, with Various Generalizations*, Trans. Amer. Math. Soc. **30** (1928), 1–18.
- A. Wieferich, *Beweis des Satzes, daß sich eine jede ganze Zahl als Summe von höchstens neun positiven Kuben darstellen läßt*, Math. Ann. **66** (1909), 95–101.
- A. J. Kempner, *Bemerkungen zum Waringschen Problem*, Math. Ann. **72** (1912), 387–399.
- W. S. Baer, *Über die Zerlegung der ganzen Zahlen in sieben Kuben*, Math. Ann. **74** (1913), 511–514.
- S. Siksek, *Every Integer Greater than 454 Is the Sum of at Most Seven Positive Cubes*, Algebra Number Theory **10** (2016), 2093–2119. [arXiv:1505.00647](https://arxiv.org/abs/1505.00647).
