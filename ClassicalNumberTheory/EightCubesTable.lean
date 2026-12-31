module

public import ClassicalNumberTheory.CubeTables

/-!
# Five cubes on `[1290741, 5290741]`

A kernel-checked table (`decide +kernel`, no `native_decide`) in the reversed-bitset format of
`ClassicalNumberTheory.CubeTables`, with `X = 5290741` and cubes up to `174 ^ 3`.

- `isSumCubes_five_1290741_5290741`: every integer from `1290741` to `5290741` is a sum of five
  cubes of natural numbers.
- `not_isSumCubes_five_1290740`: `1290740` is not a sum of five cubes. This is a sharp control
  on the lower end of the table: it shows that the bit indexing is not off by one.

Building this module needs about 2.7 GB of memory (measured peak working set of the Lean
process) for the kernel evaluation.
-/

@[expose] public section

namespace ClassicalNumberTheory

open CubeTables

theorem table_five_5290741 :
    allOnes (lev 5290741 174 5) (5290741 - 5290741) (5290741 + 1 - 1290741) = true := by
  decide +kernel

theorem table_five_1290740 : (lev 5290741 174 5).testBit (5290741 - 1290740) = false := by
  decide +kernel

/-- Every integer from `1290741` to `5290741` is a sum of five cubes. -/
theorem isSumCubes_five_1290741_5290741 :
    ∀ n, 1290741 ≤ n → n ≤ 5290741 → IsSumCubes 5 n :=
  isSumCubes_of_allOnes (by norm_num) table_five_5290741

/-- `1290740` is not a sum of five cubes of natural numbers. -/
theorem not_isSumCubes_five_1290740 : ¬ IsSumCubes 5 1290740 := by
  intro h
  have := lev_complete 5290741 174 (by norm_num) 5 1290740 (by norm_num) h
  rw [table_five_1290740] at this
  exact Bool.false_ne_true this

end ClassicalNumberTheory
