"""Run python3 scripts/generate_seven_shift17.py from the repository root."""

from pathlib import Path

from generate_seven_gap import BATCH, STOP as FIRST, emit_batches, witness

MIDDLE = 750798
LATE = 761998
EXTENDED = 774998
STOP = 831998
OUTPUT = Path("ClassicalNumberTheory/SevenCubesShiftTable.lean")


def row(i, choices):
    middle = MIDDLE <= i < LATE
    divisor = 1306472207 if middle else 77081860213
    stride = divisor * 17 * 23
    residue = 0
    for modulus, base in [(17, i+2), (23, i+1)]:
        scale = stride // modulus
        residue += base**3 * scale * pow(scale, -1, modulus)
    bound = (i+2)**3 + 1008726541952
    z = bound - (bound - residue) % stride
    assert 0 <= z < 2**60
    targets = range(z + stride, (i+3)**3 + 1290741, stride)
    assert len(targets) <= (2 if middle else 1)
    word = z
    for j, n in enumerate(targets):
        word |= witness(n, choices) << (60 + 41*j)
    # Lean reconstructs the preceding point for the 345M extension.
    if i >= EXTENDED:
        word >>= 60
    return word, len(targets)


def generate():
    bands = [
        (FIRST, MIDDLE, BATCH, "before59_sound", 690005),
        (MIDDLE, LATE, BATCH, "between59_sound", 690005),
        (LATE, EXTENDED, BATCH, "after59_sound", 690005),
        (EXTENDED, STOP, BATCH, "row345_sound", 690005),
    ]
    imports = """public import ClassicalNumberTheory.SevenCubesGapTable
public import ClassicalNumberTheory.SevenCubes345Sieve"""
    lines, total, proof = emit_batches(bands, row, imports, "scripts/generate_seven_shift17.py")
    previous = (FIRST+2)**3 + 1290740
    high = (STOP+2)**3 + 1290740
    lines.append(f"""/-- {STOP-FIRST} consecutive rows and {total} Watson witnesses. -/
theorem seven_shift_table :
    ∀ n, start {FIRST} ≤ n → n < start {STOP} → IsSumCubes 7 n :=
  {proof}

theorem isSumCubes_seven_shift_table (n : ℕ) (lo : 455 ≤ n) (hi : n ≤ {high}) :
    IsSumCubes 7 n := by
  by_cases old : n ≤ {previous}
  · exact isSumCubes_seven_gap n lo old
  exact seven_shift_table n (by unfold start; omega) (by unfold start; omega)

theorem isSumCubes_seven_iff_shift_table (n : ℕ) (hi : n ≤ {high}) :
    IsSumCubes 7 n ↔ n ∉ sevenCubeExceptions := by
  by_cases small : n ≤ {previous}
  · exact isSumCubes_seven_iff_gap n small
  refine iff_of_true (isSumCubes_seven_shift_table n (by omega) hi) ?_
  simp only [sevenCubeExceptions, Finset.mem_insert, Finset.mem_singleton]
  omega

end ClassicalNumberTheory""")
    print(STOP-FIRST, total, high)
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    OUTPUT.write_text(generate(), encoding="utf-8")
