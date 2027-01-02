"""Print the private band proofs in SevenCubesBands.lean (Python 3.10+).

The generated numbers are untrusted witnesses. Lean verifies coverage and
does not require this script at build time.
"""

from functools import reduce
from operator import or_


X = 4_000_000
WIDTH = 3_000_000


def certificate(table, high):
    # Use pairs spanning the whole band first, then partial overlaps.
    pairs = [(a**3 + b**3, a + 1024*b)
             for a in range(450) for b in range(a + 1)
             if high - X <= a**3 + b**3 < high]
    pairs.sort(key=lambda p: (p[0] > high - WIDTH, p[0]))
    missing = (1 << WIDTH) - 1
    count = packed = 0
    for shift, word in pairs:
        rest = missing & ~(table >> (X + shift - high))
        if rest != missing:
            packed |= word << (20 * count)
            count += 1
            missing = rest
            if not missing:
                return count, packed
    raise ValueError(f"Uncovered target {high + 1 - missing.bit_length()}")


def main():
    table = 1 << X
    for _ in range(3):
        table = reduce(or_, (table >> a**3 for a in range(159)))
    for high in range(12_000_000, 90_000_001, WIDTH):
        count, packed = certificate(table, high)
        print(f"""private theorem band{high} :
    ∀ n, {high-WIDTH+1} ≤ n → n ≤ {high} → IsSumCubes 5 n :=
  five_of_pairShifts (X := {X}) (m := 158) (k := {count})
    (w := {hex(packed)}) (by decide +kernel)
""")


if __name__ == "__main__":
    main()
