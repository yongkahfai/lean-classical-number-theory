"""Print the private band proofs in SevenCubesBands, SevenCubesThreeStep and SevenCubes345 (Python 3.10+).

The generated numbers are untrusted witnesses. Lean verifies coverage and
does not require this script at build time.
"""

from functools import reduce
from operator import or_


WIDTH = 3_000_000


def certificate(table, high, limit):
    # Use pairs spanning the whole band first, then partial overlaps.
    # Each packed base has ten bits. Stop when even (a, 0) is too large.
    pairs = []
    for a in range(1024):
        cube = a**3
        if cube >= high:
            break
        for b in range(a + 1):
            shift = cube + b**3
            if shift >= high:
                break
            if shift >= high - limit:
                pairs.append((shift, a + 1024*b))
    pairs.sort(key=lambda p: (p[0] > high - WIDTH, p[0]))
    missing = (1 << WIDTH) - 1
    count = packed = 0
    for shift, word in pairs:
        rest = missing & ~(table >> (limit + shift - high))
        if rest != missing:
            packed |= word << (20 * count)
            count += 1
            missing = rest
            if not missing:
                return count, packed
    raise ValueError(f"Uncovered target {high + 1 - missing.bit_length()}")


def bands(start, stop, limit, base):
    table = 1 << limit
    for _ in range(3):
        table = reduce(or_, (table >> a**3 for a in range(base + 1)))
    for high in range(start, stop + 1, WIDTH):
        count, packed = certificate(table, high, limit)
        print(f"""private theorem band{high} :
    ∀ n, {high-WIDTH+1} ≤ n → n ≤ {high} → IsSumCubes 5 n :=
  five_of_pairShifts (X := {limit}) (m := {base}) (k := {count})
    (w := {hex(packed)}) (by decide +kernel)
""")


if __name__ == "__main__":
    bands(12_000_000, 90_000_000, 4_000_000, 158)
    bands(93_000_000, 303_000_000, 5_000_000, 170)
    bands(306_000_000, 345_000_000, 5_000_000, 170)
