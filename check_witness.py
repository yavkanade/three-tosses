from fractions import Fraction
from itertools import product
from math import prod
biases = (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4))
weights = (3, -8, 5)
paths = tuple(product((0, 1), repeat=3))
laws = tuple({(x, y): Fraction(max(0, s * u * v), 128)
              for x, u in zip(biases, weights) for y, v in zip(biases, weights)}
             for s in (1, -1))
def require(condition, label):
    if not condition:
        raise ValueError(label)
def marginal(law, coin):
    return tuple(sum(w for pair, w in law.items() if pair[coin] == bias) for bias in biases)
def path_mass(law, plan, faces):
    a, b, _ = faces
    picks = plan[0], plan[1 + a], plan[3 + 2 * a + b]
    return sum(w * prod(pair[i] if face else 1 - pair[i] for i, face in zip(picks, faces))
               for pair, w in law.items() if w)
def tv(plan):
    left, right = (tuple(path_mass(law, plan, faces) for faces in paths) for law in laws)
    require(sum(left) == sum(right) == 1, "transcript normalization")
    return sum(abs(x - y) for x, y in zip(left, right)) / 2
def main():
    require(all(sum(law.values()) == 1 for law in laws), "prior normalization")
    for coin in (0, 1):
        require(marginal(laws[0], coin) == marginal(laws[1], coin), "equal marginals")
    scores = {p: tv(p) for p in product((0, 1), repeat=7)}
    fixed = {(a, b, b, c, c, c, c) for a, b, c in paths}
    f, a = max(scores[p] for p in fixed), max(scores.values())
    heads = (0, 1, 1, 0, 1, 0, 0)
    require((len(fixed), len(scores)) == (8, 128), "policy counts")
    require(f == Fraction(1, 128) and a == Fraction(5, 512), "optimal total variations")
    require(scores[heads] == a, "heads policy")
    require(a / f == Fraction(5, 4) and (a - f) / 2 == Fraction(1, 1024), "ratio and gap")
    print(f"Fixed schedules     {len(fixed):3}   max TV = {f}")
    print(f"Deterministic trees {len(scores):3}   max TV = {a}")
    print(f"TV ratio = {a/f}    Equal-prior success difference = {(a-f)/2}")
if __name__ == "__main__":
    main()
