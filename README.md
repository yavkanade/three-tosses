# The sharp three-toss adaptivity gap for two coins with identical marginals

**Irek**

Toss A once and B once. For the last toss, choose a coin that showed heads if one is available. How much can this freedom buy when neither coin alone distinguishes the two hypotheses?

On the pair of laws below, the best fixed schedule gives total variation **1/128**. This rule gives **5/512** and is optimal. The ratio is **5/4**. With equal prior odds, the corresponding increase in optimal classification success is just **1/1024**.

## Four rows explain the example

Under either hypothesis, draw a pair of head probabilities once. Keep it throughout the experiment. Conditional on that pair, tosses are independent. Both hypotheses give each coin the same marginal distribution. They differ in how the two probabilities are coupled.

Rows index the bias of A and columns index that of B, in the order 1/4, 1/2, 3/4. Divide each matrix by 128.

```text
       μ                    ν
   9   0  15            0  24   0
   0  64   0           24   0  40
  15   0  25            0  40   0
```

Both matrices have row sums and column sums (24, 64, 40). After observing A and B, the entries below are the contributions to total variation from each prefix, in units of 1/1024. Each contribution includes both possible last outcomes.

| First two faces | Toss A last | Toss B last | Better choice |
|---|---:|---:|---:|
| HH | 3 | 3 | 3 |
| HT | 3 | 1 | 3 |
| TH | 1 | 3 | 3 |
| TT | 1 | 1 | 1 |
| **Total** | **8** | **8** | **10** |

The last column takes the larger contribution on each row. The theorem also covers strategies that start with B or that decide which coin to toss second after seeing the first outcome.

## What the two theorems say

- [`ThreeTosses.upper`](Challenge.lean) gives a uniform bound. For every valid pair of laws there exists **one fixed schedule** whose transcript total variation is at least four fifths of that of **every** deterministic three-toss tree. The inequality also covers zero fixed variation, in which case all adaptive scores vanish.
- [`ThreeTosses.sharp`](Challenge.lean) proves that the grid above is valid, that A–B–A is optimal among fixed schedules, and that the heads rule is optimal among all deterministic trees. It gives both optima exactly. Together the theorems establish the sharp factor for positive fixed variation in this model.

The [solution](Solution.lean) works directly with products of conditional probabilities after clearing denominators. Its key reduction is that after tossing each coin once, the contribution from extending A depends only on A's first face. The corresponding statement holds for B. For either coin the larger continuation score is at most three times the smaller. The lemma `fourBound` bounds the sum of four row-wise maxima in terms of the better fixed column. The lemma `rowBound` accounts for trees that toss the same coin twice at the start.

## Reading the formal statement

| Lean name | Meaning |
|---|---|
| `Atom`, `Laws` | A list of support points shared by the two hypotheses. Each point carries integer coordinates x and y and two nonnegative integer weights, `pos` and `neg`. Zero weights are allowed. |
| `valid`, `mass` | The scale d and the common total weight W are positive. The two biases are (d + x)/(2d) and (d + y)/(2d), each in [1/4, 3/4]. The two weights at each point are divided by W. Equal marginals are expressed by equality of sums against every integer-valued test of either coordinate. |
| `diff`, `coord` | Weighted sum under the first law minus the second, before division by W. The coordinate selector uses true for A and false for B. |
| `Plan`, `fixed` | The first coin, a choice for each initial face, and a choice for each two-face history. Earlier choices are determined by the history. A fixed schedule ignores outcomes. |
| `face`, `gap` | A face probability multiplied by 2d, with true for heads. The signed difference for an ordered path is the weighted difference of the three-factor products. |
| `mag`, `pair`, `score` | Absolute value, sum over the two last faces, and sum over all eight paths. For a common deterministic tree, each face sequence specifies its complete transcript. |
| `denominator` | Divide the score by 2W(2d)³ to obtain total variation. The factor 2 comes from half the sum of absolute differences. |
| `grid`, `heads` | The example uses d = 2 and W = 128. The rule chooses A on ties. The scores 128 and 160 have common denominator 16,384. |

This encoding covers finite rational weights and rational biases by clearing common denominators. The Lean theorems use the integer representation throughout. The normalization argument, the interpretation in terms of success probability, and the translation from arbitrary rational inputs are explained here in ordinary mathematics. The Lean statements exclude irrational inputs, randomized policies and other toss budgets.

## Reproduce

The project uses Lean 4.37.0-rc2 and its standard library. With the pinned toolchain available, build the proofs and run the separate Python check from the project root.

```sh
lake build Solution
python check_witness.py
```

The Python script constructs the two laws from the positive and negative parts of the outer product of (3, −8, 5). It sums the conditional path probabilities using exact fractions for all 8 fixed schedules and all 128 deterministic trees. This checks the example only.

For a sandboxed comparison, use a fresh checkout on Linux with bubblewrap, Git and the pinned Lean toolchain available. Run this before creating a build directory.

```sh
lake comparator --paranoid
```

[Challenge.lean](Challenge.lean) has two deliberate `sorry` placeholders for the statements to be compared. [Solution.lean](Solution.lean) contains their complete proofs. [comparator.json](comparator.json) allows only `propext`, `Classical.choice` and `Quot.sound`.

## A different question about the same coins

Can one strategy reproduce the observations of every other strategy? In [a separate working example](https://github.com/yavkanade/experiment-witnesses/tree/main/examples/three_tosses), two changes to the joint laws give all 128 strategies identical scores across the two versions at equal odds. Their answers to the simulation question differ. The linked example is checked in Python and falls outside the Lean statements here.

## Sources and scope

The model and comparison criterion come from Shannon Morris's [MathOverflow question 515367](https://mathoverflow.net/questions/515367). Its asymptotic question lies outside this project. The three-toss result and witness adapt Proposition 1 of Irek's working paper *An unbounded adaptivity gap for two coins with identical marginals* (17 December 2026). This development builds on the author's earlier Lean lemmas for signed moments and connects them to transcript weights and policy choices. The working paper and earlier lemmas are identified here by author and version. No claim of novelty or independent human review is made.

AI was heavily used in the development of this formalization. [formalization.yaml](formalization.yaml) records the process, sources and limits. The code and documentation are available under the [MIT license](LICENSE).
