# Sets with no unique triple sums

Let $G$ be a finite abelian group of order greater than one and let $P$ be the
least prime divisor of its order. How small can a nonempty subset $A$ be if
every sum of three elements of $A$ has a second representation? Repetitions
are allowed. Rearranging the same three terms does not count.

The minimum is
$$
\left(\frac12+o(1)\right)(\log_5 P)^2
$$
as $P$ tends to infinity, uniformly in $G$. The Lean theorem
[`TripleSums.sharp_triple_minimum`](TripleSums/Main.lean) gives both inequalities
with the same threshold for each positive $\varepsilon$.

The proof is written up in [PAPER.md](PAPER.md) ([PDF](no-unique-triple-sums.pdf)), by Mark Watson ([doi:10.5281/zenodo.25875356](https://doi.org/10.5281/zenodo.25875356)).

## Reading the proof

Start with [`TripleSums.Main`](TripleSums/Main.lean).
The upper bound comes from a [quinary construction](TripleSums/Construction.lean).
For the lower bound it suffices to consider sets of size strictly below
$\tfrac12(\log_5 P)^2$.

The [square cover](TripleSums/SquareCover.lean) writes each point as the sum of
two letters and a small error. For $s=\sqrt{|A|}$ this first cover may use
$s^{1+\gamma}$ letters. The [compression argument](TripleSums/Cover.lean)
reduces the alphabet to at most $Cs$ letters in `exists_linear_cover`.
Its treatment of the diagonal is in `multiple_loop_count` and `sparse_wing_of_singleton_loops`.

The remaining estimate is `linear_cover_sharp_triple_lower`. The four tests
in `two_rectangle_rules` use a common set of marks. The determinant bound
`priced_rule_bound` counts roots in the original alphabet and charges prices
on the smaller alphabet after substitution. The numerical inequalities are
in `two_rectangle_prices`. The [weighted version](TripleSums/Words.lean)
allows rules of different lengths.

| Paper | Argument | Entry points in `TripleSums` |
| --- | --- | --- |
| §1 | The minimum | [Basic](TripleSums/Basic.lean) · [Main](TripleSums/Main.lean) |
| §2 | The construction | [Construction](TripleSums/Construction.lean) |
| §3 | From points to letters | [Exit](TripleSums/Exit.lean) · [Matching](TripleSums/Matching.lean) · [Absorption](TripleSums/Absorption.lean) |
| §4 | Digits and prices | [Digits](TripleSums/Digits.lean) · [Rank](TripleSums/Rank.lean) · [Words](TripleSums/Words.lean) |
| §5 | The initial cover and occupied pairs | [RemainderIteration](TripleSums/RemainderIteration.lean) · [SquareCover](TripleSums/SquareCover.lean) · [Graph](TripleSums/Graph.lean) · [Pivots](TripleSums/Pivots.lean) · [RetainedPairs](TripleSums/RetainedPairs.lean) |
| §6 | Counting after projection | [Projection](TripleSums/Projection.lean) · [Survivors](TripleSums/Survivors.lean) |
| §7 | The cover theorem (Theorem 2) | [Diagonal](TripleSums/Diagonal.lean) · [Rigidity](TripleSums/Rigidity.lean) · [Cover](TripleSums/Cover.lean) · [`scored_cover_of_projected`](TripleSums/Cover.lean) · [`exists_linear_cover`](TripleSums/Cover.lean) |
| §8 | A minimal linear alphabet | [SmallAlphabet](TripleSums/SmallAlphabet.lean) · [CostGraph](TripleSums/CostGraph.lean) · [MarkedLetters](TripleSums/MarkedLetters.lean) |
| §9 | Two rectangles | [RectangleMatching](TripleSums/RectangleMatching.lean) · [Tests](TripleSums/Tests.lean) · [Rectangles](TripleSums/Rectangles.lean) |
| §10 | A rectangle and a clique | [Clique](TripleSums/Clique.lean) |
| §11 | The last rectangle (Theorem 3) | [Selection](TripleSums/Selection.lean) · [Incidence](TripleSums/Incidence.lean) · [LinearCover](TripleSums/LinearCover.lean) |

## Checking the statements

Each theorem is stated where it is proved. [OriginalStatements.lean](OriginalStatements.lean)
applies the five proofs to the statements as first fixed. [Check.lean](Check.lean)
compares the fully explicit terms by `rfl`. The types must agree by
definitional equality, including the implicit arguments. The file also
prints the axioms of each library theorem.

With the Lean toolchain specified in [lean-toolchain](lean-toolchain), run

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
