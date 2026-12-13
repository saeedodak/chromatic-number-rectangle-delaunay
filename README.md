# A lower bound for the chromatic number of rectangle Delaunay graphs

[Paper (PDF)](rectangle-delaunay.pdf) · [Annotated LaTeX](paper/main.tex) · [Chromatic number](concepts/Lax191628/Chromatic.lean) · [Direct Lean audit](verification/Audit.lean)

The supplied manuscript and original Lean verification credit GPT-6.3 Astra.

This project proves the lower-bound part of Theorem 1.1 in
*The chromatic number of rectangle Delaunay graphs*.
The argument gives the admissible constant $c=1/100000$. Keller's separate
upper bound is outside the scope of this development.

## The statement to check

[Geometry](concepts/Lax191628/Geometry.lean) defines the two graph relations.
For a permutation $π$ on `Fin n`, the point with label $i$ has real coordinates
$(i,π(i))$. The zero-based convention translates the manuscript's points by
$(-1,-1)$. Two distinct labels are adjacent when some product of closed real
intervals meets the set of points in exactly those labels.

[LowerBound](concepts/Lax191628/LowerBound.lean) quantifies over every sufficiently
large natural number $n$. The same permutation witnesses both conclusions.

* Every finite set of labels containing no increasing cover has at most
  $n\exp(-c\log n/\log\log n)$ elements.
* For every natural number $r$, any proper colouring by `Fin r` forces
  $r\geq\exp(c\log n/\log\log n)$.

This second statement supplies a witness for the extremal lower bound on
$X(n)$ without defining a maximum over point configurations.

## Proof map

The three statements form a chain in the Lax proof network.

1. [Scale](concepts/Lax191628/Scale.lean) gives a partial permutation with small independence ratio. [Extraction](proofs/Lax191628Proofs/Extraction.lean) proves this claim from the recursive construction.
2. [LowerBound](concepts/Lax191628/LowerBound.lean) uses that construction at the appropriate scale. Ranking and padding give exactly $n$ points.
3. [Chromatic](proofs/Lax191628Proofs/Chromatic.lean) applies the colouring bound to mathlib’s `SimpleGraph.chromaticNumber`. Rounding up gives the corresponding integer lower bound.

Lax represents statements by `axiom` declarations. Each dependency above has its own checked proof. The separate audit composes the proofs directly and checks that no statement axiom remains.

| Manuscript argument | Lean modules and main declarations |
| --- | --- |
| Increasing covers and colours | [Padding](proofs/Lax191628Proofs/Padding.lean) proves `isolated_of_cover` and `colors`. |
| Random coded instances | [Model](proofs/Lax191628Proofs/Model.lean) defines `Valid`, `Op`, `Flat`, and `Concentrated`. |
| Probability and bounded differences | [Probability](proofs/Lax191628Proofs/Probability.lean) proves `bounded`, `sg_pi`, `max_bound`, and `sample` for uniform finite spaces. |
| Geometric composition | [Composition](proofs/Lax191628Proofs/Composition.lean) proves `grow_valid` and `cross_valid`, including both cover transfers. [Rule](proofs/Lax191628Proofs/Rule.lean) gives the four-digit definition in `paperStep` and proves `paper_step`. |
| Density, occupation, and sensitivity | [Density](proofs/Lax191628Proofs/Density.lean) and [Noise](proofs/Lax191628Proofs/Noise.lean) give the recurrences. |
| Weighted comparison | [Population](proofs/Lax191628Proofs/Population.lean) proves `population`. [Adaptivity](proofs/Lax191628Proofs/Adaptivity.lean) proves `replace_empirical`. [Comparison](proofs/Lax191628Proofs/Comparison.lean) applies it twice in `bounded_op`. |
| Heavy weights and iteration | [Truncation](proofs/Lax191628Proofs/Truncation.lean), [Parameters](proofs/Lax191628Proofs/Parameters.lean), and [Iteration](proofs/Lax191628Proofs/Iteration.lean) prove `uncap`, `entropy_cost`, `growth`, and `step`. |
| Base case and extraction | [Base](proofs/Lax191628Proofs/Base.lean) constructs the stages. [Extraction](proofs/Lax191628Proofs/Extraction.lean) proves the ratio lemma and the dyadic statement. |
| Exactly $n$ points | [Padding](proofs/Lax191628Proofs/Padding.lean) proves ranking and padding. [Asymptotic](proofs/Lax191628Proofs/Asymptotic.lean) chooses the scale and absorbs the padding factor. |

## How Lean follows the paper

For a parent with $k$ leaves the shift radius is $q=2^{256k}$ and the
block size is $m=100q$. A value $r$ in `Fin (2*q+1)` represents the shift
$s=r-q$. The test `hit` uses zero-based coordinates and discards points
outside the block. The lemma `count_hits` gives exactly $m-|s|$ admissible
positions. `paperStep` uses the child at $(b,b')$ in the column and the
child at $(a,a')$ in the row. Transposing the column child lets both
estimates use the same proof. `SymLaw` implements this transposition by
bijections on outcomes and codes.

The formal proof establishes the estimates needed for the lower bound.
It uses $2\mathbb E[\mathrm{score}]\leq
\lambda(\|u\|_2^2+\|v\|_2^2)$ for every code rule. With unit weights
in each factor this bounds the paper's weighted maximum. For the base
case a sum of squares proves the required $0.81$ bound directly.
The bounded differences argument uses a weaker exponential moment
constant. The choices $T_k=2^{24k}$ and $h_k=2^{120k}$ still suffice
for the $2^{-8k}$ error in the recursion.

At $k=2^j$ the side length is $N_k=2^{k+512kj}100^{2(k-1)}$.
The construction gives a nonempty partial permutation with at most
$N_k$ points and independence ratio at most $\exp(-0.178k)$.
`bracket` chooses $N_k\le n<N_{2k}$. The final estimate uses natural
logarithms and the explicit constant $c=10^{-5}$.

## Reproducing the verification

The package uses Lean `v4.33.0` and mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.
From a committed checkout with the [Lax CLI](https://laxarchive.org/contributing.html), Python 3, latexmk and pdflatex installed, run

```sh
lax doctor
lax build --replay .
python3 verification/check.py
```

The check validates the proof network and the paper links. It then runs [Audit.lean](verification/Audit.lean), which rejects any axiom beyond `propext`, `Classical.choice` and `Quot.sound` in the directly composed theorems. The Lax identifier is `lax-191628`.
