# Two estimates for lifting a single constraint

A lattice expression starts from two kinds of constraints, weights and
translated thresholds. The local estimate needs to know where each one
lands on the grid and how much length can be lost. [LiftWordBounds](LiftWordBounds.lean)
then combines these estimates over joins and meets.

## Weights

In [LiftWeightBounds](LiftWeightBounds.lean), project 11 P.M83101, a sample
has a pair of coordinates at each index β. Write the pair as (x, u) and
put y = A + Δ − x. Inside the truncated strip we have

```text
A ≤ x + u < A + Δ,     hence     y − Δ ≤ u < y.
```

The lift puts the normalized grid coordinate q within 3 of y. In
particular q − (3 + Δ) ≤ u and u − 3 ≤ q. These two inequalities
explain the different losses in the two directions.

Let b be the number of grid coordinates. The scale ensures that
b(3 + Δ) ≤ eN. The tail in the outer region consists of points where
some pair sum reaches A + Δ or the sum of second coordinates reaches N.
Inside the strip only the second alternative is possible.

- If the total grid weight is at least (1 + e)N, every nearby sample
  in the strip has total second coordinate at least N. This grid block
  lies in the lifted tail.
- If a grid block comes from the tail, its total weight is at least
  N − 3b, hence at least (1 − e)N.
- For weights between zero and one, multiplying u − 3 ≤ q by a weight
  costs at most 3 per coordinate. A half-space at γN therefore gives
  a grid weight at least (γ − e)N, with the lifted tail as a second
  possibility.

These are the inclusions used in P.M57609, lines 51–55.

## Translated thresholds

In [LiftThresholdBounds](LiftThresholdBounds.lean), P.M16142, take the
nonempty set U of coordinates over the selected slots. Write
c = |U| A − θN. The symmetry translating the half-space preserves length,
the outer region and the part discarded outside the strip. Subtracting
the discarded length leaves precisely the Gaussian mass in the strip.

Compare the half-spaces cut at c and at c + 9|U|. The deeper one maps
inside the required grid region. Indeed, the grid constraint uses
q − Δ + 6. The lift gives q ≤ y + 3, so

```text
q − Δ + 6 ≤ A + 9 − x.
```

Summing over U proves the inclusion. The polynomial representing the
translation has constant coefficient one. [GridShifts](GridShifts.lean)
makes its action a unit, so the image of this region has the same length.

The uncovered part is contained in a slab of width 9|U|. Its mass is
at most (2/5)·9|U|/σ. One length comparison costs η = 1/(4σ) and a join
costs 2η. Since |U| ≤ b, the total error is bounded by

```text
(2/5)·9|U|/σ + 3η ≤ ((18/5)b + 3/4)/σ.
```

This is the threshold input in P.M57609, lines 56–58. The
[declaration map](../data/local-bounds.tsv) pairs the original statements
with the corresponding proofs, including the private lemmas.
