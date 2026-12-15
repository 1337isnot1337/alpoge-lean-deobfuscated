# How much does deleting a tail cost?

Take $k+2$ points $z_0, z_1, \ldots, z_{k+1}$ in a metric cone. Assume
$d(z_v,0)\le r$ for each $v\ge2$. Under the three combination laws below,
[`labelled_tail_distance`](TailDistance.lean) proves

$$d(\operatorname{comb}(z),\ z_0\boxplus_2 z_1)\le k r.$$

Here $x\boxplus_2 y$ is twice the Hadamard midpoint of $x$ and $y$.
For example, deleting three entries at distance at most $0.1$ from the
vertex changes the combination by at most $0.3$.

## Why there are two steps

1. **Compute the combination on a zero tail.** Assign each position $i$
   a distinct label $c(i)$. Extend the family by zero outside the image of
   $c$. Injectivity recovers $z_i$ at $c(i)$. If the tail already vanishes,
   the restriction law `hrestrict` lets us retain just the first two
   labels. The two-point law `hpair` then gives $z_0\boxplus_2 z_1$.
   This proves `comb_eq_box_of_tail_zero`.
2. **Bound the cost of reaching that case.** Set $z'=\operatorname{truncateTail}(z)$.
   The third law `hlip` bounds the distance between the two combinations
   by $\sum_v d(z_v,z'_v)$. The first two terms vanish and the remaining
   $k$ terms sum to at most $kr$. When $k=0$ the empty sum is zero,
   so there is no need to assume $r\ge0$ separately.

The general lemma `tail_distance` accepts the zero-tail formula as an input.
The final corollary `labelled_tail_distance` supplies it using step 1.
The three laws remain explicit hypotheses on the combination.

## Where arithmetic enters

Project 11, P.M54950 lines 60–61 states the bound for the particular
labelled combination in the archive. It assumes $k+2\le p$.
P.M87242 line 51 uses this to ensure that the labels stay distinct
in characteristic $p$. The reading takes injectivity as its input.
P.M87242 lines 12–43 give the support argument. Lines 48–66 apply
the Lipschitz bound to the truncation and sum the tail.
