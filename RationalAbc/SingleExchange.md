# One elementary exchange

[`combine_exchanges`](ExchangeSum.lean#L160-L201) adds one estimate for each level and index. That estimate is the hypothesis [`SingleExchange I U`](ExchangeSum.lean#L78-L88). [`single_exchange`](SingleExchange.lean#L484-L488) proves it from the hypotheses in the last section. The argument is that of w280393, project 11, P.M78494 lines 92–256.

On a Hadamard fibre, [`single_exchange_of_hadamard`](SingleExchange.lean#L494)
supplies the four-point inequality using the [proof by subdivision](Lifts/Projection.md).
The [sampling laws](ExchangeUniformity.lean#L119-L126) or identification
with the [coordinate experiment](ExchangeUniformity.lean#L130-L134)
also supply `LocalComposition` and `PairMarginalUniform`. Either route
leaves `ConeOperations`, `InterpolationTest` and `FibreInterpolationIdentity`
as explicit inputs beyond the level system and interpolation data.
The [projective construction](ProjectiveExchange.md) proves the test
and derives the affine pair identity from its projective counterpart
for the interpolation it constructs.

## The estimate

Fix a prime $p$, an integer $n\ge0$ and $0<\eta<1/4$. Indices $j$ range over $0,\dots,n-1$. Let $E$ be a jointly uniform family of rows with values in $\mathbb Z/p^n$, and let $\alpha\ne\gamma$ be two rows. For $s\in\mathbb Z/p$, $U_s(w)$ is the level combination with weight $w$ of the family in which row $\alpha$ is replaced by $E_\alpha+sE_\gamma$. Here and below, $s$ multiplies through its representative in $\{0,\dots,p-1\}\subset\mathbb Z/p^n$. Write $\langle\cdot,\cdot\rangle$ and $\|\cdot\|$ for the pairing and norm of the local geometry, and $\mathrm{Gram}(a,b)$ for the explicit Gram form `levelGram`.

Fix a level $x>0$ and an index $j$. Its endpoints are $\ell=x(1-\eta/4)$ and $u=x(1+\eta/2)$, and $\lambda=\log(u/\ell)$. Let $\pi$ be the pair weight of $\alpha,\gamma$ at $(x,j)$. Assume $u\le L$ and $0\le c\le 1$. The weight $R$ has nonnegative tail gap between $\alpha$ and $\gamma$, and zero gap at $(x,j)$. Let $T$ be a set of residues with $2|T|+8\le p$. With $h$ the interpolation over $T$, at $s$, of $v\mapsto U_v(c\ell\pi+R)$, [`single_exchange_le`](SingleExchange.lean#L433-L477) proves

$$|T|\,\mathrm{Gram}(c\ell\pi,\,c\ell\pi+R)-c(1+\eta)\ell^2\lambda-\frac{2\bigl(|T|(2+2n)L^2+\|h\|L\bigr)}{p}\le\langle h,\,U_s(c\ell\pi)\rangle$$

under the hypotheses of that theorem.

## The argument

1. **Different points.** Let $t\ne v$. [`inner_pair_remainder`](SingleExchange.lean#L323-L333) proves $\langle U_t(\pi),U_v(R)\rangle=\mathrm{Gram}(\pi,R)$ under its hypotheses. Both combinations are rewritten with one family. Its row $\alpha$ is $E_\alpha+vE_\gamma$ and its row $\gamma$ is $E_\alpha+tE_\gamma$. The weight $\pi$ then has its rows $\alpha$ and $\gamma$ exchanged. By `levelGram_swap`, the exchange subtracts $\lambda$ times the tail gap of $R$ at $(x,j)$, which is zero.
2. **One interpolation of the pair.** Let $T'$ be a set with $|T'|\ge3$ and $q_t=\ell\,U_t(\pi)$. [`pair_interpolation`](SingleExchange.lean#L341-L350) gives, under its hypotheses, the squared norm of the interpolation $g$ of $q$ over $T'$ at $s$,
   $$\|g\|^2=|T'|^2\ell^2(2j+1)\lambda-2|T'|\ell(u-\ell)+(u^2-\ell^2),$$
   and the squared distance $u^2-\ell^2$ from $g$ to $|T'|\,q_s$. For $|T'|=3$, $j=0$, $x=1$ and $\eta=1/10$, this gives $\|g\|^2\approx0.347$, below $|T'|^2\|q_s\|^2=9\ell^2\lambda\approx0.634$, consistent with the bound $\|g\|\le|T'|\,\|q_s\|$ from `Interpolation.norm_le`.
3. **Disjoint sets.** Let $T$ be disjoint from $T'$ and $c\ne0$. [`exchange_disjoint_le`](SingleExchange.lean#L366-L429) applies `InterpolationTest` to the sets $T,T'$, the maps $v\mapsto c\,q_v$, $v\mapsto U_v(R)$ and $q$, and $\xi=|T'|/c$. Then [`scaled_test_le`](SingleExchange.lean#L236-L257) rearranges the result. Put $d=\sqrt{u^2-\ell^2}$ and $e=\sqrt{\mathrm{Gram}(\ell\pi,\ell\pi)}$. Under its hypotheses, `exchange_disjoint_le` bounds $\langle h,U_s(c\ell\pi)\rangle$ below by $|T|\,\mathrm{Gram}(c\ell\pi,c\ell\pi+R)-c\ell(u-\ell)-\bigl(|T|(2\ell(u-\ell)+de)+\|h\|d\bigr)/|T'|$.
4. **The complement.** For $c=0$ the left side is at most $0$ and the right side is $0$. Otherwise [`single_exchange_le`](SingleExchange.lean#L433-L477) takes $T'$ to be the complement of $T$. Then $|T'|=p-|T|\ge3$ and $p\le2|T'|$. For example, $p=11$ and $|T|=1$ give $|T'|=10$. It also uses $\ell(u-\ell)\le(1+\eta)\ell^2\lambda$, $\ell(u-\ell)\le L^2$, $d\le L$ and $e\le2nL$. For $x=1$ and $\eta=1/10$, the first inequality reads $0.0731\le0.0775$. Together they give $|T|(2\ell(u-\ell)+de)+\|h\|d\le|T|(2+2n)L^2+\|h\|L$. Dividing by $|T'|\ge p/2$ gives the error term of the estimate.

## Why a pair of rows is uniform

For distinct rows $\alpha,\gamma$, the projection $x\mapsto(x_\alpha,x_\gamma)$
is a [surjective additive map](ExchangeUniformity.lean#L82-L90).
To hit $(a,b)$, start with the constant tuple $b$ and set row $\alpha$
to $a$. This leaves row $\gamma$ untouched (P.M54853 lines 30–32).
All fibres have the same size by translation (P.M74183 lines 34–40).
For example, over three residues with four rows each pair has nine
extensions among 81 tuples, giving probability $1/9$.

[Counting on a finite observation space](ExchangeUniformity.lean#L49-L62)
turns this cardinality ratio into the event probability (P.M17797 lines
187–189 and P.M74183 lines 21–27). Postcomposition preserves locality
because it reads the same coordinates. These steps use only the `joint`
and `post` fields of [Experiment.Laws](ResidueSampling.lean#L45-L60),
proved for the [coordinate experiment](CoordinateExperiment.lean#L175-L193).
For arbitrary arithmetic data the probability and locality fields have
no such laws built in.

## Inputs to the general estimate

| Hypothesis | Statement | Source |
| --- | --- | --- |
| [`FibreInterpolationIdentity`](SingleExchange.lean#L142-L149) | The two identities of step 2 for `shiftedPairCombination`, kept in one statement, for every level, index, jointly uniform pair $(E_1,E_2)$, set $N\subseteq\mathbb Z/p$ of at least three residues and residue $s\in\mathbb Z/p$ | Assumed by w280393 as w576916, P.M89833 lines 71–79. The source takes $N$ and $s$ in the projective line over $\mathbb Z/p$ and its own interpolation. Here the point at infinity is excluded and `I.interpolate` interpolates. The source derives and uses this instance at P.M78494 lines 115–123. |
| [`InterpolationTest`](SingleExchange.lean#L154-L162) | A lower bound for the pairing of two interpolations over disjoint sets | P.M78494 lines 63–70. The source derives it from w229568, P.M49599 lines 20–26. |
| [`QuadrupleInequality`](SingleExchange.lean#L167-L168) | $\mathrm{dist}(a,b')^2+\mathrm{dist}(a',b)^2-\mathrm{dist}(a,b)^2-\mathrm{dist}(a',b')^2\le2\,\mathrm{dist}(a,a')\,\mathrm{dist}(b,b')$ on the fibre | P.M03765 lines 21–23. [Reshetnyak’s inequality](Lifts/Projection.lean#L212) proves this on Hadamard spaces. |
| [`PairMarginalUniform`](SingleExchange.lean#L69-L71) | Two distinct rows of a jointly uniform family are jointly uniform | P.M54853 line 30 (proved there at lines 31–32) |
| [`ConeOperations`](SingleExchange.lean#L183-L187), with a `HadamardSpace` instance | The fibre is a metric cone and a Hadamard space. The distance, scaling, norm and pairing of the geometry are those of the cone. | P.M70436 lines 20–21 |
| [`LocalComposition`](SelectionFrame.lean#L59-L63) | A local map stays local after a self-map of its finite value set | Replaces the composition with an equivalence in P.M54853 lines 26–28. This also [supplies the shear law](ExchangeUniformity.lean#L136-L144) of `Interpolation` by setting the updated row’s coefficient to one (P.M54853 lines 75–77 and 100–101). |

Apart from the laws in the fields of `Interpolation` and `LevelSystem`, `single_exchange` uses only these hypotheses. The estimate retains the explicit data hypotheses of w280393. The proof uses the residue case of w576916 through `FibreInterpolationIdentity`. The source derives several of the other inputs in its concrete geometry.
