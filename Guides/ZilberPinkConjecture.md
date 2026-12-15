# Zilber–Pink through optimal subvarieties

For a fixed subvariety $V$, the formal statement gives two kinds of finiteness.
There are **finitely many optimal subvarieties** of $V$.
Inside a fixed special ambient set $S$ containing $V$, there is a **finite cover by atypical subvarieties** of all the atypical components in $V$.
The second assertion allows many different components inside one member of the cover.

The [entry point](../EntryPoints/project-zilber-pink/ZilberPinkConjectureC.lean#L15-L29) combines four results from the Alpöge–Anonymous–Claude archive `project-zilber-pink`.
The order in `Statements.ZilberPinkConjecture 310–311` is pure finiteness, mixed finiteness, pure effective bounds and mixed effective bounds.
Each of the first two includes geometric conclusions needed to interpret the dimensions and defects.

This is a source reading. It follows selected proof steps and identifies imported results. It does not independently check the Lean proofs or compare the public definitions with every formulation of Zilber–Pink.

## What the geometric data supply

Write **C** for `Statements.ZilberPinkConjecture`. In the pure case the caller supplies an integral Lie lattice $L$, a period point $J_0$ and an arithmetic group $\Gamma$.
In particular the lattice structure includes the bracket identities.
Let $A_J=\operatorname{ad}(J)$ and let $B$ be the matrix of traces of products of adjoint matrices.
A period point satisfies

$$
A_J^3=-A_J,\qquad -B(1+2A_J^2)\ \text{is positive definite}.
$$

The domain $X$ is the connected component of $J_0$ in that locus.
A frame has $\operatorname{rank}(A_{J_0})/2$ independent complex columns in the $i$-eigenspace of $A_J$.
Elements of $\Gamma$ are integral automorphisms preserving the bracket and the component.
A finite set of representatives must cover all allowed integral automorphisms by left cosets of $\Gamma$ (**C** 15–49).

There are two ways to specify a subset of $X$ in **C** 53–80.

* **Closed.** Take a family of forms and require every form to vanish on every frame of the point. The forms satisfy analyticity, a determinant transformation law, invariance under $\Gamma$ and a norm bound. A subvariety is a nonempty irreducible closed set.
* **Special.** Take a rational subspace $U$ closed under the bracket. Intersect its real span with $X$, require this intersection to be nonempty, and take its $\Gamma$-saturation.

To define dimension, take the supremum of the lengths $m$ of strictly increasing chains of $m+1$ subvarieties contained in the set.
**C** 97–106 makes the following facts conclusions of the theorem.

1. Every point orbit and every special set is a subvariety.
2. The greatest chain length in $X$ equals the prescribed complex dimension.
3. Every subvariety $W$ has a least special superset $\langle W\rangle$ under inclusion.

## Why a finite cover follows

**C** 82–95 defines defect by taking the infimum of dimensions of special supersets and subtracting $\dim W$ in the integers.
With the least special superset this reads

$$
d(W)=\dim\langle W\rangle-\dim W.
$$

A subvariety $W\subseteq V$ is optimal in $V$ if $d(W)<d(Y)$ whenever $W\subsetneq Y\subseteq V$ and $Y$ is a subvariety.
In particular $V$ itself qualifies if it is a subvariety.

For atypicality fix $V\subseteq S$ as above.
There must be a special $T\subseteq S$ such that $W$ is a maximal subvariety of $V\cap T$ and

$$
\dim V+\dim T<\dim W+\dim S.
$$

For instance, if $S$ has dimension four and $V,T$ both have dimension two, a one-dimensional component exceeds the expected dimension zero.
It has defect at most one, strictly less than $\dim S-\dim V=2$.

The general argument is `w483806` in `P.M41482 34–74`.
Its abstract setting includes bounded chain lengths, closure under finite unions, a minimal member in any nonempty family of closed sets, special closures and finiteness of optimal subvarieties.
See `P.M07519 19–35` and `P.M07519 142–143`.

1. Start with an atypical $W$. Since $T$ contains it, $d(W)\le\dim T-\dim W<\dim S-\dim V$.
2. Among subvarieties $Y$ with $W\subseteq Y\subseteq V$ and $d(Y)\le d(W)$, choose $U$ of greatest dimension.
   The set of candidate dimensions contains $\dim W$ and is bounded by $\dim V$. This is the use of `Nat.sSup_mem` in `P.M41482 48–54`.
3. If $U$ were contained strictly in a subvariety of $V$ of no greater defect, that subvariety would be another candidate of strictly greater dimension. Thus $U$ is optimal.
4. Set $T'=\langle U\rangle$. Leastness gives $T'\subseteq S$. If $U\subsetneq Y\subseteq V\cap T'$ for a subvariety $Y$, then
   $d(Y)\le\dim T'-\dim Y<\dim T'-\dim U=d(U)$, contradicting optimality.
   So $U$ is a component of $V\cap T'$, and the strict inequality from step 1 persists since $d(U)\le d(W)$.

The covering family consists of those optimal subvarieties which are themselves atypical.
The witness $T'$ can differ from $T$. This freedom is why the argument can enlarge $W$.
For the pure application see `P.M72674 683–686`, `P.M72674 711–712`, `P.M75138 130–137` and `P.M75138 161–166`.

## Where optimal finiteness enters

The two qualitative results come from projections in `P.M06008 5–9` of a joint theorem in `P.M91883 5–7`.
For the pure case `P.M72674 2759–2762` chooses an auxiliary system.
Follow `P.M72674 747–750` through `P.M15421 8–12` to `P.M75164 95–100` for the use of a level-three model.

The abstract theorem `w099475` in `P.M07519 200–201` is conditional.
The source supplies it in `P.M72674 341–342`. Its four inputs explain the value of passing to projective coordinates.

* The model gives nonzero coordinate vectors $\theta(p)$ and finitely many open patches on which the homogeneous equations recover its image up to scaling (`P.M07519 49–58`).
* The special sets include a least special set $\operatorname{sp}(p)$ through each point. Bounded complexity gives finite families. Conjugation by an automorphism of $\mathbb C$ fixing a chosen parameter can be realized on the coordinates while preserving $\dim\operatorname{sp}(p)$ (`P.M07519 80–85`).
* If the coordinate ratios lie in an extension of degree at most $d$ over the prime subfield of $\mathbb C$, $\operatorname{sp}(p)$ has a complexity witness at most $c d^k$ for fixed $c,k$ (`P.M07519 71–72` and `P.M07519 86–87`).
* For each closed $V$ and $\varepsilon>0$ there is a constant $C_V(\varepsilon)$. Take a finite family of projectively distinct points of $V$ with $\dim\operatorname{sp}(p)$ constant and complexities at most $T\ge1$.
  If its size exceeds $C_V(\varepsilon)T^\varepsilon$, some member $p$ lies on a positive-dimensional subvariety $Y\subseteq V$ satisfying
  $\dim\operatorname{sp}(\tau)\le\dim\operatorname{sp}(p)+\dim Y$ for all $\tau\in Y$ (`P.M07519 67–68` and `P.M07519 88–90`).

The last input converts a large family into a geometric witness. Its constant can depend on $V$ and $\varepsilon$ but must work for all $T$ and all common special dimensions.
Proving the input for the model is a separate mathematical task from the deduction of finiteness.

## The mixed version

**C** 170–194 adds a grading element $w$ with adjoint eigenvalues among $0,1,2$, a centrality condition and a rational subspace $u$ of degree two.
A mixed period point uses a pure degree-zero element, a real degree-one vector and a complex degree-two vector.
Frames now use the $-1$ eigenspace of the transpose of the adjoint. Allowed automorphisms fix the degree-two part pointwise (**C** 198–213).

In **C** 217–239 the vanishing test uses sums of forms with a common weight and rational character indices agreeing on $u$.
The orbit relation $R$ allows $\mu'=\gamma(1+\operatorname{ad}s)\mu$ with $s$ in the complex span of $u$.
A special set comes from a bracket-stable rational subspace containing $u$ by taking the relational image of its nonempty domain.

**C** 241–243 instantiates the abstract predicate of **C** 120–151.
Closed sets are proved equal to their relational images. The greatest chain length is
$\operatorname{complexDimension}(D,\mu_0)-\dim_{\mathbb Q}u$, with natural-number subtraction.
The same optimality and covering quantifiers apply.

In the mixed proof `P.M04808 4` obtains an auxiliary system via `P.M50220 3–5`.
The first conjunct in `P.M81599 8–10` comes from `P.M02396 232–238`.
There `w996256` obtains the intermediate property `w200147` and `w558615` transfers the result to the mixed setting. See `P.M05219 93–96` for the intermediate finiteness assertion.

## What the effective bounds control

**C** 253–269 and 279–306 fix a size $s$ bounding $n$, the absolute structure constants and the number of coset representatives needed.
In the mixed case it also bounds numerators in absolute value and denominators for $w$ and for a spanning family of $u$.

For **every closed** $V$, possibly reducible, some defining weight cutoff $\delta$ exists.
For **every** valid cutoff $\delta$, put $C=\operatorname{ack}(22,\delta+s+1)$ in the pure case and $C=\operatorname{ack}(26,\delta+s+1)$ in the mixed case.
There are finitely many optimal $W$, at most $C$, and each is a component of some $Z$ cut out in weight at most $C$.
A mixed cutoff also bounds character indices in the stated rational height.
The definition allows a set of equations of unspecified cardinality. The component clause leaves open whether $W$ itself admits equations of that weight.

The pure proof passes through `P.M16072 4`, `P.M26614 4–6` and `P.M65686 1938–1941`.
In `P.M72038 48–62` and `P.M72038 75–89` look for the choice of point in the same component, the level-three subgroup and the return to $\Gamma$.
The mixed proof goes through `P.M43514 24–30` and `P.M84147 98–102`.
`P.M27493 91–123` uses an auxiliary embedding, a factorial level divisible by three and a bound on the number of coordinates.

## Which arithmetic assumptions are discharged

`P.M06673 5–8` supplies `w001137.both`. Its type in `P.M50461 7–16` includes two uniform conclusions.

* For every number field $K$ there is a holomorphic, nowhere zero function on $\Re s>1/2$ agreeing with $(s-1)\zeta_K(s)$ on $\Re s>1$. The type asks for some common positive strip width, and the proof chooses $1/2$.
* For a Galois extension $L/K$ of number fields, $\sigma\in\operatorname{Gal}(L/K)$ and a positive integer $r$, there is a prime ideal $Q$ of $L$ with arithmetic Frobenius $\sigma$. The norm of the prime below $Q$ in $K$ is a rational prime $p\nmid r$ with
  $p\le ([L:\mathbb Q]+\log|\operatorname{disc}L|+\log r+2)^{24}$.

The source imports the analytic input through `P.M85766 10` and `P.M26845 17–22`.
`P.M90265 12–16` provides the prime-counting estimate used in `P.M45190 155–185` and `P.M45190 187–208`.
The qualitative route weakens the fixed exponent to an existential one (`P.M59422 4` and `P.M53917 7–16`). The effective results in `P.M08372 7` and `P.M08372 19` use the original package.
A caller of the public statement supplies neither arithmetic theorem.

Finally `Statements.ZilberPinkConjectureDefinitions 16–24` converts the lattice and mixed data.
`Statements.ZilberPinkConjectureDefinitions 182–199` combines the four equivalences, and `Statements.ZilberPinkConjectureProvedC 1–6` applies the reverse implication to the imported results.

To inspect the covering argument, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) from the repository root with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-zilber-pink P.M41482
python3 scripts/inventory.py --read . project-zilber-pink P.M41482 | cat -n | sed -n '34,74p'
```
