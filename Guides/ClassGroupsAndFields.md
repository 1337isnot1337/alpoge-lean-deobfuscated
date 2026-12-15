# Counting number fields by their ramified primes

The organizing question is **how many degree-$d$ fields can have all their discriminant primes in a prescribed set?** One bound for that question feeds four others. Class-group torsion enters through adjoining roots, with an extra count for how many ideal classes could lead to the same extension.

This guide follows the Alpöge–Anonymous–Claude project 11 source. The [reading edition](../EntryPoints/project-11/ClassGroupsAndFields.lean#L60-L67) pairs two results with different parameter ranges. The discussion traces their proof text without a fresh build or independent verification of the estimates.

## Two sets of quantifiers

`Statements.ClassGroupsAndFields 30–39` counts finite-degree **subfields of a fixed algebraic closure** of $\mathbb Q$. Distinct conjugate subfields can therefore be counted separately. `AtMost` includes both finiteness and a real upper bound on the cardinality. Put $\Delta_K=|\operatorname{disc}K|$ and $\varepsilon=1/(g+1)$.

| Objects counted | Bound apart from the constant |
| --- | --- |
| Degree-$d$ fields with every prime dividing $\Delta_K$ dividing $m$ | $m^\varepsilon$ |
| Degree-$d$ fields with $\Delta_K=D$ | $D^\varepsilon$ |
| Degree-$d$ fields with $\Delta_K\le X$ | $X^{1+\varepsilon}$ |
| Same discriminant cutoff, every nonzero permutation index at least $a$ | $X^{1/a+\varepsilon}$ |
| Classes $c$ with $c^\ell=1$ in one field $K$ of degree $d$ | $\Delta_K^\varepsilon$ |

Here $m,D,a,\ell$ are positive integers and $X\ge1$. In the last row $\ell$ need not be prime. The field in this row can be any number field of the stated degree.

Let $T_0(u)=u$ and $T_{j+1}(u)=2^{T_j(u)}$ (`Statements.ClassGroupsAndFields 14–16`).

* **Five iterations.** The first four rows use $C(d,g)=T_5(2^{7(d+4)^4}(g+1)^6)$. The last uses $C((d+1)\ell,g)$. The parameter $g$ is independent of $d$ and $\ell$ (`Statements.ClassGroupsAndFields 104–120` and `Statements.ClassGroupsAndFields 129–138`).
* **Six iterations.** All rows use $T_6((g+2)^{27})$ with $d\le g$ and, for the last row, $\ell\le g$ (`Statements.ClassGroupsAndFields 53–68` and `Statements.ClassGroupsAndFields 80–96`).

Both proofs in `P.M24334 6–9` feed `w865362` into different assemblies. The six-iteration argument has its own uniform estimates in `P.M62208 152–161` and `P.M06132 78–96`. The rest of this guide follows the five-iteration path in `P.M76920 25–51`.

## Encode a field by a tuple of generators

Start with the extra condition $\Delta_K\le M$ for an integer $M\ge m$. The intermediate target in `P.M23269 11–13` is a constant times $M^\varepsilon$. The degree-zero family is empty. For $d\ge1$, `P.M15351 84–122` takes $N=d^d$, the number of **all functions** $\pi$ from a $d$-element set to itself.

The generator theorem used here (`P.M41202 11–17`) supplies a tuple $(\alpha_\pi)_\pi$ generating the field. Each entry is zero or has an image in $\mathbb C$ equal to the first coordinate $z_0$ of a specially constrained vector $z$. `P.M50007 11–24` records why such vectors are much more restrictive than arbitrary small algebraic integers.

* $z_0$ is a nonzero algebraic integer. The entries of $z$ run through exactly its conjugates as a set.
* On every fiber of $\pi$ the entries sum to zero. If applying a rational polynomial coordinatewise preserves the fiber sums and integrality at the first coordinate but strictly reduces the norm, the new first coordinate must vanish.
* For a prime $q\nmid m$, integrality of $R(z_0)^{k+1}/q$ implies integrality of $R(z_0)/q$ for every rational polynomial $R$ and $k\ge0$. The discriminant hypothesis supplies this condition through `P.M50007 31–32`.

The tuple determines the embedded subfield because the entries generate it (`P.M15351 123–139`). The hard input is now a **one-coordinate count**. Above a threshold $J_0$, for $m\le \exp(J)$ and $\|z\|\le \exp(cJ)$, a finite set of possible nonzero first coordinates for a fixed $\pi$ has size at most $\exp(J/(e+1))$, where $e$ is an adjustable integer parameter (`P.M41202 19–24`). `P.M41854 93–123` passes to minimal polynomials grouped by degree. `P.M41854 152–164` charges up to $d$ roots per polynomial and absorbs the number of degree choices. The bound for each degree uses a separate estimate on coefficient vectors.

Here is how the proof avoids losing a factor $N$ in the exponent. Choose $e+1=N(g+1)$, set $k=J_0(d-1,c,e)$ and $J=\max(k,1+\log M)$. Reinsert the possible zero in each coordinate and multiply. For every finite collection of the fields, its cardinality is at most

$$
\left(1+\exp\frac{J}{N(g+1)}\right)^N
\le 2^N 3^{k+1} M^{1/(g+1)}.
$$

The first inequality comes from the tuple injection and the Cartesian product of the finite coordinate images. The second uses $J\le k+1+\log M$. See `P.M15351 25–31` and `P.M15351 140–185`.

**Remove the extra cutoff.** `P.M79783 252–260` supplies the discriminant divisibility in `P.M41859 24–25`. Consequently $\Delta_K\le m^{d^2+1}$. `P.M09632 43–59` takes this as $M$ and replaces $g+1$ by $(d^2+1)(g+1)$ in the intermediate estimate. The powers cancel exactly, leaving $m^\varepsilon$. `P.M76920 25–31` enlarges the constant to $C(d,g)$.

## How the other four bounds follow

**Fixed discriminant and nearly linear growth.** Set $m=D$ to cover the family with $\Delta_K=D$ (`P.M50657 19–23`). Summing over positive $D\le\lfloor X\rfloor$ gives at most $X$ terms, each bounded by $C(d,g)X^\varepsilon$ (`P.M58567 27–51`).

**The Malle-type upper bound.** An automorphism acts on the embeddings of $K$ in the algebraic closure. Its index is the sum of cycle lengths minus one per cycle. For each $p\mid\Delta_K$, the normal closure argument in `P.M53185 67–81` supplies an automorphism with nonzero index $b$ such that $p^b\mid\Delta_K$ (`P.M41859 27–38`). The assumed lower bound $b\ge a$ yields

$$
\left(\prod_{p\mid\Delta_K}p\right)^a\le\Delta_K\le X.
$$

So the radical is an eligible $m$ between $1$ and $\lfloor X^{1/a}\rfloor$. A union bound over that interval costs at most $X^{1/a}$, and each count costs at most $C(d,g)X^\varepsilon$ (`P.M64306 15–33` and `P.M64306 40–60`). The hypothesis uses an index cutoff and does not prescribe a particular Galois group.

### Counting power classes by adjoining roots

For a class $c$ with $c^\ell=1$, choose an integral ideal $I_c$ representing
$c$ and a nonzero $z_c$ with $I_c^\ell=(z_c)$.
[The generator calculation](../Edition/P/ExplicitBounds/T/TorsionClassGenerators.lean#L24-L66)
shows that the multiplicative valuations of $z_c$ are $\ell$th powers.
If $z_c/z_{c'}$ is an $\ell$th power in $K$, then $c=c'$.

For a positive integer $\ell$, the [general power-class argument](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L135-L154)
starts with nonzero $z_i$ in distinct classes modulo $(K^\times)^\ell$.
It chooses $\theta_i^\ell=z_i$ in a fixed algebraic closure and sends $i$ to
the embedded field $L_i=K(\theta_i)$. This map need not be injective.

**How many indices give the same field?** Fix one field $L$. For two indices in
its fiber, $\theta_i/\theta_j\in K$ would imply $z_i/z_j=(\theta_i/\theta_j)^\ell$
and hence $i=j$. This is exactly the separation hypothesis in the
[bound on radical classes in one extension](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L52-L55).
It gives [at most $\ell^{[L:K]}$ indices](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L91-L115).
Since $\theta_i$ satisfies $X^\ell-z_i=0$, [the degree is at most $\ell$](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L18-L27).
Thus every fiber has size at most $\ell^\ell$.

**How many fields occur?** Let $d=[K:\mathbb Q]$. The possible absolute
degrees are $dj$ with $1\le j\le\ell$. The [discriminant criterion](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L46-L50)
puts the discriminant primes among the divisors of $\ell m$ when $m>0$,
the discriminant primes of $K$ divide $m$ and the valuation condition holds
away from $m$. [Group the fields by degree](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L155-L182).
Apply the [unramified field bound](../Edition/P/Arithmetic/D/DiscriminantAndTorsionCountingBounds.lean#L21-L24) to each group. With $\varepsilon=1/(g+1)$ the count of indices is at most

$$
\ell^\ell \sum_{j=0}^{\ell} C(dj,g)(\ell m)^\varepsilon
\le \ell^{\ell+1}\left(\sum_{j=0}^{\ell} C(dj,g)\right)m^\varepsilon.
$$

The $j=0$ fiber is empty. [The last inequality](../Edition/P/ExplicitBounds/P/PowerClassCountingByRootExtensions.lean#L183-L194)
uses $\ell^\varepsilon\le\ell$ and produces `powerClassCountConstant`.
[Apply the bound to the ideal generators](../Edition/P/ExplicitBounds/C/ClassGroupTorsionFromPowerClasses.lean#L15-L30)
with $m=|\operatorname{disc} K|$. The final comparison in `P.M76920 36–40` absorbs these costs into $C((d+1)\ell,g)$.

## One deeper dependency

The common input `w865362` (`P.M43789 28–37`) concerns rational points with tangent directions and local determinant constraints. Its conclusion gives a nonzero integer polynomial of controlled size vanishing on selected coordinates (`P.M17856 14–38` and `P.M93817 40–41`). The construction in `P.M43789 18–26` uses the same uniform prime-selection result as [Effective Roth](EffectiveRoth.md). Tracing this input through the coefficient count is a separate mathematical task beyond the tuple argument.

To inspect that argument in [MIT archive part 10](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), use the [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-11 P.M15351 | cat -n | sed -n '84,185p'
```
