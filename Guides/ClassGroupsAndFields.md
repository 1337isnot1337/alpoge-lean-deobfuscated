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

**Remove the extra cutoff.** Let $d=[K:\mathbb Q]$ and $\Delta_K=|\operatorname{disc}K|$. Assume $m\ge1$ and every prime $p\mid\Delta_K$ divides $m$. The required divisibility is $\Delta_K\mid m^{d^{2}}$ in absolute value, as stated in the [discriminant divisibility criterion](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L30-L31). The exponent $d^{2}$ comes from two local-to-global steps.

First comes a bound at each prime ideal above a ramified prime. If $\mathcal P$ lies over $p$ and $\mathcal P^{n}$ divides the different, then $\mathcal P^{n}$ already divides the principal ideal generated by $p^{d}$ in the ring of integers, by the [local exponent bound](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L145-L148). Thus no prime ideal above $p$ can occur in the different to a higher power than it occurs in $(p^{d})$. Since $p\mid m$ whenever $p\mid\Delta_K$, each of these prime powers also divides $(m^d)$. This gives $(m^d)\subseteq\mathfrak D_{K/\mathbb Q}$, or equivalently [the different divides $(m^d)$](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L226-L229), with the last local step using $p\mid m$ at each ramified $p$ in the [completion of that inclusion](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L247-L249).

Taking norms turns the ideal inclusion into the discriminant bound. The norm of the different is $\Delta_K$, and the norm of $(m^{d})$ in degree $d$ is $m^{d\cdot d}=m^{d^{2}}$, so $\Delta_K\mid m^{d^{2}}$ by the [norm computation](../Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean#L258-L266). For $m\ge1$ this crude form is then recorded as $\Delta_K\le m^{d^{2}+1}$ in the [absolute discriminant estimate](../Edition/P/ExplicitBounds/R/RamificationCountFromCoreEstimate.lean#L17-L26).

Now feed $M=m^{d^{2}+1}$ into the intermediate tuple count, but first replace $g+1$ by $(d^{2}+1)(g+1)$. With $\varepsilon=1/(g+1)$ the rescaled exponent is $1/((d^{2}+1)(g+1))$, and the two factors of $d^{2}+1$ cancel exactly:

$$
M^{1/((d^{2}+1)(g+1))}
=\left(m^{d^{2}+1}\right)^{1/((d^{2}+1)(g+1))}
=m^{1/(g+1)}=m^{\varepsilon}.
$$

This is the computation in the [rescaled power identity](../Edition/P/ExplicitBounds/R/RamificationCountFromCoreEstimate.lean#L35-L42), applied when the core estimate is used with the larger parameter in [the removal of the cutoff](../Edition/P/ExplicitBounds/R/RamificationCountFromCoreEstimate.lean#L50-L66). Enlarging that constant to the five-fold exponential constant gives the first row, $C(d,g)m^{\varepsilon}$, in the [final assembly](../Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean#L34-L38).

## How the other four bounds follow

**Fixed discriminant and nearly linear growth.** Fix $D$ and take $m=D$. If $\Delta_K=D$ and $p\mid\Delta_K$, then $p\mid D$ trivially, so the fiber over $D$ is contained in the family counted with modulus $D$, by the [fiber containment](../Edition/P/ExplicitBounds/M/MultiplicityFromRamificationSupport.lean#L16-L20). The first-row bound therefore restricts to this fiber, giving $C(d,g)D^{\varepsilon}$ fields with $\Delta_K=D$ in the [multiplicity bound](../Edition/P/ExplicitBounds/M/MultiplicityFromRamificationSupport.lean#L24-L28).

For the cutoff $\Delta_K\le X$, cover the degree-$d$ fields by the fibers over positive integers $D$. A nonzero discriminant has $\Delta_K\ge1$, so only $1\le D\le\lfloor X\rfloor$ can occur, as in [the union of discriminant fibers](../Edition/P/ExplicitBounds/N/NearlyLinearCountFromMultiplicity.lean#L19-L27). Each fiber costs at most $C(d,g)X^{\varepsilon}$, because $D^{\varepsilon}\le X^{\varepsilon}$ there. Summing the $\lfloor X\rfloor$ terms over the finite interval gives

$$
\#\{K:\Delta_K\le X\}
\le\sum_{D=1}^{\lfloor X\rfloor}C(d,g)X^{\varepsilon}
=\lfloor X\rfloor\,C(d,g)X^{\varepsilon}
\le C(d,g)X^{1+\varepsilon},
$$

which is the [summation over the fibers](../Edition/P/ExplicitBounds/N/NearlyLinearCountFromMultiplicity.lean#L47-L56). The finite union bound over $1\le D\le\lfloor X\rfloor$ suffices without tracking overlaps.

**The Malle-type upper bound.** An automorphism $\sigma$ of $L$ acts on embeddings of $K$ into $L$. Each cycle of length $j$ contributes $j-1$ to its index. At a prime $w$ above $p$, $\sigma$ belongs to inertia if $\sigma x-x$ lies in $w$ for every $x\in\mathcal O_L$. Lean expresses this as $w(\sigma x-x)<1$ using a multiplicative valuation. See the [definitions of index and inertia](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L17-L24).

Take $L$ to be the normal closure of $K$ in the fixed algebraic closure, so $L/\mathbb Q$ is Galois. For $p\mid\Delta_K$, choose a height-one prime of $\mathcal O_L$ above $p$. Ramification at $p$ supplies an inertial automorphism of $L$ of some nonzero index $b$ for the embeddings $K\to L$, and inertia forces $p^{b}\mid\Delta_K$. These two inputs are packaged as [ramification, inertia, and the index-power divisor](../Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean#L33-L44). Lifting the automorphism of $L$ to the algebraic closure does not change the cycle type on embeddings, by the [identification of the two indices](../Edition/P/ExplicitBounds/I/InertiaIndexAssembly.lean#L30-L45), so the assembled statement gives an automorphism $\tau$ with index $b\ne0$ and $p^{b}\mid\Delta_K$ in [the normal-closure assembly](../Edition/P/ExplicitBounds/I/InertiaIndexAssembly.lean#L72-L86).

Assume now that every nonzero index is at least $a$. For each $p\mid\Delta_K$ the corresponding $b$ therefore satisfies $b\ge a$. The powers $p^a$ for distinct primes $p$ are pairwise coprime, so their product divides $\Delta_K$, and with $R_K=\prod_{p\mid\Delta_K}p$ this yields $R_K^{a}\le\Delta_K\le X$:

$$
R_K^{a}\le\Delta_K\le X,
\qquad\text{hence}\qquad
1\le R_K\le\left\lfloor X^{1/a}\right\rfloor.
$$

The radical $R_K$ is therefore an eligible modulus: every $p\mid\Delta_K$ divides $R_K$ by construction. This placement of each field into the restricted family with modulus $R_K$ is the step in the [Malle-type covering](../Edition/P/ExplicitBounds/M/MalleUpperBoundFromRamification.lean#L24-L39).

The count is now a union bound over the possible radicals. Each modulus $m\le X^{1/a}\le X$ contributes at most $C(d,g)m^{\varepsilon}\le C(d,g)X^{\varepsilon}$ fields, by the [per-modulus estimate](../Edition/P/ExplicitBounds/M/MalleUpperBoundFromRamification.lean#L46-L54). Summing over $1\le m\le\lfloor X^{1/a}\rfloor$ gives

$$
\sum_{m=1}^{\lfloor X^{1/a}\rfloor}C(d,g)X^{\varepsilon}
\le C(d,g)X^{1/a+\varepsilon},
$$

as computed in the [final summation](../Edition/P/ExplicitBounds/M/MalleUpperBoundFromRamification.lean#L56-L67). The same argument works for any Galois group whose nonzero indices are at least $a$.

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
with $m=|\operatorname{disc} K|$. The
[final comparison](../Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean#L43-L47)
absorbs these costs into $C((d+1)\ell,g)$.

## One deeper dependency

The common input `w865362` (`P.M43789 28–37`) concerns rational points with tangent directions and local determinant constraints. Its conclusion gives a nonzero integer polynomial of controlled size vanishing on selected coordinates (`P.M17856 14–38` and `P.M93817 40–41`). The construction in `P.M43789 18–26` uses the same uniform prime-selection result as [Effective Roth](EffectiveRoth.md). Tracing this input through the coefficient count is a separate mathematical task beyond the tuple argument.

To inspect that argument in [MIT archive part 10](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), use the [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-11 P.M15351 | cat -n | sed -n '84,185p'
```
