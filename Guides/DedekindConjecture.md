# Dedekind’s conjecture through two quotient representations

A difference of characters gives a formal quotient of $L$-functions.
Why should it be entire? Here the difference is the character of an actual representation on a quotient vector space.
The proof then shows that this representation has no fixed vectors. That last step removes the possible pole at $1$.

This guide follows the Alpöge–Anonymous–Claude `project-zeros` source. The reading edition renames the two entry points.
The internal theorems below are imported from the archive. This account traces their statements and proof bodies without a new Lean build.

## Two parts of the published statement

`Statements.DedekindConjecture 10–22` defines `Statement` as a conjunction.
For each row one seeks an entire $f$ satisfying the given identity for all $\Re s>1$.

| Entry | Fields | Identity |
| --- | --- | --- |
| [C, quotient](../EntryPoints/project-zeros/DedekindConjectureC.lean#L12-L25) | A number field extension $k\subseteq K$ | $f(s)\zeta_k(s)=\zeta_K(s)$ |
| [E, compositum](../EntryPoints/project-zeros/DedekindConjectureE.lean#L96-L104) | Number fields $K_1,K_2$ in a fixed algebraic closure of $\mathbb Q$ | $f(s)\zeta_{K_1}(s)\zeta_{K_2}(s)=\zeta_{K_1K_2}(s)\zeta_{K_1\cap K_2}(s)$ |

Neither row assumes that the displayed fields are Galois over $\mathbb Q$.
The product formulations avoid division at possible zeros. The equality with the original zeta functions only has to hold in the domain of convergence.

`P.M72031 6–10` names the two results `w715011` and `w353361`. Their types `w552363` and `w158968` in `P.M52719 14–23` write the identities in the opposite direction.
The second type takes intermediate fields in an arbitrary ambient **number field**. The published ambient algebraic closure is larger, so E also needs a transport step.

## The analytic input both proofs use

Both calls in `P.M72031` take `w920300.v556251.w750324` (`P.M13623 7–8`) as their argument.
This theorem supplies `w165825`, defined in `P.M58662 40–50`, for **all** finite-dimensional complex representations of a Galois group.
It allows a factor $(s-1)^{-\dim V^G}$ multiplying an entire function in the Euler product formula.
The [published Artin entry](../EntryPoints/project-zeros/ArtinHolomorphy.lean#L12-L15) handles nontrivial irreducible representations. The two results share `w619974` in `P.M20676 54–71`.
The quotient representations used here may be reducible or even zero-dimensional.

Work inside a finite Galois extension $M/\mathbb Q$ with group $G$.
Write $\mathcal L(\chi,s)$ for `w258296`, the series in `P.M82919 23–39`.
It sums over primes $v$ and positive integers $j$, averaging the character over the pairs of primes above $v$ and lifts of the $j$th power of Frobenius.
The multiplier is $(Nv)^{-js}/j$. On $\Re s>1$ it is additive and subtractive in the character by `P.M13345 60–78`.

For a representation $\rho$ with $V^G=0$, `w621281` in `P.M13345 97–108` gives an entire $f$ with

$$
f(s)=\exp\mathcal L(\chi_\rho,s)\qquad(\Re s>1).
$$

The proof chooses valid local factors using the first half of the Artin theorem.
Its second half gives a limit of the product, with $(s-1)^0=1$.
`P.M81545 41–49` identifies another limit of the same product as the exponential. `HasProd.unique` equates them.

For a subfield $E$ of $M$ let $H_E$ fix $E$ pointwise and put $\pi_H=\operatorname{Ind}_H^G\mathbf 1$.
Then `w579001` and `w903744` (`P.M13345 82–95`) give

$$
\zeta_E(s)=\exp\mathcal L(\pi_{H_E},s)\qquad(\Re s>1).
$$

Two ingredients matter. The trivial character over $E$ gives its zeta function (`P.M29016 110–119`).
Induction to $\mathbb Q$ preserves the series by grouping terms with matching powers of ideal norms (`P.M62316 82–96`).
All that remains is to construct the right characters.

## Functions on cosets

`P.M70825 15–29` uses right translation $(R_x f)(g)=f(gx)$ on functions $G\to\mathbb C$.
Write $U_H$ for the subspace of functions invariant under **left** multiplication by $H$.
These are functions on $H\backslash G$. Right translation preserves the space because $h(gx)=(hg)x$.

* `P.M29580 11–28` shows $H\le H'$ implies $U_{H'}\subseteq U_H$ and $U_{H_1}\cap U_{H_2}=U_{\langle H_1,H_2\rangle}$. For the latter identity the left translations fixing a given function form a subgroup.
* `P.M29580 30–40` proves stability and shows every vector fixed by all $R_x$ lies in every $U_H$.
* `P.M50705 40–49` identifies the trace of $R_g$ on $U_H$ with $\pi_H(g)$ using the averaging projection over $H$. The definition in `P.M41277 20–21` counts conjugating elements $x$ with $x^{-1}gx\in H$ and divides by the order of $H$.

### Why a fixed coset must vanish

`w807072` (`P.M15249 31–55`) constructs $Y/U$ for stable subspaces $U\subseteq Y$ and computes its character by subtracting traces.
Suppose every fixed vector in $Y$ lies in $U$. A fixed **class** $[y]$ need not come with a fixed representative.
`P.M15249 56–81` solves this by averaging

$$
v=\frac{1}{\#G}\sum_{g\in G} R_g y.
$$

Translation permutes the summands, so $v$ is fixed and belongs to $U$.
In the quotient every term represents the same class $[y]$, hence $[v]=[y]$. But $[v]=0$.
This explains why the invariant dimension is zero in both applications.

## C. The quotient of two zeta functions

`w778041` (`P.M13345 110–123`) uses `w070653` (`P.M19830 11–27`) to embed the tower $k\subseteq K$ in a common normal closure $M$.
By `P.M29580 42–49`, $H_K\le H_k$. Thus $U_{H_k}\subseteq U_{H_K}$.
`w224306` (`P.M13345 22–31`) takes the quotient

$$
V=U_{H_K}/U_{H_k},\qquad \chi_V=\pi_{H_K}-\pi_{H_k}.
$$

The fixed functions are constant and already lie in $U_{H_k}$. Applying the analytic input and adding $\mathcal L(\pi_{H_k},s)$ to $\mathcal L(\chi_V,s)$ gives the desired product identity after exponentiating.
`Statements.DedekindConjectureProvedC 8–32` contains several tactic alternatives. With the type of `w715011` in view, the order $k,K$ and symmetry of the equation suffice.

## E. Why the intersection factor has a plus sign

`w233032` (`P.M13345 125–142`) starts with $K_1,K_2$ in a number field $M_0$, passing to a Galois overfield $M$.
Write $H_i=H_{K_i}$, $J=\langle H_1,H_2\rangle$ and $I=H_1\cap H_2$.
`P.M86696 11–38` checks that the fixing subgroup of the compositum is $I$ and that of the intersection is $J$.
The second equality uses the Galois correspondence in $M$. The subgroup join means the subgroup generated by both subgroups, even when they do not commute.

`w237447` (`P.M13345 33–54`) takes

$$
V=U_I/(U_{H_1}+U_{H_2}).
$$

The denominator lies in $U_I$ and contains every constant function.
Trace additivity in `P.M81087 34–36` gives the character of the sum as $\pi_{H_1}+\pi_{H_2}-\pi_J$, since the intersection of the two subspaces is $U_J$.
Subtracting this from $\pi_I$ gives

$$
\chi_V=\pi_I+\pi_J-\pi_{H_1}-\pi_{H_2}.
$$

The term $\pi_J$ restores the overlap counted twice. Exponentiating the corresponding sum of series gives the four zeta factors.

**Check with a biquadratic extension.** Take $K_1=\mathbb Q(\sqrt2)$ and $K_2=\mathbb Q(\sqrt3)$ inside their compositum.
The group has order four, $I$ is trivial and $J=G$. At the identity the character equals $4+1-2-2=1$.
If instead $K_1\subseteq K_2$, the quotient space vanishes because the two spaces of coset functions are nested. In that case $f=1$ works.

### Returning to the algebraic closure

[The transport lemma](../EntryPoints/project-zeros/DedekindConjectureE.lean#L20-L37) matches ideals of each norm through a ring equivalence.
`Statements.DedekindConjectureProvedE 11–28` obtains norm preservation by comparing the finite quotient rings. This gives equality of the defining coefficients of both zeta functions.

[The normal closure argument](../EntryPoints/project-zeros/DedekindConjectureE.lean#L39-L60) takes the normal closure of $K_1K_2$ inside the given algebraic closure.
`Statements.DedekindConjectureProvedE 30–51` restricts both fields to this finite ambient field, applies the intermediate-field result and identifies both join and meet after lifting.
The first route in `Statements.DedekindConjectureProvedE 87–99` has the required types after reversing the equality.
The additional routes via subfields or complex embeddings are tactic alternatives. They impose no extra hypotheses.

## Follow the sources

All numbered modules here are in `Arithmetic_part12of14.tar.gz`. With the archive in the repository root, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-zeros P.M13345 | cat -n
```

A useful next translation is `P.M15249 31–81`. Preserve the distinction between a fixed vector and a fixed class.
For a separate analytic contribution, trace the regrouping in `P.M62316 82–96` through the end of that proof, including ramified primes.
