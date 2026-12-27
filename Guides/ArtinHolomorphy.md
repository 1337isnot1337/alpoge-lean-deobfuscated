# Artin holomorphy and the sign of an order of vanishing

An integer combination of induced characters leads to a product of entire functions with **possibly negative exponents**.
To extend that product holomorphically, the proof needs a nonnegative total order of vanishing at every point.
The difficult case is the critical line. There the proof turns the order into a pairing with a character and argues that the pairing is nonnegative.

This guide follows the Alpöge–Anonymous–Claude `project-zeros` source. The [reading edition entry](../EntryPoints/project-zeros/ArtinHolomorphy.lean#L12-L14) names the imported theorem `holomorphyProof`.
The guide traces the argument in the archive without a fresh Lean build or independent verification of the estimates.

## The precise target

In [`Statements.ArtinHolomorphy 42–58`](../Edition/Statements/ArtinHolomorphy.lean#L42-L58), $L/K$ is Galois and $\rho$ is a finite-dimensional complex representation of $\operatorname{Gal}(L/K)$.
The space is nonzero, every stable submodule is zero or the whole space, and some group element acts nontrivially.

1. For each finite prime $v$ of $K$ there exists a valid Euler factor $P_v$.
2. For **every** family of valid factors there is an entire $f$ such that, for $\Re s>1$,

$$
\prod_v P_v((Nv)^{-s})^{-1}=f(s).
$$

`HasProd` asserts convergence to this value. The statement does not require the Euler product to converge on the rest of the plane.

The source entry [`Statements.ArtinHolomorphyProved 1–4`](../Edition/Statements/ArtinHolomorphyProved.lean#L6-L9) uses `w920300.v556251.w562178` directly.
[`P.M58662 25–38`](../Edition/P/Zeta/A/ArtinLFunctionStatements.lean#L31-L44) and [`P.M58662 52–61`](../Edition/P/Zeta/A/ArtinLFunctionStatements.lean#L58-L67) spell out the matching internal definitions.
The route through [`P.M13623 13–14`](../Edition/P/Zeta/C/ClosedArtinHolomorphy.lean#L19-L20), [`P.M86128 18–19`](../Edition/P/Zeta/C/ConditionalArtinHolomorphy.lean#L23-L24) and [`P.M18124 25–29`](../Edition/P/Zeta/C/ClassicalZeroFreeImplications.lean#L38-L42) reaches `w831666` in [`P.M20676 64–87`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L70-L93).

### What irreducibility buys

The stronger intermediate theorem `w619974`, of type `w934547` ([`P.M62342 30–38`](../Edition/P/Zeta/A/ArtinRiemannHypothesisStatements.lean#L36-L44)), treats any finite-dimensional $\rho$ and a given valid family.
It gives an entire $f$ whose zeros in $\Re s>0$ lie on $\Re s=1/2$ and whose Euler product formula has value $f(s)/(s-1)^m$, with $m=\dim V^{\operatorname{Gal}(L/K)}$.
[`P.M20676 72–87`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L78-L93) observes that the invariant subspace is stable. If it were everything then all elements would act trivially.
Irreducibility therefore gives $m=0$. The public theorem keeps the entire continuation and discards the extra zero-location conclusion.

## Local factors, including the ramified ones

[`Statements.ArtinHolomorphy 27–40`](../Edition/Statements/ArtinHolomorphy.lean#L27-L40) chooses a prime $Q$ over $v$ and an arithmetic Frobenius lift $\sigma$ acting as $x\mapsto x^{Nv}$ modulo $Q$.
The operator $A$ acts by $\rho(\sigma)$ on $V^{I_Q}$, the subspace fixed by inertia, and $P_v(z)=\det(1-zA)$.
This local invariant space can differ from the global invariant space determining $m$.

* `w499763` ([`P.M30947 16–18`](../Edition/P/Zeta/L/LocalFactorExistence.lean#L21-L23) and [`P.M30947 34–72`](../Edition/P/Zeta/L/LocalFactorExistence.lean#L39-L77)) obtains $Q$ by integrality and chooses a lift stabilizing $Q$. Conjugation by $\sigma^{-1}$ preserves inertia, so $A$ restricts to the required space.
* For $j\ge1$, [`P.M82919 23–39`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L29-L45) defines a character average over **pairs** consisting of a prime above $v$ and an automorphism acting modulo that prime by the $(Nv)^j$ power map. Denote the average of $\chi$ by $b_{v,j}(\chi)$.
* `w236791` ([`P.M43301 161–166`](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L167-L172)) identifies $b_{v,j}(\chi_\rho)$ with $\operatorname{tr}(A^j)$ for each valid choice. This handles the dependence on the chosen lift.
* [`P.M81545 41–76`](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L47-L82) uses $A^{\operatorname{ord}(\sigma)}=1$ and the trace expansion of the inverse determinant for $|z|<1$ ([`P.M41335 32–43`](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L38-L49)). It assembles the local expansions into `w434123`.

Write $\mathcal L$ for `w258296`. On $\Re s>1$ this gives

$$
\mathcal L(\chi,s)=\sum_v\sum_{j\ge1}b_{v,j}(\chi)\frac{(Nv)^{-js}}j,\qquad
\prod_v P_v((Nv)^{-s})^{-1}=\exp\mathcal L(\chi_\rho,s).
$$

### Proof trace: a Frobenius lift becomes the Euler product

This subsection follows four `project-zeros` modules in order: `P.M30947`
constructs one valid local factor, `P.M43301` shows that the pair average does
not depend on the construction, `P.M41335` exponentiates the trace series for a
single finite-order operator, and `P.M81545` assembles those local identities
into the Euler product on $\Re s>1$. Definitions such as the Euler-factor
predicate and the pair average are imported from `P.M82919`; the theorems below
are proved in the modules named.

[Local factor existence](../Edition/P/Zeta/L/LocalFactorExistence.lean#L21-L23)
(`P.M30947 16–18`, `w499763`) proves that, for $\rho$ a finite-dimensional
complex representation of $\operatorname{Gal}(L/K)$ with $L/K$ Galois and a
finite prime $v$ of $K$, some $P$ satisfies the Euler-factor predicate
`w969198`. The proof first establishes invariance of $\mathcal O_L$ over
$\mathcal O_K$, then obtains a prime $Q$ of $\mathcal O_L$ lying over $v$ by
`Ideal.exists_ideal_over_maximal_of_isIntegral`; $Q\ne\bot$ and finiteness of
$\mathcal O_L/Q$ are recorded before an arithmetic Frobenius lift is chosen
([the prime above $v$](../Edition/P/Zeta/L/LocalFactorExistence.lean#L41-L53),
`P.M30947 36–48`). Next, `IsArithFrobAt.exists_of_isInvariant` supplies
$\sigma\in\operatorname{Gal}(L/K)$ acting modulo $Q$ as the $(Nv)$-power map,
and `hσ.mem_stabilizer` gives $\sigma\bullet Q=Q$
([the stabilized lift](../Edition/P/Zeta/L/LocalFactorExistence.lean#L53-L59),
`P.M30947 48–54`).

Stabilization is what makes the restriction possible. For
$g\in I_Q$ and $y\in\mathcal O_L$, the proof uses
$g\bullet(\sigma\bullet y)-\sigma\bullet y\in\sigma\bullet Q=Q$ and rewrites
membership in the pointwise-smul ideal to obtain
$\sigma^{-1}g\sigma\in I_Q$
([conjugation preserves inertia](../Edition/P/Zeta/L/LocalFactorExistence.lean#L60-L66),
`P.M30947 55–61`). If $x\in V^{I_Q}$ then
$\rho(\sigma^{-1}g\sigma)x=x$, and the group identity
$g\sigma=\sigma(\sigma^{-1}g\sigma)$ gives
$\rho(g)(\rho(\sigma)x)=\rho(\sigma)x$; hence $\rho(\sigma)$ restricts to
$A$ on $V^{I_Q}$, and $P(z)=\det(1-zA)$ is returned, with the two predicate
components closed by `rfl`
([the restricted operator](../Edition/P/Zeta/L/LocalFactorExistence.lean#L67-L77),
`P.M30947 62–72`).

The independence of the lift is proved in `P.M43301`. For a Frobenius lift
$\sigma$ at $Q$, [power congruences are inertia cosets](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L58-L77)
(`P.M43301 52–71`, `w422467`): $g$ acts modulo $Q$ as the $(Nv)^j$ power iff
$g(\sigma^j)^{-1}\in I_Q$, where the forward direction subtracts the congruence
for $\sigma^j$ (`w714757`, proved by induction in the same module) from the
congruence for $g$. The trace is conjugation-invariant
([`representationTrace_conj`](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L88-L94),
`w982732`, `P.M43301 82–88`). For one fixed valid $(Q,\sigma,A)$,
[the congruence-set sum](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L96-L104)
(`P.M43301 90–98`, `w444526`) is the sum over $h\in I_Q$ of
$\chi_\rho(h\sigma^j)$. Writing $S=\sum_{h\in I_Q}\rho(h)$, the proof shows
$S$ maps $V$ into $V^{I_Q}$ and acts as $|I_Q|$ times the identity there
([the inertia projector](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L129-L142),
`P.M43301 123–136`); cyclicity of trace then collapses the sum to
$|I_Q|\operatorname{tr}(A^j)$
([the trace collapse](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L143-L165),
`P.M43301 137–159`).

Now let $(Q',g)$ range over all pairs in the average $b_{v,j}(\chi_\rho)$.
Galois transitivity gives $\tau$ with $\tau\bullet Q=Q'$
([transitivity at $v$](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L174-L193),
`P.M43301 168–187`), and conjugation
$g\mapsto\tau^{-1}g\tau$ identifies the congruence set at $Q'$ with that at
$Q$ while preserving $\chi_\rho$ and cardinality
([uniform fibers by conjugation](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L208-L224),
`P.M43301 202–218`). Thus every nonempty fiber has the same sum
$n\operatorname{tr}(A^j)$ and the same cardinality $n$, so the uniform-fiber
lemma (`w908842`, `P.M43301 14–27`) yields
$b_{v,j}(\chi_\rho)=\operatorname{tr}(A^j)$ for $j\ge1$ and for every valid
choice: this is `w236791`
([the average identity](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L167-L172),
`P.M43301 161–166`). Note the hypothesis is $1\le j$; the $j=0$ term is not
part of the logarithmic series.

For a single operator of finite order, `P.M41335` proves the power-series
identity. If $A^n=1$ with $n\ge1$ and $|z|<1$, there is $w$ with
$\sum_{j\ge0}\operatorname{tr}(A^{j+1})z^{j+1}/(j+1)=w$ (as a `HasSum`) and
$\exp w=(\det(1-zA))^{-1}$
([the trace-log identity](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L38-L41),
`P.M41335 32–35`, `w377328`). The polynomial $X^n-1$ is separable, hence $A$ is
semisimple
([semisimplicity](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L44-L48),
`P.M41335 38–42`); on an eigenbasis every eigenvalue $d_i$ satisfies
$|d_i|=1$, so $|zd_i|<1$, $1-zd_i\ne0$,
$\operatorname{tr}(A^k)=\sum_i d_i^k$, and
$\det(1-zA)=\prod_i(1-zd_i)$
([eigenvalues, traces, determinant](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L66-L83),
`P.M41335 60–77`). Mathlib's Taylor series for $-\log(1-\cdot)$ and
$\exp(-\log t)=t^{-1}$ for $t\ne0$ finish the analytic identity
([logarithm to determinant](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L84-L93),
`P.M41335 78–87`).

The eigenbasis is built from the semisimple decomposition. The eigenspaces
of $A$ span $W$, so a linearly independent set of eigenvectors with the same
span is a basis $b$, and induction on $k$ gives $A^kb_i=d_i^kb_i$
([the eigenbasis](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L48-L65),
`P.M41335 42–59`). In that basis $A^k$ and $1-zA$ have diagonal matrices by
[`toMatrix_eq_diagonal_of_eigenbasis`](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L27-L36) (`w791809`), which turns the trace into
$\sum_i d_i^k$ and the determinant into $\prod_i(1-zd_i)$
([the diagonal matrix](../Edition/P/Zeta/T/TraceLogSeriesInverseDeterminant.lean#L27-L36),
`P.M41335 21–30`). The [note on this identity](../Notes/FiniteOrderTraceLog/README.md)
works the example $A=\operatorname{diag}(1,-1)$.

Finally `P.M81545` applies this at $z=(Nv)^{-s}$, where $\Re s>1$ gives
$|z|<1$ because $Nv\ge2$
([norm powers in the disc](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L34-L41),
`P.M81545 28–35`). Its theorem `w434123` assumes a valid family $P_v$ for all
$v$ and proves
$\prod_v P_v((Nv)^{-s})^{-1}=\exp\mathcal L(\chi_\rho,s)$ as a `HasProd`
([the assembled product](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L47-L53),
`P.M81545 41–47`). Choosing the data $(Q_v,\sigma_v,A_v)$ for every $v$, the
proof gets $A_v^{\operatorname{ord}\sigma_v}=1$ from
$\rho(\sigma_v^k)$ on inertia invariants
([finite order of $A_v$](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L65-L70),
`P.M81545 59–64`), applies `w377328` with $n=\operatorname{ord}\sigma_v$, and
rewrites each logarithmic term by `w236791` at $j+1$ together with
`Complex.cpow_nat_mul`
([local term identification](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L71-L79),
`P.M81545 65–73`). What remains outside this module is the imported
summability of the log terms and the product-of-exponentials lemma used in
the last two lines
([assembly](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L80-L82),
`P.M81545 74–76`); the local exponentiation itself is proved above.

### Proof trace: two inertia lemmas for a tower (`P.M67636`, `P.M42707`)

The comparison of pair averages between a Galois extension $L/K$ and a larger Galois extension $M/K$ uses two lemmas about inertia groups.
Both are applied where a pair is lifted from $L$ to $M$ ([the application](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L55), `P.M37317 49`) and where the lifts of two pairs are compared ([the first use](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L32), `P.M15587 25`; [the second use](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L36), `P.M15587 29`).

**A congruence forces $gQ=Q$.**
`P.M67636` works with a commutative ring $S$, a finite group $G$ acting on $S$ by ring automorphisms, and a prime ideal $Q$ of $S$ ([the setting](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L18), `P.M67636 12`).
Suppose $g(y)-y^n\in Q$ for all $y\in S$.
[`smul_ideal_eq_of_frob_congr`](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L22-L34) (`w048723`) concludes that $gQ=Q$ ([statement](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L22-L23), `P.M67636 16–17`).
First $n\ne0$: for $n=0$ and $y=0$ the hypothesis gives $-1\in Q$, which a prime ideal excludes ([the exponent](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L24-L28), `P.M67636 18–22`).
For a finite group it is enough to show $gQ\subseteq Q$ ([the reduction](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L29), `P.M67636 23`).
Let $x\in gQ$, so $g^{-1}x\in Q$, and then $(g^{-1}x)^n\in Q$ because $n\ge1$ ([the power](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L30-L32), `P.M67636 24–26`).
The hypothesis at $y=g^{-1}x$ gives $x-(g^{-1}x)^n\in Q$, and adding the two gives $x\in Q$ ([the sum](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L33-L34), `P.M67636 27–28`).

**The solutions form a coset.**
Let $g_0$ satisfy the congruence $g_0(y)-y^n\in Q$ for all $y$.
`frob_congr_iff_inv_mul_mem_inertia` (`w216536`) states that $g$ satisfies the same congruence exactly when $g_0^{-1}g$ lies in the inertia group of $Q$ ([statement](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L36-L38), `P.M67636 30–32`).
By the first lemma, $g_0$ and $g_0^{-1}$ map $Q$ into itself ([the two stability facts](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L39-L44), `P.M67636 33–38`).
Membership in the inertia group means $g_0^{-1}g(y)-y\in Q$ for all $y$ ([the unfolding](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L45), `P.M67636 39`).
If $g$ satisfies the congruence, subtracting the congruence for $g_0$ gives $g(y)-g_0(y)\in Q$, and applying $g_0^{-1}$ gives $g_0^{-1}g(y)-y\in Q$ ([the forward direction](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L46-L49), `P.M67636 40–43`).
Conversely, applying $g_0$ to $g_0^{-1}g(y)-y\in Q$ gives $g(y)-g_0(y)\in Q$, and adding the congruence for $g_0$ gives the congruence for $g$ ([the converse](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L50-L52), `P.M67636 44–46`).
[`P.M43301 52–71`](../Edition/P/Zeta/F/FrobeniusAverageAsInertiaTrace.lean#L58-L77), cited above, proves the right-coset form of this statement for a Frobenius lift in a number field.

**The kernel of restriction.**
Now let $K\subset L\subset M$ be number fields with $L/K$ and $M/K$ Galois, and let $N$ be the kernel of the restriction map $\operatorname{Gal}(M/K)\to\operatorname{Gal}(L/K)$ ([the restriction map](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L22-L24), `P.M45387 16–18`).
[`isInvariant_ker_restrictNormal`](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L20-L42) (`w928891`) states that every element of $\mathcal O_M$ fixed by $N$ comes from $\mathcal O_L$ ([statement](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L20-L21), `P.M42707 14–15`).
Let $b\in\mathcal O_M$ be fixed by $N$.
Every $\sigma\in\operatorname{Gal}(M/L)$, viewed as an automorphism over $K$, restricts to the identity of $L$, so it lies in $N$ ([the membership](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L26-L31), `P.M42707 20–25`).
Hence $b$ is fixed by $\operatorname{Gal}(M/L)$ ([the fixed field](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L24-L33), `P.M42707 18–27`).
Since $M/L$ is Galois, the fixed field is $L$, so $b$ is the image of some $k\in L$ ([the Galois property](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L22), `P.M42707 16`; [the element $k$](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L34-L36), `P.M42707 28–30`).
The element $k$ is integral over $\mathbb Z$ because $b$ is, so $k\in\mathcal O_L$ ([integrality](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L37-L42), `P.M42707 31–36`).

**Inertia restricts onto inertia.**
Let $Q$ be a prime of $\mathcal O_M$ and $P=Q\cap\mathcal O_L$.
`exists_inertia_lift_restrictNormal` (`w099669`) states that every element of the inertia group of $P$ in $\operatorname{Gal}(L/K)$ is the restriction of an element of the inertia group of $Q$ in $\operatorname{Gal}(M/K)$ ([statement](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L44-L46), `P.M42707 38–40`).
The restriction map is surjective ([surjectivity](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L49-L50), `P.M42707 43–44`).
It is compatible with the two actions: for $y\in\mathcal O_L$ the image of $g|_L(y)$ in $\mathcal O_M$ is $g(y)$ ([`algebraMap_restrictNormal_smul2`](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L26-L30), `P.M45387 20–24`).
With these two facts and the previous lemma, the library lemma `Ideal.map_inertia_of_surjective` identifies the image of the inertia group of $Q$ with the inertia group of $P$ ([its application](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L51-L53), `P.M42707 45–47`).
The proof rewrites the hypothesis with that equality and reads off a preimage ([the preimage](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L54-L56), `P.M42707 48–50`).
The library lemma is imported and is not traced here.

### Regrouping the logarithmic weights

A prime $w$ above a rational prime $v$ determines $v$ by contraction.
[The norm formula](../Edition/P/Zeta/I/InducedFrobeniusSeriesOverRationals.lean#L21-L37) gives $N(w)=N(v)^f$ for some $f\ge1$.
To regroup terms, put $a=N(w)$ and $b=N(v)$. Suppose
$a^{j+1}=b^{n+1}$ with $j,n\ge0$. [The change of base](../Edition/P/Zeta/I/InducedFrobeniusSeriesOverRationals.lean#L39-L68)
uses this equality twice.

* The bases are positive integers. For complex $s$ the two powers therefore agree,
  since $a^{-(j+1)s}=(a^{j+1})^{-s}=(b^{n+1})^{-s}=b^{-(n+1)s}$.
* Real logarithms give $(j+1)\log a=(n+1)\log b$. Multiplying $\log b$
  by $(n+1)/(j+1)$ recovers the original weight $\log a$.

For instance, $4^1=2^2$ gives $2\log 2=\log 4$.
This accounts for [the factor multiplying the Frobenius average](../Edition/P/Zeta/I/InducedFrobeniusSeriesOverRationals.lean#L194-L206)
when the sum is written over rational primes.

### Why the two prime-power sums converge

For $u=\Re s>1$ let $N$ be the order of the Galois group. The [bound on each Frobenius share](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L18-L39) and the decay of the powers give the [product majorant](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L75-L115)

$$
2N(\log p)\,p^{-u}\,2^{-j}.
$$

The [first factor is summable over integers $p\ge2$](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L41-L56), and the [second is geometric in $j$](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L58-L71). This justifies summing the unramified terms even before the finite sum over group elements.

The correction for primes dividing the discriminant uses a different estimate. For a finite product $E(s)=\prod_i(1-a_iN_i^{-s})$, with $N_i\ge2$ and $|a_i|\le1$, each $|a_iN_i^{-s}|$ is less than one already for $\Re s>0$. [Differentiating and expanding the denominator](../Edition/P/Zeta/F/FiniteEulerProductAnalyticProperties.lean#L89-L143) gives

$$
\frac{E'(s)}{E(s)}=\sum_i\sum_{k\ge1}a_i^k(\log N_i)N_i^{-ks}.
$$

The sign is positive because the factors in $E$ are $1-a_iN_i^{-s}$. The [ramified correction](../Edition/P/Zeta/R/RamifiedCorrectionForFrobeniusSeries.lean#L72-L104) uses this finite product formula. The [combined identity](../Edition/P/Zeta/R/RamifiedCorrectionForFrobeniusSeries.lean#L128-L146) uses the common region $\Re s>1$.

### Proof trace: the pair average in a larger Galois extension (`P.M40517`)

Let $K\subset L\subset M$ be number fields with $L/K$ and $M/K$ Galois, let $v$ be a prime of $K$, and put $q=Nv$.
For a function $\varphi$ on $\operatorname{Gal}(L/K)$ write $\tilde\varphi(g)=\varphi(g|_L)$ for its inflation to $\operatorname{Gal}(M/K)$.
Write $b^L_{v,j}$ and $b^M_{v,j}$ for the pair averages computed in $L$ and in $M$.
[`averageFrobeniusValue_tower_lift`](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L19-L50) (`w625588`) states that they agree ([statement](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L19-L22), `P.M40517 14–17`):

$$
b^{M}_{v,j}(\tilde\varphi)=b^{L}_{v,j}(\varphi).
$$

The statement carries the hypothesis $j\ge1$, and the proof does not refer to it.
The inflation step for the logarithmic series applies this identity term by term ([its use](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L38), `P.M05175 33`).

**The pairs and the restriction map.**
Let $S_L$ be the set of pairs $(P,h)$, where $P$ is a prime of $\mathcal O_L$ above $v$ and $h\in\operatorname{Gal}(L/K)$ satisfies $h(y)-y^{q^j}\in P$ for all $y\in\mathcal O_L$ ([`frobeniusPrimePairs`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L29-L31), `P.M82919 23–25`).
The average $b^L_{v,j}(\varphi)$ is the sum of $\varphi(h)$ over $S_L$ divided by the number of pairs ([`averageFrobeniusValue`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L33-L34), `P.M82919 27–28`).
Define $S_M$ in the same way.
The restriction map sends $(Q,g)$ to $(Q\cap\mathcal O_L,\ g|_L)$ ([`restrictPair`](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L32-L34), `P.M45387 26–28`).
It maps $S_M$ into $S_L$ ([`restrictPair_mem_frob_pairs`](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L41-L48), `P.M45387 35–42`).
The contraction of $Q$ is prime and lies above $v$.
For $y\in\mathcal O_L$ the image of $g|_L(y)$ in $\mathcal O_M$ is $g(y)$ ([`algebraMap_restrictNormal_smul2`](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L26-L30), `P.M45387 20–24`).
So the congruence for $g$ modulo $Q$ gives the congruence for $g|_L$ modulo $Q\cap\mathcal O_L$.
The fibre of a pair $y$ is the set of $x\in S_M$ that restrict to $y$ ([`frobPairFiber`](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L36-L39), `P.M45387 30–33`).

**The sets are finite.**
$S_L$ lies in the product of the finite set of primes above $v$ and the finite group ([`finite_frobenius_pairs`](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L23-L28), `P.M10758 18–23`).
Each fibre is a subset of $S_M$, so it is finite ([`liftFiber_finite`](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L30-L32), `P.M10758 25–27`).

**Lifting one pair.**
Let $Q$ be a prime of $\mathcal O_M$ above $v$, put $P=Q\cap\mathcal O_L$, and let $h\in\operatorname{Gal}(L/K)$ satisfy the congruence modulo $P$.
[`exists_lift_of_power_congruence`](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L21-L57) (`w687179`) produces $g\in\operatorname{Gal}(M/K)$ with $g|_L=h$ that satisfies the congruence modulo $Q$ ([statement](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L21-L26), `P.M37317 15–20`).
Let $\sigma$ be the arithmetic Frobenius at $Q$ ([its choice](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L30-L31), `P.M37317 24–25`).
It satisfies $\sigma(x)\equiv x^q$ modulo $Q$ ([the congruence for $\sigma$](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L33-L37), `P.M37317 27–31`).
By induction on $k$, $\sigma^k(x)\equiv x^{q^k}$ modulo $Q$ ([the induction](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L38-L45), `P.M37317 32–39`).
So $\sigma^j$ satisfies the congruence modulo $Q$, and $\sigma^j|_L$ satisfies it modulo $P$ ([the two congruences](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L46-L54), `P.M37317 40–48`).
Two elements that satisfy the same congruence modulo a prime differ by an element of its inertia group.
In detail, if $g_0$ satisfies the congruence, then $g$ satisfies it exactly when $g_0^{-1}g$ is in the inertia group ([`frob_congr_iff_inv_mul_mem_inertia`](../Edition/P/Zeta/F/FrobeniusCongruenceAndInertiaCoset.lean#L36-L38), `P.M67636 30–32`).
Hence $(\sigma^j|_L)^{-1}h$ lies in the inertia group of $P$.
Every element of the inertia group of $P$ is the restriction of an element of the inertia group of $Q$ ([`exists_inertia_lift_restrictNormal`](../Edition/P/Zeta/S/SurjectivityOfInertiaRestriction.lean#L44-L46), `P.M42707 38–40`).
Choose $i$ in the inertia group of $Q$ with $i|_L=(\sigma^j|_L)^{-1}h$ ([the choice](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L55), `P.M37317 49`).
Then $g=\sigma^ji$ restricts to $h$, and it satisfies the congruence modulo $Q$ because $\sigma^{-j}g=i$ ([the conclusion](../Edition/P/Zeta/L/LiftingPowerCongruenceElements.lean#L56-L57), `P.M37317 50–51`).

**Every fibre is nonempty.**
Let $(P,h)\in S_L$.
Some prime $Q$ of $\mathcal O_M$ contracts to $P$, and then $Q$ lies above $v$ ([`liftFiber_nonempty`, the prime](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L34-L45), `P.M10758 29–40`).
The lifting lemma gives $g$ with $(Q,g)$ in the fibre of $(P,h)$ ([the lift](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L46-L47), `P.M10758 41–42`).

**Two pairs with the same prime.**
Let $(P,h)$ and $(P,h')$ be in $S_L$.
[`ncard_liftFiber_eq`](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L22-L75) (`w769615`) states that their fibres have the same number of elements ([statement](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L22-L25), `P.M15587 15–18`).
The element $i=h^{-1}h'$ lies in the inertia group of $P$ ([the inertia element](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L29-L32), `P.M15587 22–25`).
For each prime $Q$ of $\mathcal O_M$ that contracts to $P$ choose $\ell(Q)$ in the inertia group of $Q$ with $\ell(Q)|_L=i$ ([the choice](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L33-L44), `P.M15587 26–37`).
The map $(Q,g)\mapsto(Q,g\,\ell(Q))$ sends the fibre of $(P,h)$ into the fibre of $(P,h')$ ([the map](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L45-L56), `P.M15587 38–49`).
The congruence persists because $g^{-1}\,(g\,\ell(Q))=\ell(Q)$ is in the inertia group of $Q$, and the restriction is $hi=h'$.
The map is injective by cancellation ([injectivity](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L57-L61), `P.M15587 50–54`).
It is surjective, since $(Q,g')$ is the image of $(Q,g'\ell(Q)^{-1})$ ([surjectivity](../Edition/P/Zeta/E/EqualLiftFibreCardinalities.lean#L62-L75), `P.M15587 55–68`).

**Conjugate pairs.**
For $\tau\in\operatorname{Gal}(M/K)$ let $c_\tau(Q,g)=(\tau Q,\ \tau g\tau^{-1})$ ([`conjAction4`](../Edition/P/Zeta/C/ConjugationActionOnLiftFibres.lean#L30-L31), `P.M01851 24–25`).
It is a bijection of the set of all pairs, with inverse $c_{\tau^{-1}}$ ([the equivalence](../Edition/P/Zeta/C/ConjugationActionOnLiftFibres.lean#L33-L49), `P.M01851 27–43`).
Write $\bar\tau=\tau|_L$.
If $x$ is in the fibre of $(P,h)$, then $c_\tau(x)$ is in the fibre of $(\bar\tau P,\ \bar\tau h\bar\tau^{-1})$ ([`conjAction_mem_liftFiber`](../Edition/P/Zeta/C/ConjugationActionOnLiftFibres.lean#L51-L77), `P.M01851 45–71`).
The proof checks the three conditions for $c_\tau(x)\in S_M$ and then computes the restriction.
It uses that $\tau$ fixes the image of $\mathcal O_K$ ([`galois_smul_algebraMap_fixed`](../Edition/P/Zeta/C/ConjugationActionOnLiftFibres.lean#L24-L28), `P.M01851 18–22`).
[`ncard_liftFiber_conj`](../Edition/P/Zeta/C/ConjugationActionOnLiftFibres.lean#L82-L105) (`w410927`) states that the two fibres have the same number of elements ([statement and proof](../Edition/P/Zeta/C/ConjugationActionOnLiftFibres.lean#L81-L105), `P.M01851 75–99`).
Its proof applies the previous statement to $\tau^{-1}$ as well.
This shows that the fibre of $(P,h)$ is exactly the preimage under $c_\tau$ of the fibre of $(\bar\tau P,\bar\tau h\bar\tau^{-1})$.

**One count for all fibres.**
`exists_uniform_liftFiber_card` (`w664636`) gives a positive integer $c$ such that the fibre of every pair in $S_L$ has exactly $c$ elements ([statement](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L49-L50), `P.M10758 44–45`).
If $S_L$ is empty, $c=1$ works ([the empty case](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L53-L55), `P.M10758 48–50`).
Otherwise fix $(P_0,h_0)\in S_L$ and let $c$ be the size of its fibre ([the choice](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L56-L57), `P.M10758 51–52`).
It is positive because the fibre is finite and nonempty ([positivity](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L51-L52), `P.M10758 46–47`).
Let $(P,h)\in S_L$.
Both primes lie above $v$, so $P=\gamma P_0$ for some $\gamma\in\operatorname{Gal}(L/K)$, and $\gamma=\bar\tau$ for some $\tau\in\operatorname{Gal}(M/K)$ ([the conjugating element](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L58-L62), `P.M10758 53–57`).
The fibre of $(\gamma P_0,\gamma h_0\gamma^{-1})$ has $c$ elements by the conjugation step ([its use](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L63), `P.M10758 58`).
That pair lies in $S_L$, because its fibre is nonempty and restriction maps $S_M$ into $S_L$ ([membership](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L64-L66), `P.M10758 59–61`).
It has the same prime as $(P,h)$, so the fibre of $(P,h)$ also has $c$ elements ([the last step](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L67), `P.M10758 62`).

**The average.**
The proof takes $c$ from the previous step and records that restriction maps $S_M$ into $S_L$ ([the setup](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L24-L29), `P.M40517 19–24`).
Each fibre has $c$ elements ([the fibre counts](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L30-L37), `P.M40517 25–32`).
Every $(Q,g)$ in the fibre of $(P,h)$ has $\tilde\varphi(g)=\varphi(h)$, so the fibre contributes $c\,\varphi(h)$ to the sum over $S_M$ ([the fibre sums](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L38-L42), `P.M40517 33–37`).
Grouping the sum and the count over $S_M$ by fibres gives ([the regrouping](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L43-L48), `P.M40517 38–43`)

$$
b^M_{v,j}(\tilde\varphi)=\frac{\sum_{(P,h)\in S_L}c\,\varphi(h)}{c\,|S_L|}.
$$

Since $c\ne0$, the factor $c$ cancels ([the cancellation](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L49-L50), `P.M40517 44–45`).

## From a representation to an integer product

[`P.M20676 26–52`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L32-L58) passes to a Galois overfield $M/\mathbb Q$ ([`P.M19830 11–29`](../Edition/P/Zeta/C/CommonGaloisOverfieldOfNumberFields.lean#L16-L34)).
It pulls the representation back to $\operatorname{Gal}(M/K)$ and induces it to $G=\operatorname{Gal}(M/\mathbb Q)$.
[`P.M52468 18–19`](../Edition/P/Zeta/I/InducedRestrictedCharacter.lean#L23-L24) defines the resulting character $\chi$.
[`P.M53769 46–65`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L51-L70) preserves the invariant dimension and [`P.M05175 23–33`](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L28-L38) preserves $\mathcal L$ for $\Re s>1$.

The finite-group input `w246187` ([`P.M58902 21–22`](../Edition/P/Zeta/G/GroupInputBundle.lean#L26-L27)) packages the results in [`P.M41277 20–74`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L26-L80).
Brauer induction supplies subgroups $H_i$, one-dimensional characters $\psi_i$ and integers $n_i$ such that

$$
\chi=\sum_i n_i\chi_i,\qquad \chi_i=\operatorname{Ind}_{H_i}^G\psi_i.
$$

Let $e_i=1$ for the trivial $\psi_i$ and $0$ otherwise ([`P.M51632 19–20`](../Edition/P/Zeta/T/TrivialCharacterPositivity.lean#L24-L25)).
Averaging characters gives $\sum_i n_i e_i=m$ ([`P.M29129 123–126`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L135-L138)).
`w201118` ([`P.M28332 130–134`](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L135-L139)) gives entire $F_i$ agreeing with $(s-1)^{e_i}\exp\mathcal L(\chi_i,s)$ on $\Re s>1$.
Its inputs include continuation of ideal-character series and a correspondence matching local and real-place data ([`P.M79029 46–53`](../Edition/P/Zeta/H/HeckeCharacterLFunctions.lean#L52-L59), [`P.M84816 14–22`](../Edition/P/Zeta/G/GaloisCharacterHeckeRealization.lean#L19-L27), [`P.M73338 36–44`](../Edition/P/Analytic/Z/ZetaCharacterCompatibility.lean#L41-L49)).

The proof of `w201118` is [`exists_entire_induced_euler`](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L135-L139) (`P.M28332 130–134`).
It takes two packages as hypotheses.
The first, `hH`, is analytic continuation for Hecke $L$-functions.
The second, `hR`, matches a Galois character to a Hecke character.
Neither package is proved in this module.
The conclusion also carries a polynomial growth bound for $\Re s\ge-1/2$.

First the subgroup is turned into a field.
A private helper ([lines 21–35](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L21-L35)) takes the fixed field of $H$ inside $M$.
Galois correspondence says $H$ is the fixing subgroup of that field.
The character $\psi$ is then read as a character of $\operatorname{Gal}(M/K)$, where $K$ is the fixed field.
The package `hR` supplies a Hecke character $c$ of $K$ matching it at finite primes.
Induction of the logarithmic series, followed by the Hecke series identity, gives $\exp\mathcal L(\operatorname{Ind}\psi,s)=c.L(s)$ for $\Re s>1$ ([the identification](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L141-L160)).
The package `hH` then supplies a completed function $\xi$, an entire $f$ with $f(s)=(s-1)c.L(s)$ for $\Re s>1$, and the growth bound (same link, last line).

If $\psi$ is trivial, the proof takes $F=f$.
Then $e_i=1$, and the factor $(s-1)$ in $f$ is exactly the required one ([the trivial case](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L161-L163)).
If $\psi$ is not trivial, $c$ cannot be principal.
A principal $c$ would force the transported character, and then $\psi$ itself, to be trivial ([the nonprincipal step](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L164-L172)).
For nonprincipal $c$, the completed function satisfies $\xi(1)=0$.
A private helper ([lines 37–89](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L37-L89)) divides $\xi$ by $s$ and by its gamma factor.
The quotient is analytic for $\Re s>0$ and agrees with $f$ for $\Re s>1$, so it agrees with $f$ at $s=1$ as well.
Hence $f(1)=0$.
A second private helper ([lines 91–131](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L91-L131)) then takes $F$ to be the slope function `dslope f 1`.
It is entire, equals $f(s)/(s-1)=c.L(s)$ for $\Re s>1$, and keeps a polynomial bound.
Near $s=1$ the bound comes from compactness of the closed unit disc.
Away from $s=1$ it comes from $\|f(s)/(s-1)\|\le\|f(s)\|$.
Here $e_i=0$, so no $(s-1)$ factor is needed ([the nontrivial case](../Edition/P/Zeta/I/InducedEulerContinuation.lean#L173-L175)).

`w763718` ([`P.M29129 65–71`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L77-L83)) now gives $\prod_i F_i(s)^{n_i}=(s-1)^m\exp\mathcal L(\chi,s)$ in this half-plane.
The central task of `w991658` (`P.M29129 87–104`) is to show that

$$
N(z)=\sum_i n_i\operatorname{ord}_z(F_i)\ge0
$$

for **every** complex $z$. The factors are nonzero on $\Re s>1$, so none vanishes identically.

### Proof trace: the passage to $\operatorname{Gal}(M/\mathbb Q)$

This subsection follows the first paragraph of this section through the source.
It covers the maps between the Galois groups, the definition of $\chi$, a representation whose character is $\chi$, and the equality of the two logarithmic series.
Write $H\le G$ for the subgroup of automorphisms of $M$ that fix every element of $K$ ([`fixingSubgroup3`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L47-L57), `P.M82919 41–51`).

**The maps.**
An element of $H$ fixes $K$, so it is also an element of $\operatorname{Gal}(M/K)$ ([`toRelativeGal` and `toRelativeGalHom`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L59-L65), `P.M82919 53–59`).
Restricting it to $L$ gives a homomorphism $r\colon H\to\operatorname{Gal}(L/K)$ ([`restrictGaloisHom2`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L22-L24), `P.M53769 17–19`).
The map $H\to\operatorname{Gal}(M/K)$ is onto.
Given $\sigma\in\operatorname{Gal}(M/K)$, the proof takes the same ring automorphism of $M$.
It respects rational numbers, as every ring homomorphism does, and it fixes $K$ because $\sigma$ does ([`to_relative_gal_hom_surjective`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L26-L32), `P.M53769 21–27`).
Restriction from $\operatorname{Gal}(M/K)$ to $\operatorname{Gal}(L/K)$ is onto by Mathlib's `AlgEquiv.restrictNormalHom_surjective`.
So $r$ is onto ([`fixing_restriction_surjective`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L34-L38), `P.M53769 29–33`).

**The function $\chi$.**
The trace of $\rho$ is the function $\chi_\rho$ on $\operatorname{Gal}(L/K)$ ([`representationTrace`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L43-L45), `P.M82919 37–39`).
Composed with restriction it is a function on $\operatorname{Gal}(M/K)$, and [`pullbackClassFunction`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L80-L81) reads that function on $H$ ([definition](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L80-L81), `P.M82919 74–75`).
The result is $h\mapsto\chi_\rho(r(h))$.
A function $f$ on $H$ is induced to $G$ by the averaged sum ([`inducedFunction2`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L26-L27), `P.M41277 20–21`)

$$
(\operatorname{Ind}_H^Gf)(g)=\frac1{|H|}\sum_{x\in G,\ x^{-1}gx\in H}f(x^{-1}gx).
$$

The definition is $\chi=\operatorname{Ind}_H^G(\chi_\rho\circ r)$ ([`inducedRestrictedCharacter`](../Edition/P/Zeta/I/InducedRestrictedCharacter.lean#L23-L24), `P.M52468 18–19`).
So far $\chi$ is only a function on $G$.
The definition does not say that it is the character of a representation.

**A representation with character $\chi$.**
[`exists_induced_rep_same_invariants`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L51-L70) (`w803524`) supplies one ([statement](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L51-L55), `P.M53769 46–50`).
It gives a finite-dimensional representation $\rho'$ of $G$ on a space $W$ with character $\chi$ and with $\dim W^G=\dim V^{\operatorname{Gal}(L/K)}=m$.
Its hypothesis `hI` is the proposition [`inducedRepresentationExists`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L71-L77) ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L71-L77), `P.M41277 65–71`).
That proposition concerns any finite group, any subgroup and any finite-dimensional representation $\tau$ of the subgroup.
It asserts a representation of the group whose character is the induced function of the character of $\tau$ and whose invariant subspace has the same dimension as that of $\tau$.
It is the last of the eight components of the finite-group input ([`characterTheoryInputs`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L79-L80), `P.M41277 73–74`).
This module takes it as a hypothesis.
The proposition is proved in `P.M30687`, which constructs the induced representation on a space of equivariant functions ([`inducedRepresentationExists_holds`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L184-L188), `P.M30687 178–182`).
[`bundled_inputs_hold`](../Edition/P/Zeta/G/GroupInputBundle.lean#L26-L27) (`w246187`) puts that theorem in the eighth place of the bundle ([the bundle](../Edition/P/Zeta/G/GroupInputBundle.lean#L26-L27), `P.M58902 21–22`).
The argument here uses only the conclusion of `P.M30687`.

The proof of `exists_induced_rep_same_invariants` takes $\tau=\rho\circ r$, a representation of $H$ on $V$ ([the restricted representation](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L56), `P.M53769 51`).
The two invariant subspaces are equal ([`hinv`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L57-L65), `P.M53769 52–60`).
A vector fixed by every $\rho(g)$ is fixed by every $\rho(r(x))$.
Conversely, each $g\in\operatorname{Gal}(L/K)$ equals $r(x)$ for some $x\in H$, because $r$ is onto.
Applying `hI` to $G$, $H$ and $\tau$ gives $\rho'$ ([the application](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L66-L67), `P.M53769 61–62`).
Its character is the induced function of $h\mapsto\operatorname{tr}\rho(r(h))$, which is $\chi$ by unfolding the definitions ([the character clause](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L68-L69), `P.M53769 63–64`).
The dimension clause `hdim` and `hinv` give the dimension ([the dimension clause](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L70), `P.M53769 65`).

**How the assembly uses $\rho'$.**
`artinRH_of_inputs` (`w619974`) splits the finite-group input and obtains $M$ and $\rho'$ ([statement and opening steps](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L32-L40), `P.M20676 26–34`).
Brauer induction is applied to $\rho'$, and the character clause rewrites the result as the decomposition of $\chi$ displayed above ([`hχ`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L41-L43), `P.M20676 35–37`).
[`characterPositivity`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L41-L44) gives $\Re\sum_g\theta(g)\operatorname{tr}\rho'(g)\ge0$ for every $\theta$ of positive type ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L41-L44), `P.M41277 35–38`).
The same rewrite makes it a statement about $\chi$ ([`hpos`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L44-L47), `P.M20676 38–41`).
[`characterAverageInvariants`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L61-L64) says that the average of $\operatorname{tr}\rho'$ over $G$ is $\dim W^G$ ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L61-L64), `P.M41277 55–58`).
With the character clause and the dimension clause this becomes ([`hm`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L48-L51), `P.M20676 42–45`)

$$
\frac1{|G|}\sum_{g\in G}\chi(g)=m.
$$

The analysis that follows sees only $\chi$.
This equation is how the invariant dimension of the original $\rho$ becomes the exponent of $(s-1)$.

**The series is unchanged.**
For $\Re s>1$ the Euler product of $\rho$ has the value $\exp\mathcal L(\chi_\rho,s)$, computed in $L/K$ ([`hasProd_inv_euler_factors_eq_exp`](../Edition/P/Zeta/A/ArtinEulerProductIdentity.lean#L47-L52), `P.M81545 41–46`).
[`logL_inflation_compat`](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L28-L38) (`w669657`) states that the series of $\chi$, computed in $M/\mathbb Q$, has the same value ([statement](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L28-L32), `P.M05175 23–27`).
Its proof is two rewrites.

The first is [`series_induction_eq`](../Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean#L87-L180) ([statement](../Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean#L87-L89), `P.M62316 82–84`).
For a function $\varphi$ on $\operatorname{Gal}(M/K)$ and $\Re s>1$, it equates the series of $\operatorname{Ind}_H^G\varphi$ over the primes of $\mathbb Q$ with the series of $\varphi$ over the primes of $K$.
The [Dedekind guide](DedekindConjecture.md#line-anchored-passage-translation-the-regrouping-of-the-local-series) translates its proof.
Applied to $\varphi=\chi_\rho\circ\operatorname{res}$, it turns the right side into a series for $M/K$ ([the first rewrite](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L33-L34), `P.M05175 28–29`).

Both sides are now sums over a prime $v$ of $K$ and an exponent $j\ge1$, with terms $b_{v,j}\,(Nv)^{-js}/j$ ([`artinLogTerm` and `artinLogSeries`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L36-L41), `P.M82919 30–35`).
They differ only in the average $b_{v,j}$.
The left side averages $\chi_\rho$ over pairs in $L$, and the right side averages $\chi_\rho\circ\operatorname{res}$ over pairs in $M$ ([`frobeniusPrimePairs` and `averageFrobeniusValue`](../Edition/P/Zeta/A/ArtinLogSeriesData.lean#L29-L34), `P.M82919 23–28`).
The proof therefore compares the two series term by term ([the reduction to one term](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L35-L37), `P.M05175 30–32`).
The second rewrite is `averageFrobeniusValue_tower_lift` (`w625588`), which says that the two averages are equal for $j\ge1$ ([statement](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L19-L22), `P.M40517 14–17`; [its use](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L38), `P.M05175 33`).
The source indexes the exponent as `vj.2 + 1`, so the hypothesis $1\le j$ holds.

The proof of that lemma sends a pair $(Q,\sigma)$ of $M$ to the pair of $L$ formed by the prime of $L$ under $Q$ and the restriction of $\sigma$ ([`restrictPair`](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L32-L34), `P.M45387 26–28`).
The image is again a pair for the same $v$ and $j$ ([`restrictPair_mem_frob_pairs`](../Edition/P/Zeta/T/TowerRestrictionOfFrobeniusPairs.lean#L41-L48), `P.M45387 35–42`).
An imported lemma gives a positive integer $c$ such that every pair of $L$ has exactly $c$ pairs of $M$ above it ([`exists_uniform_liftFiber_card`](../Edition/P/Zeta/L/LiftFibreFinitenessAndUniformity.lean#L49-L50), `P.M10758 44–45`).
The function $\chi_\rho\circ\operatorname{res}$ is constant on the pairs above a given pair, so grouping by the image multiplies the sum by $c$ ([`hsum`](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L38-L42), `P.M40517 33–37`).
The number of pairs is multiplied by $c$ as well ([`hcard`](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L30-L37), `P.M40517 25–32`).
The quotient is unchanged because $c\ne0$ ([the final computation](../Edition/P/Zeta/F/FrobeniusAverageTowerLift.lean#L43-L50), `P.M40517 38–45`).
This guide does not trace the proof of the uniform count in `P.M10758`.

**Dimension one.**
[`induced_char_eq_of_finrank_one`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L72-L80) (`w962532`) is a shortcut for $\dim V=1$ ([statement and proof](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L72-L80), `P.M53769 67–75`).
On a one-dimensional space the trace of an endomorphism equals its determinant ([`trace_eq_det_of_finrank_one`](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L40-L45), `P.M53769 35–40`).
So $\psi=\det\circ\rho\circ r$ is a homomorphism $H\to\mathbb C^\times$ with $\chi=\operatorname{Ind}_H^G\psi$.
This shortcut enters the [factored statement](../Edition/P/Zeta/A/ArtinRiemannHypothesisStatements.lean#L24-L34)
(`P.M62342 18–28`). For $\Re s>1$ it gives the Euler product as
$f(s)/(g(s)(s-1)^m)$ with $f$ and $g$ entire.
The [quotient lemma](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L209-L219)
(`P.M29129 197–207`) gives $g\equiv1$ when all the coefficients in the induced character sum are nonnegative.
In the [one-dimensional branch](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L60-L67) of `artin_factorization_of_inputs`
(`P.M05175 55–62`), the sum has just one term with coefficient $1$.
This is why `zero_le_one` settles the condition on $g$.
The [other branch](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L68-L75)
uses signed Brauer coefficients and retains the denominator $g$.

**The last step for the entire numerator.**
[`artinRH_of_inputs`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L32-L58)
(`P.M20676 26–52`) uses Brauer induction and positivity in every dimension.
[`exists_entire_factor_zeros_on_half_line`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L99-L207) (`w991658`) concludes $\exp\mathcal L(\chi,s)=f(s)/(s-1)^m$ for $\Re s>1$ with $f$ entire ([statement](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L99-L107), `P.M29129 87–95`).
The assembly passes `hχ`, `hpos` and `hm` to it ([the call](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L55), `P.M20676 49`).
It then starts from the Euler product value $\exp\mathcal L(\chi_\rho,s)$, rewrites it by `logL_inflation_compat`, and rewrites the result by this formula ([the last two lines](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L57-L58), `P.M20676 51–52`).

## Away from the critical line

For a complex conjugation $\tau\in G$ set $a_i=(\chi_i(1)+\chi_i(\tau))/2$ and $b_i=(\chi_i(1)-\chi_i(\tau))/2$.

The element $\tau$ comes from `w772709`, called at `P.M29129:97`.
The result is proved as [`exists_conj_involution`](../Edition/P/Zeta/C/ComplexConjugationInvolution.lean#L18-L25) in `P.M36078`.
The statement gives a complex embedding $\varphi$ of $M$ and an element $\tau\in\operatorname{Gal}(M/\mathbb Q)$.
Through $\varphi$, the element $\tau$ acts as complex conjugation, and $\tau^2=1$.
The proof starts with any complex embedding $\varphi$ of $M$.
It compares $\varphi$ with its conjugate embedding using `ComplexEmbedding.exists_comp_symm_eq_of_comp_eq`.
The two embeddings agree on $\mathbb Q$, so the comparison supplies a Galois element carrying one to the other.
Its inverse is the required $\tau$.
Applying the conjugation property twice returns each element of $M$ to itself, which gives $\tau^2=1$ by extensionality.
[`P.M98843 56–62`](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L62-L68) constructs entire $\Xi_i$ satisfying
$\Xi_i(s)=s^{e_i}\Gamma_{\mathbb R}(s)^{a_i}\Gamma_{\mathbb R}(s+1)^{b_i}F_i(s)$ for $\Re s>0$.

The completed factor comes from `w112399`
([statement](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L62-L68), `P.M98843 56–62`).
The realization input `hR` turns $\psi_i$ into a Hecke character $c$ over the fixed field of $H_i$.
Before `hR` can be applied, $\psi_i$ has to become a character of $\mathrm{Gal}(M/K_i)$, where $K_i$ is the fixed field of $H_i$.
[`fixedFieldGalEquiv`](../Edition/P/Zeta/I/InducedCharacterFromFixedField.lean#L21-L23) (`P.M56011 15–17`) identifies $\mathrm{Gal}(M/K_i)$ with $H_i$ through the Galois correspondence, and [`transportedCharacter`](../Edition/P/Zeta/I/InducedCharacterFromFixedField.lean#L25-L26) (`P.M56011 19–20`) composes $\psi_i$ with that isomorphism.
The subgroup of $\mathrm{Gal}(M/\mathbb Q)$ that fixes $K_i$ is $H_i$ again ([`fixingSubgroup_fixedField_eq`](../Edition/P/Zeta/I/InducedCharacterFromFixedField.lean#L28-L33), `P.M56011 22–27`).
So [`inducedCharacter_eq_inducedFunction_pullback`](../Edition/P/Zeta/I/InducedCharacterFromFixedField.lean#L35-L51) (`P.M56011 29–45`) can compare the two induced functions term by term: both carry the factor $1/\#H_i$, and each $x$ with $x^{-1}gx\in H_i$ contributes the value of $\psi_i$ at $x^{-1}gx$, read once directly and once through the transported character.
This rewrite is the step `hind` ([lines 71–74](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L71-L74)), and it is used again on $\Re s>1$ ([line 81](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L81-L81)), so the place counts and the series identity, both stated over $K_i$, apply to the induced character of $\psi_i$.
A place-count lemma then fixes $a_i$ and $b_i$ from the real and complex place counts of that field and the support of $c$
([exponents](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L70-L78), `P.M98843 64–72`).
On $\Re s>1$, $F_i$ is $(s-1)^{e_i}$ times the Hecke $L$-function of $c$
([identification](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L79-L83), `P.M98843 73–77`).
The archimedean factor of $c$ splits as $\Gamma_{\mathbb R}(s)^{a_i}\Gamma_{\mathbb R}(s+1)^{b_i}$
([gamma factor](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L84-L90), `P.M98843 78–84`).
The continuation input `hH` supplies an entire completed function $\xi$ for $c$.
When $\psi_i$ is trivial, $\Xi_i$ is $\xi$ itself.
Otherwise $\Xi_i$ is $\xi$ divided by $s$ and then by $s-1$, written with `dslope` so the result stays entire
([the entire factor](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L91-L99), `P.M98843 85–93`).
Both sides of the displayed identity are analytic for $\Re s>0$ and agree for $\Re s>1$, so they agree on the larger half-plane
([extension](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L28-L60), `P.M98843 22–54`).
The last calculation splits on whether $\psi_i$ is trivial.
In the nontrivial case $c$ is not principal, and the values of $\xi$ at $0$ and $1$ make the two `dslope` factors collapse to $\xi(s)/(s(s-1))$
([the two cases](../Edition/P/Zeta/C/CompletedInducedFunction.lean#L108-L130), `P.M98843 102–124`).
The inputs `hH` and `hR` are hypotheses here. Their own proofs are not traced in this passage.

Why can the proof use $\Xi_i(z)\ne0$ when $\Re z\ne1/2$?
[`P.M73415 18–49`](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L30-L61) groups all powers of $\psi_i$.
The sum of the corresponding induced characters is induced from the trivial character on the kernel.
The product of their completed functions, with a discriminant factor, matches a completed Dedekind zeta function.
[`P.M73415 92–130`](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L104-L142) extends the identity by analyticity and extracts the desired factor from a nonzero product.
This step uses the completion and right half-plane nonvanishing inputs discussed in the [ERH guide](ERH.md#the-two-inputs-have-different-jobs).

`w074658` ([`P.M02924 88–98`](../Edition/P/Zeta/R/ReciprocalGammaZeroOrders.lean#L93-L103)) converts this into exact orders for $F_i$.
Put $A=\sum_i n_i a_i$ and $B=\sum_i n_i b_i$.

| Point off the critical line | $N(z)$ |
| --- | --- |
| $0$ | $A-m$ |
| Negative even integer | $A$ |
| Negative odd integer | $B$ |
| Any other such point | $0$ |

The correction at zero comes from $s^{e_i}$. [`P.M29129 127–133`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L139-L145) establishes $B\ge0$ and $A\ge m$ using character positivity.
Concretely, $A$ and $B$ are the multiplicities of the $+1$ and $-1$ eigenspaces for $\tau$ on the induced representation, and every globally invariant vector lies in the first.
[`P.M29129 148–177`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L160-L189) carries out the sign calculation.

### Proof trace: orders off the critical line

**1. Nonvanishing of $\Xi_i$ (`P.M73415`).** The theorem `w685711`
([statement](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L30-L37), `P.M73415 18–25`) is conditional in an essential
way: its hypotheses include the analytic-continuation and realization packages `hH`/`hR`, the Dedekind completion package
`w512847`, the right-half-plane estimate `w051453`, and the induced-power-sum identity `w572634`. None of these is proved in
`P.M73415`; what is proved there is the deduction of $\Xi(s)\ne0$ for $\Re s\ne1/2$ from them. Inside the proof,
$\psi^{\mathrm{card}\,H}=1$, hence $n=\operatorname{ord}\psi>0$ ([finite
order](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L40-L44), `P.M73415 28–32`). For every $j$, the imported
`w201118` supplies an entire $F_j$ for $\psi^j$ and the imported `w112399` supplies its completed factor $\Xi_j$ with gamma
exponents $a_j,b_j$ ([all powers at once](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L45-L48), `P.M73415 33–36`).
The field $M'$, the Dedekind Euler formula, and the place counts come from the imported realization lemma, the completion
package at $M'$, and finally the off-line nonvanishing `hnz`, whose input is exactly the ERH-guide right-half-plane estimate
passed in as `w051453` ([realization and nonvanishing inputs](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L49-L52),
`P.M73415 37–40`); this is where the completion/nonvanishing hypotheses enter, and they are not discharged in this module.

The grouping over the cycle is then checked explicitly. By the assumed power sum (not a proof in this file),
$\sum_{j<n}\operatorname{Ind}\psi^j= \operatorname{Ind}_{\ker\psi}1$ ([the character
sum](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L53-L55), `P.M73415 41–43`). Only $j=0$ is trivial, by
`pow_ne_one_of_lt_orderOf`, so $\sum_{j<n}e^{(j)}=1$ ([the trivial-index
sum](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L56-L61), `P.M73415 44–49`). Casting the imported $a_j,b_j$
identities to $\mathbb C$ and using the character sum gives $\sum a_j=r_1(M')+r_2(M')$ and $\sum b_j=r_2(M')$ ([place-count
sums](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L62-L72), `P.M73415 50–60`). Hence, for $\Re z>1$,
logarithmic-series linearity turns $\prod_{j<n}\Xi_j(z)$ into $z(z-1)\Gamma_{\mathbb R}(z)^{r_1}\Gamma_{\mathbb C}(z)^{r_2}
\zeta_{M'}(z)$, using $\Gamma_{\mathbb R}(z)\Gamma_{\mathbb R}(z+1)$ recombination ([the product
identity](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L73-L92), `P.M73415 61–80`). Multiplying by the discriminant
factor $\exp(\log|\operatorname{disc}M'|\cdot z/2)$ — legitimate since the discriminant is nonzero — and extending by
analyticity from $z=2$ identifies the product with the completed Dedekind zeta function supplied by the completion package
([discriminant factor and analytic continuation](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L93-L116),
`P.M73415 81–104`). If the product vanished at $s$ with $\Re s\ne1/2$, the completed zeta would too, contradicting `hnz`; the index
$r\equiv1\pmod n$ lies in the range, satisfies $\psi^r=\psi$ even when $n=1$, has $a_r=a$, $b_r=b$, and analyticity
identifies $\Xi$ with that factor, so $\Xi(s)\ne0$ ([extracting the $\psi$
factor](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L117-L142), `P.M73415 105–130`).

**2. Exact orders of $F_i$ (`P.M02924`).** The theorem `w074658` ([statement and
formula](../Edition/P/Zeta/R/ReciprocalGammaZeroOrders.lean#L93-L99), `P.M02924 88–94`) is proved in this module: assuming
$\Xi$ entire, $F$ entire and nonzero for $\Re s>1$, $\Xi(s)=s^e\Gamma_{\mathbb R}(s)^a \Gamma_{\mathbb R}(s+1)^bF(s)$ for
$\Re s>0$, and $\Xi(z)\ne0$, it concludes $\operatorname{ord}_zF$ is the $a$-indicator of nonpositive even integers plus the
$b$-indicator of negative odd integers minus the $e$-indicator of $0$. The reciprocal-gamma helpers proved just above give
order $1$ exactly at the shifted nonpositive even points and order $0$ elsewhere ([reciprocal gamma
orders](../Edition/P/Zeta/R/ReciprocalGammaZeroOrders.lean#L47-L84), `P.M02924 42–79`). The proof multiplies $\Xi$ by inverse
gamma powers, identifies the result with $s^eF(s)$ by analyticity at $1$ (the gamma factors are nonzero for positive real
part), and adds orders ([the order equation](../Edition/P/Zeta/R/ReciprocalGammaZeroOrders.lean#L103-L119),
`P.M02924 98–114`). The three local orders are then: $\Xi$ has order $0$ at $z$; $(\Gamma_{\mathbb R})^{-1}$ contributes $1$ exactly at
nonpositive even $z$ and $(\Gamma_{\mathbb R}(\cdot+1))^{-1}$ exactly at negative odd $z$. The factor $s^e$ contributes $e$ exactly at $0$.
Finiteness of $\operatorname{ord}_zF$ follows because a top order would contradict the `WithTop` order equation, and
cast/`omega` arithmetic gives the formula ([order additivity](../Edition/P/Zeta/R/ReciprocalGammaZeroOrders.lean#L120-L151),
`P.M02924 115–146`). In particular, at $z=0$ (the even case $n=0$) the order is $a-e$. At a negative even integer
the order is $a$, and at a negative odd integer it is $b$. At every other point with $\Xi(z)\ne0$ it is $0$.

**3. The signs $B\ge0$, $A\ge m$, and $N(z)\ge0$ ([`P.M29129 123–177`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L135-L189)).** This is a calculation inside the proof of `w991658`,
not a standalone theorem. Averaging $\chi$ against the trivial character gives $\sum_i n_ie_i=m$, where
$e_i=\mathtt{w684373}(\psi_i)$ ([the average](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L135-L138),
`P.M29129 123–126`), using `w210161`, proved earlier in the same module
([`average_induced_combination`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L43-L54), `P.M29129 31–42`). The half-sums are converted
by `w935115` (also proved there) to $(\sum n_ia_i:\mathbb C)=(\chi(1)+\chi(\tau))/2$ and $(\sum n_ib_i:\mathbb
C)=(\chi(1)-\chi(\tau))/2$ ([the half-sum lemma](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L56-L65),
`P.M29129 44–53`). The two real inequalities behind the signs are *called*, not proved in `P.M29129`: `w961033` applied to the
positivity-compatible $\chi$ (`hpos`) and $\tau^2=1$ gives $0\le\Re((\chi(1)-\chi(\tau))/2)$ and
$0\le\Re((\chi(1)+\chi(\tau))/2-|G|^{-1}\sum_g\chi(g))$; that lemma is proved in its own `project-zeros` module
([`positivity_half_trace_bounds`](../Edition/P/Zeta/P/PositiveTypeTestFunctions.lean#L84-L86), `P.M14354 78–80`). No eigenspace is constructed in
`P.M29129`; the $\pm1$-eigenspace reading is the representation-theoretic gloss of these two half-trace quantities.

The proof of [`positivity_half_trace_bounds`](../Edition/P/Zeta/P/PositiveTypeTestFunctions.lean#L84-L103) (`w961033`) is short and uses only positivity. A class function
is positivity-compatible when it pairs with every positive-type test
function to a complex number with nonnegative real part. The lemma feeds
it two test functions. The first is $\delta_1-\delta_\tau$. It is of
positive type because its pairing with any $\varphi$ has real part half
the sum $\sum_t|\varphi(\tau t)-\varphi(t)|^2$, after the shift
$t\mapsto\tau t$ identifies the two squared-norm sums
([the difference test function](../Edition/P/Zeta/P/PositiveTypeTestFunctions.lean#L47-L57),
`P.M14354 41–51`). The second is
$\delta_1+\delta_\tau-(2/|G|)$, with the constant term read as a constant
function. It is of positive type by Cauchy-Schwarz applied to
$t\mapsto\varphi(\tau t)+\varphi(t)$, whose sum is $2\sum_t\varphi(t)$.
The resulting bound is exactly what the constant term subtracts
([the sum test function](../Edition/P/Zeta/P/PositiveTypeTestFunctions.lean#L59-L82),
`P.M14354 53–76`). Pairing $\chi$ with the two test functions gives
$\chi(1)-\chi(\tau)$ and $\chi(1)+\chi(\tau)-(2/|G|)\sum_g\chi(g)$.
Taking the real parts and halving gives the two stated inequalities
([the two pairings](../Edition/P/Zeta/P/PositiveTypeTestFunctions.lean#L84-L103),
`P.M14354 78–97`). The hypothesis $\tau^2=1$ is not used in this proof. Since
$m=|G|^{-1}\sum_g\chi(g)$, the cast lemma `w113187` ([`P.M29129 24–29`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L36-L41)) turns them into the integer inequalities $B:=\sum
n_ib_i\ge0$ and $A-m:=\sum n_ia_i-m\ge0$ ([the sign bounds](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L139-L145),
`P.M29129 127–133`). Off the line, applying step 2 to each $F_i$ and collecting by indicators gives
$N(z)=I_{\mathrm{even}}(z)A+I_{\mathrm{odd}}(z)B-I_0(z)m$ ([indicator
form](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L160-L169), `P.M29129 148–157`), which is a sum of nonnegative
terms $I_{\mathrm{even}}(A-m)+I_{\mathrm{odd}}B+(I_{\mathrm{even}}-I_0)m$ because $I_0\le I_{\mathrm{even}}$ (as
$0=-2\cdot0$) and $m\ge0$; `nlinarith` closes it ([nonnegativity off the
line](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L171-L189), `P.M29129 159–177`). In particular $A\ge m$ is
exactly what absorbs the $s^{e_i}$ correction at $0$.

## On the critical line

Set $z_\gamma=1/2+i\gamma$.
[`P.M98670 16–39`](../Edition/P/Zeta/F/FrobeniusLogDerivativeData.lean#L22-L45) packages a finite family of entire functions $D_k$ and coefficients $c_{\sigma k}$ with a prime-power identity for their logarithmic derivatives.
[`P.M78042 188–198`](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L194-L204) begins the construction of this data.
Both weight inputs are definitions in `P.M29208`. The share `w761053` (reading name [`frobeniusShare`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndKernelPrimeSums.lean#L56-L61), `P.M29208 50–55`) is zero unless $p$ is prime and does not divide the discriminant. For such a prime it is the fraction of prime ideals above $p$ at which the given automorphism is an arithmetic Frobenius.

The normalization hypothesis `w883580.w909312` (reading name [`isShareSystem`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndKernelPrimeSums.lean#L24-L26), `P.M29208 18–20`) requires three things of a weight family. For each natural number $p$, the shares are nonnegative and sum to at most $1$. At all but finitely many primes this sum must equal $1$. The proof that the Frobenius share meets these clauses is [`frobeniusShare_isShare`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L26-L40) (`P.M48539`).
Nonnegativity is by cases on the defining condition: the share is a ratio of two counts, or it is $0$ ([lines 28–29](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L28-L29)).
For a prime $p$ not dividing the discriminant, the shares sum to $1$ ([`sum_frobeniusShare_eq_one`](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L19-L24)).
The proof puts the shares over their common denominator, the number of prime ideals above $p$.
Each prime ideal contributes to exactly one numerator, so the numerators add up to the denominator (`card_primes_over_eq_sum_frob_counts`).
The denominator is nonzero (`card_primes_over_ne_zero`), so the ratio is $1$.
At every other $p$ each share is $0$, so the sum is $0\le1$ ([lines 30–33](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L30-L33)).
The exceptional primes, where the sum is not $1$, therefore divide the discriminant.
They form a subset of the divisors of $|\mathrm{discr}\,L|$, a finite set since the discriminant is nonzero ([lines 34–40](../Edition/P/ZeroEstimates/F/FrobeniusSharesAndSplittingCounts.lean#L34-L40)).

**The two counting facts behind the normalization.** Both are in [PrimeIdealsAndFrobeniusCounts](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean) (`P.M02247`). Write $g$ for the number of prime ideals of $\mathcal O_L$ above $p$.
The set of these ideals is finite by Mathlib's `Algebra.QuasiFinite.finite_primesOver` ([`primesOver_finite2`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L48-L49), `v700045`, `P.M02247 43–44`).
[`card_primes_over_ne_zero`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L104-L111) (`w138071`, `P.M02247 99–106`) needs only that $p$ is prime: $(p)$ is maximal in $\mathbb Z$ ([`span_nat_prime_is_maximal`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L18-L20), `w376350`, `P.M02247 13–15`), so Mathlib supplies a prime of $\mathcal O_L$ above it, and a finite nonempty type has nonzero cardinality ([lines 106–111](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L106-L111)).
[`card_primes_over_eq_sum_frob_counts`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L87-L101) (`w454545`, `P.M02247 82–96`) states $g=\sum_{c\in G}\#\{\mathfrak P\mid p:\ c\text{ is an arithmetic Frobenius at }\mathfrak P\}$ for $p\nmid\operatorname{disc}L$.
Every $\mathfrak P$ above $p$ has some Frobenius $f(\mathfrak P)$ ([`exists_arith_frob_at_prime_over`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L51-L55), `w612083`, `P.M02247 46–50`), by Mathlib's `IsArithFrobAt.exists_of_isInvariant`, since the residue field $\mathcal O_L/\mathfrak P$ is finite ([`finite_quotient_of_prime_over`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L37-L39), `w534850`, `P.M02247 32–34`).
The proof chooses such an $f$ and splits the primes above $p$ into the fibres of $f$ with `Equiv.sigmaFiberEquiv` ([lines 93–96](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L93-L96)).
The fibre over $c$ is the set counted by the $c$ term, because a prime above an unramified $p$ has only one Frobenius ([lines 97–101](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L97-L101)).
That uniqueness is [`arith_frob_unique_of_not_dvd_discr`](../Edition/P/ZeroEstimates/P/PrimeIdealsAndFrobeniusCounts.lean#L57-L70) (`w449742`, `P.M02247 52–65`).
Mathlib's `not_dvd_discr_iff_forall_liesOver` makes every prime above $p\nmid\operatorname{disc}L$ unramified, `AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt` makes two Frobenius elements agree as maps of $\mathcal O_L$, and the faithful action of $G$ on $\mathcal O_L$ turns that into $\sigma=\tau$.
The discriminant hypothesis thus does two jobs in `sum_frobeniusShare_eq_one`. It selects the ratio in the definition of each share, and it makes the Frobenius unique so that no prime ideal contributes to two different counts.

Define $\theta_\gamma(\sigma)=\sum_k c_{\sigma k}\operatorname{ord}_{z_\gamma}(D_k)$.
The bridge `v490586` in [`P.M28572 16–19`](../Edition/P/Zeta/Z/ZeroOrderViaDecomposition.lean#L22-L25) identifies each $\operatorname{ord}_{z_\gamma}(F_i)$ with $\sum_{\sigma\in G}\theta_\gamma(\sigma)\chi_i(\sigma)$.
Thus [`P.M29129 134–147`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L146-L159) computes

$$
N(z_\gamma)=\sum_{\sigma\in G}\theta_\gamma(\sigma)\chi(\sigma).
$$

There is no complex conjugate on $\chi$ in this formula.
The left side is an integer. The character lemma `w897420` ([`P.M41277 26–38`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L32-L44)) gives a nonnegative real part on the right provided that, for every $\varphi:G\to\mathbb C$,

$$
\Re\sum_{\sigma\in G}\theta_\gamma(\sigma)
   \sum_{\tau\in G}\varphi(\sigma\tau)\overline{\varphi(\tau)}\ge0.
$$

This is `w959766`. Its proof needs an additional arithmetic estimate beyond the zero-free half-plane.

### Where the positivity comes from

1. **The central value.** [`P.M29129 104–122`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L116-L134) uses the trivial character of $G$ to identify $\sum_\sigma\theta_\gamma(\sigma)$ with the order of an entire function agreeing with $(s-1)\zeta_{\mathbb Q}(s)$.
   [`P.M88604 54–88`](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L59-L93) uses the nonvanishing of the Riemann zeta function at $1/2$, giving $\sum_\sigma\theta_0(\sigma)=0$.
   This does not say that every $F_i(1/2)$ is nonzero.
2. **A bound involving prime powers.** [`P.M86128 7–13`](../Edition/P/Zeta/C/ConditionalArtinHolomorphy.lean#L12-L18) combines the arithmetic record `w257672` ([`P.M26845 13–15`](../Edition/P/ZeroEstimates/F/FieldHypothesesAssembly.lean#L18-L20)) and the additional estimate `w314569` ([`P.M42831 18–23`](../Edition/P/Zeta/A/AuxiliaryStatementProof.lean#L25-L30)) through [`P.M92361 17–20`](../Edition/P/Zeta/F/FrobeniusShareLayeredCorrelation.lean#L23-L26).
   The result `w285283` in [`P.M45704 23–53`](../Edition/P/Zeta/P/PrimeShiftCorrelationEstimates.lean#L30-L60) bounds a weighted sum of correlations between $f_\tau(u-j\log p)$ and $f_{c^j\tau}(u)$.
   Its quantifiers produce special test functions at arbitrarily large $T$. An arbitrary test function need not satisfy that bound.
   The estimate is supplied for the Frobenius share by [`frobeniusShare_layered_bound`](../Edition/P/Zeta/F/FrobeniusShareLayeredCorrelation.lean#L23-L26) (`P.M92361 17–20`).
   It takes three inputs: unbounded limit data for the field, the profile family statement `hq`, and a logarithmic-derivative decomposition record.
   The proof is one assembly step. [`layeredCorrelation_of_unbounded`](../Edition/P/Zeta/L/LayeredCorrelationAlternate.lean#L20-L22) (`P.M46108`) combines the limit data with a band approximant ([`bandApproximant_exists_field`](../Edition/P/Zeta/B/BandApproximantAssembly.lean#L22-L25), `P.M55327`), a field estimate transferred from `hq` ([`field_estimate_of_base`](../Edition/P/Zeta/F/FieldEstimateTransfer.lean#L20-L23), `P.M68669`), and a prime correlation bound.
   That bound is [`weightedExplicitBound_of_inputs`](../Edition/P/Zeta/W/WeightedExplicitBoundAssembly.lean#L22-L24) (`P.M39771`), from the same band approximant, independent sites ([`exists_independent_sites`](../Edition/P/Zeta/I/IndependentSitesFromFinitePlaces.lean#L21-L24), `P.M26760`), and a Chebotarev equidistribution input.
   The equidistribution input is [`chebotarev_of_logDerivData`](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L25-L28) (`P.M44509`), applied to the share-system proof traced above and to the decomposition record.
   In the final assembly the limit data comes from the main field hypotheses ([`galois_condition_of_hypotheses`](../Edition/P/Zeta/C/ConditionalArtinHolomorphy.lean#L12-L14), `P.M86128 7–13`).
   The main hypotheses, the profile statement, and the decomposition record stay hypotheses here. The [trace below](#proof-trace-layered-correlation-assembly-field-transfer-and-chebotarev-equidistribution) follows `layeredCorrelation_of_unbounded`, `layeredCorrelation_of_inputs`, and all five supporting modules (`P.M55327`, `P.M68669`, `P.M39771`, `P.M26760`, `P.M44509`).
3. **Contradiction.** [`P.M20676 46–49`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L52-L55) invokes `w184098` ([`P.M71019 22–33`](../Edition/P/Zeta/C/CriticalLineOrderPositivity.lean#L28-L39)).
   If positivity fails, [`P.M90937 16–24`](../Edition/P/Zeta/N/NegativeFunctionalFromNonPositiveType.lean#L22-L30) produces a bounded $\psi$ and $\kappa>0$.
   With $R=u_0\log(1+T/u_0)$ the logarithmic-derivative integral is bounded above by $-\kappa R^2+C(R+u_0)$ for sufficiently small positive shifts.
   The test on $[0,T]$ is $u_0(1+\Re(\psi(\tau)e^{i\gamma u}))/(u_0+u)$ ([`P.M04716 32–47`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L38-L53)).
4. **Why the sign matters.** The explicit identity [`P.M50667 102–109`](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L108-L115) **subtracts** this integral divided by $2\pi$ when expressing a damped prime-power sum.
   [`P.M32764 21–37`](../Edition/P/Zeta/T/TestFunctionPrimeCorrelationBound.lean#L27-L43) supplies admissible approximations with error bounds.
   [`P.M71019 55–81`](../Edition/P/Zeta/C/CriticalLineOrderPositivity.lean#L61-L87) chooses the shift and [`P.M71019 139–149`](../Edition/P/Zeta/C/CriticalLineOrderPositivity.lean#L145-L155) compares the resulting lower and upper bounds to reach a contradiction.

Two error terms are controlled by the same sum of squared norms. [`P.M35945 16–21`](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L21-L26) bounds the integral from the pole term below, while [`P.M99978 130–133`](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L136-L139) bounds the damped prime sum above by the sum with small primes omitted plus this kind of error. [Passage 3](#passage-3--how-the-two-errors-depend-on-the-same-quantity) explains the two errors, the approximation bounds and the inputs to `w314569`.

#### Proof trace: layered correlation assembly, field transfer, and Chebotarev equidistribution

This trace unpacks the seven `project-zeros` modules behind [`frobeniusShare_layered_bound`](../Edition/P/Zeta/F/FrobeniusShareLayeredCorrelation.lean#L23-L26) (`P.M92361 17–20`).

* **Band approximants (`P.M55327`).** [`bandApproximant_exists`](../Edition/P/Zeta/B/BandApproximantAssembly.lean#L18-L20) (`P.M55327 12–14`) and [`bandApproximant_exists_field`](../Edition/P/Zeta/B/BandApproximantAssembly.lean#L22-L25) (`P.M55327 16–19`) compose the same four-stage chain (each input cited by statement) from `positivePathHypothesis_holds` through `sieveBound_of_positivePath`, `derived_main`, `scaleWindowBound_of_indicatorBound`, and `main_of_constant_bound`.
* **Field profile transfer (`P.M68669`).** [`field_estimate_of_base`](../Edition/P/Zeta/F/FieldEstimateTransfer.lean#L20-L72) (`P.M68669 15–67`) proves `galoisProfileStatement L` from `hq : profileFamilyStatement` (discarding its `BandApproximantExists L` parameter, which is consumed directly in `P.M36324` and `P.M39771`). Setting $a_+=\max(A,0)$, it calls `exists_restricted_action`, `exists_slice_assembly_bounds`, and `exists_uniform_cone_approximation` (all cited by statement), queries `hq` at exponent $3a_++12$, and sets $h_0=\max(h_0',2a_++8)$ ([lines 22–35](../Edition/P/Zeta/F/FieldEstimateTransfer.lean#L22-L35), `P.M68669 17–30`). Since $n\le x^{0.9}\le x^{0.95}$ and $1\le n$ for $x\ge1$ ([lines 48–52](../Edition/P/Zeta/F/FieldEstimateTransfer.lean#L48-L52)), `hq` supplies a rational profile family $(N,M,f)$, which is partitioned at binary precision `GridApproximation.binaryPrecision a_+ x` into `goodShiftedProfiles` and `badSliceProfiles` ([lines 53–58](../Edition/P/Zeta/F/FieldEstimateTransfer.lean#L53-L58), `P.M68669 48–53`). Applying `GridApproximation.cmFieldPropertiesProof` and `conjugateBoxSumApprox.mono` (cited by statement) relaxes the error $x^{-a_+}\le x^{-A}$ ([lines 59–72](../Edition/P/Zeta/F/FieldEstimateTransfer.lean#L59-L72), `P.M68669 54–67`).
* **Independent sites (`P.M26760`).** [`exists_independent_sites`](../Edition/P/Zeta/I/IndependentSitesFromFinitePlaces.lean#L21-L31) (`P.M26760 16–26`) combines `exists_finite_place_with_bounds` and `permutingSymmetry` (cited by statement): from $2\le\rho$ it deduces $\rho^{-1}\le\rho/2$ ([lines 27–30](../Edition/P/Zeta/I/IndependentSitesFromFinitePlaces.lean#L27-L30), `P.M26760 22–25`), so $o\le\rho^{-1}\le\rho/2$ feeds into `U.linear_independent_of_cover` (cited by statement, [line 31](../Edition/P/Zeta/I/IndependentSitesFromFinitePlaces.lean#L31)).
* **Quantitative Chebotarev equidistribution (`P.M44509`).** [`chebotarev_of_logDerivData`](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L25-L119) (`P.M44509 17–111`) proves `ChebotarevEquidistributed sh` with constant $120|C_1|+|C_{\mathrm{int}}|+1$ and error $\xi^{9/10}$ from `exists_smoothed_sum_approx` ($C_1$) and `D.exists_integral_bound` ($C_{\mathrm{int}}$, both cited by statement, [lines 28–30](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L28-L30)). For $\xi\ge1$, it sets ramp width $h=\xi^{17/20}$ ($1\le h\le\xi$, [lines 32–37](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L32-L37), `P.M44509 24–29`), expresses the smoothed class prime-power sum as the real part of the Perron integral $z$ on $\Re s=2$ via `D.hasSum_perron` ([lines 38–45](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L38-L45), `P.M44509 30–37`), and shifts the contour to $\Re s=3/5$ via `D.contour_shift_two_to_three_fifths` ([lines 46–53](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L46-L53), `P.M44509 38–45`), extracting residue `rampMellinKernel ξ h 1 / |G| = (ξ + h/2) / |G|` (`rampMellin_one`, cited by statement) plus shifted integral $J$. Using `Real.log_le_rpow_div` at exponent $1/20$ and $3^{1/20}\le3$, it proves $\log(2+\xi)\le 60\xi^{1/20}$ ([lines 58–74](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L58-L74), `P.M44509 50–66`), balancing all three errors at $\xi^{9/10}$: the smoothing error $`|C_1|(h+1)\log(2+\xi)\le 120|C_1|\,h\xi^{1/20}=120|C_1|\,\xi^{9/10}`$ ([lines 75–77](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L75-L77), [lines 86–96](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L86-L96)), the half-ramp residue shift $|h/(2|G|)|\le h=\xi^{17/20}\le\xi^{9/10}$ ([lines 101–104](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L101-L104)), and the shifted vertical integral $`|J.\mathrm{re}|\le\|J\|\le|C_{\mathrm{int}}|\,\xi^{8/5}/h=|C_{\mathrm{int}}|\,\xi^{3/4}\le|C_{\mathrm{int}}|\,\xi^{9/10}`$ ([lines 78–82](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L78-L82), [lines 105–119](../Edition/P/Zeta/C/ChebotarevFromLogDerivative.lean#L105-L119)).
* **Weighted explicit prime correlation (`P.M39771`).** [`weightedExplicitBound_of_inputs`](../Edition/P/Zeta/W/WeightedExplicitBoundAssembly.lean#L22-L47) (`P.M39771 17–42`) proves `primeCorrelationStatement L` with $(K_0,|G|\log Q,12)$ from `exists_uniform_constants_nonempty` (cited by statement, [lines 24–25](../Edition/P/Zeta/W/WeightedExplicitBoundAssembly.lean#L24-L25)). When $a<0$, taking $x_0=1$ makes $1\le x^{-a}\le\eta\le 1/50$ contradictory ([lines 44–47](../Edition/P/Zeta/W/WeightedExplicitBoundAssembly.lean#L44-L47), `P.M39771 39–42`). When $a\ge0$, it packages the data into `ZeroDensityData`, closes $I=0$ via `ZeroDensityData.correlation_bound_of_I_eq_zero`, and for $I\ge1$ feeds the witness from `exists_uniform_constants_nonempty` into `RefinedSetup.quantitative_approximation_bound` (both cited by statement, [lines 26–43](../Edition/P/Zeta/W/WeightedExplicitBoundAssembly.lean#L26-L43), `P.M39771 21–38`).
* **Layered correlation assembly and the $c_1/2$ finite-field packing (`P.M46108` and `P.M36324`).** [`layeredCorrelation_of_unbounded`](../Edition/P/Zeta/L/LayeredCorrelationAlternate.lean#L20-L22) (`P.M46108 15–17`) passes `bandApproximant_exists_field` and `field_estimate_of_base` into [`layeredCorrelation_of_inputs`](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L21-L380) (`P.M36324 16–375`). That proof sets $\beta_1=\min(\beta,1/100)/2$, queries `hc` and `ParameterEstimates.primeCorrelation_bucket_bound` (cited by statement), and announces linear mass constant $c_1/2$ ([lines 24–37](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L24-L37), `P.M36324 19–32`). Choosing $c=\max(c_2,c_3)+\lceil|A|\rceil+\lceil 3|a'|\rceil+\lceil h_0\rceil+45$ and box parameters $(c',B)$ from `exists_box_of_band_approximant` and `exists_scale_hypotheses` (cited by statement), it intersects five `Filter.Eventually` scale estimates with $x\ge\max(\max(x_1,x_2),e^{\mathrm{logXLower}})$ ([lines 38–85](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L38-L85), `P.M36324 33–80`). It sets $K=\lceil x^{h_0}\log x\rceil$, $\eta=(\log x)/K$ ($K\eta=\log x$), $q=\lceil\exp(x^2)\rceil$, and picks a power of two $2^m\in[2x^{|a'|+1},4x^{|a'|+1}+4]$ (`exists_pow_two_between4`) to form $\mathrm{GaloisField}\ 2\ m$ of cardinality $2^m$ ([lines 87–117](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L87-L117), `P.M36324 82–112`). For each $n$ in the active window $x^\varepsilon\le n\le x^{0.9}$ (clamping other $n$ to $\lceil x^\varepsilon\rceil$), `hc` yields `rowCount n` good profiles and `GaloisTransferData n` bad profiles with $1\le\mathrm{rowCount}(n)$ and $`2\,\mathrm{rowCount}(n)\le 2x^{a'}\le 2x^{|a'|+1}\le 2^m`$ ([lines 118–128](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L118-L128), [lines 172–186](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L172-L186)). Taking $Q(n)=\lfloor 2^m/\mathrm{rowCount}(n)\rfloor$ embeds $`\operatorname{Fin}(\mathrm{rowCount}\,n)\times\operatorname{Fin}(Q(n))\hookrightarrow\mathrm{GaloisField}\ 2\ m`$ ([lines 129–138](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L129-L138), `P.M36324 124–133`); together with $`2\,\mathrm{rowCount}(n)\le 2^m`$, Euclidean division $`2^m<Q(n)\,\mathrm{rowCount}(n)+\mathrm{rowCount}(n)`$ forces $`2^m\le 2\,Q(n)\,\mathrm{rowCount}(n)`$, hence $`Q(n)\,\mathrm{rowCount}(n)/2^m\ge 1/2`$, which is why the averaged profile $\varphi$ ([lines 190–192](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L190-L192)) retains mass at least $(c_1/2)n$ ([lines 211–249](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L211-L249), `P.M36324 206–244`). Finally, `hFamilyEstimate2` constructs vanishing weight families via `hcPrime` ([lines 282–301](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L282-L301)), `hRangeBound` and `hUniformEstimate` adapt the per-$`n`$ box and prime-correlation estimates ([lines 305–334](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L305-L334)), and `ParameterEstimates.bucket_correlation_bound_assembly` (cited by statement) closes the separated-starts correlation bound ([lines 356–380](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L356-L380), `P.M36324 351–375`).

#### Proof trace: the central value and the failed-positivity package

This trace covers only the two inputs named in items 1 and 3 above: how $\sum_\sigma\theta_0(\sigma)=0$ is obtained, and how
the bounded test package in `P.M90937` is assembled from its called lemmas. It then follows the first of those lemmas, which
constructs $\psi$ and $\kappa_0$ in `P.M70045`. The later contradiction argument itself is not repeated here.

**The central value ([`P.M29129 104–122`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L116-L134)).** Inside `w991658`, the record $D$ is obtained first, followed by the entire factor
$w459039$ for the trivial induced character ($\top$, $1$) from the imported `w201118` ([the trivial
factor](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L116-L121), `P.M29129 104–109`). The bridge `v490586` for
$(\top,1)$, with the induced top character simplified to the constant $1$ character, gives $\sum_\sigma\theta_\gamma(\sigma)=
(\operatorname{ord}_{1/2+i\gamma}w459039:\mathbb C)$ for every $\gamma$ (same link). At $\gamma=0$ the order is zero:
`w566170` (traced next) gives $w459039(1/2)\ne0$, and a nonzero order would force the value to vanish by
`apply_eq_zero_of_analyticOrderNatAt_ne_zero` ([vanishing at zero
height](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L122-L130), `P.M29129 110–118`). Hence
$\sum_\sigma\theta_0(\sigma)=0$ (`h0`). The same identity shows $\Re\sum_\sigma\theta_\gamma(\sigma)\ge0$ for all $\gamma$,
since the sum is the cast of a natural-number order ([the real-part
bound](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L131-L134), `P.M29129 119–122`); `h0` and this bound are the two
inputs passed to the abstract positivity hypothesis at line 122.

**Why the trivial factor is nonzero at $1/2$ ([`P.M88604 54–88`](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L59-L93)).** The theorem `w566170` states that any entire $F$ agreeing
for $\Re s>1$ with $(s-1)^{e(\top,1)}\exp\mathcal L(\mathrm{Ind}_{\top}1,s)$ satisfies $F(1/2)\ne0$
([statement](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L59-L62), `P.M88604 54–57`). What is proved in this module is
the identification of $F$ on $\Re s>1$: $e(\top,1)=1$, the induced top character is constant $1$, a called lemma (`w298242`)
identifies the exponential with $\zeta_{\mathbb Q}$, and the private helper proved immediately above identifies
$\zeta_{\mathbb Q}$ with the Riemann zeta function there ([identification on $\Re
s>1$](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L63-L68), `P.M88604 58–63`, with [the rational
case](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L52-L55), `P.M88604 47–50`). The counting behind that helper —
$\#\{I:|I|=n\}=1$ for ideals of $\mathbb Z$ — is proved privately in the same module ([ideal
counting](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L33-L55), `P.M88604 28–50`). Both $F$ and $(s-1)\zeta(s)$ are
analytic on the preconnected set $\mathbb C\setminus\{1\}$, agree near $s=2$, and therefore agree at $1/2$ by
`eqOn_of_preconnected_of_eventuallyEq`; analyticity of $(s-1)\zeta(s)$ away from $1$ uses Mathlib's
`differentiableAt_riemannZeta` ([analytic continuation](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L69-L89),
`P.M88604 64–84`). The final step is *called*, not proved here: $\zeta(1/2)\ne0$ is `w883580.w867986` (reading name
[`riemannZeta_ne_zero_of_mem_Ioo`](../Edition/P/ZeroEstimates/R/RiemannZetaNonvanishingOnUnitInterval.lean#L179-L194)), with `norm_num` side conditions, and $1/2-1\ne0$ by `norm_num` ([nonvanishing at
$1/2$](../Edition/P/Zeta/R/RationalDedekindZetaCase.lean#L90-L93), `P.M88604 85–88`). So the module proves continuation of
the identification; the central nonvanishing of $\zeta$ is an imported input.

**The failed-positivity package (`P.M90937`).** The theorem `w423961`
([statement](../Edition/P/Zeta/N/NegativeFunctionalFromNonPositiveType.lean#L22-L30), `P.M90937 16–24`) assumes the record
$D$, the central vanishing $\sum_\sigma\theta_0(\sigma)=0$, and $\neg\mathtt{w959766}(\theta_\gamma)$, and produces $\psi$
with $\|\psi(\tau)\|\le1$ for all $\tau$, a constant $\kappa>0$, and $C,T_1$ such that for $T_1\le T$ and $1\le u_0\le T$ the
target test family is interval-integrable, for all sufficiently small $\delta>0$,
$D.\mathtt{w874905}(T,\delta,\mathrm{target})\le -\kappa R^2+C(R+u_0)$ with $R=\mathtt{w089582}(u_0,T)$, and for
$0<\delta\le1$, $D.\mathtt{w172219}(T,\delta,\mathrm{target}) \le\mathrm{ofReal}(CR^2)$ (same link). The existence of $\psi$
and of the negative quadratic core is **not** proved in `P.M90937`: both are obtained from called lemmas at lines 25–26,
([the called packages](../Edition/P/Zeta/N/NegativeFunctionalFromNonPositiveType.lean#L31-L34), `P.M90937 25–28`). The first
(`w983485.w393973`, proved in its own `project-zeros` module ([negative quadratic
bound](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L35-L40), `P.M70045 30–35`)) supplies $\psi$, $\kappa_0>0$,
$C_0$ and the correlation estimate with leading term $-\kappa_0R^2+C_0(R+1)$. The second is
[`exists_target_spectral_bounds`](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L60-L68) (`w983485.w199773`, `P.M36439 52–60`).
It gives a single constant $C_1\ge0$. For each $1\le u_0\le T$ there is a threshold $\delta_0>0$ such that, for $0<\delta\le\delta_0$,
the pairing [`explicitFormulaPairing`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L52-L53) (`w874905`) is at most $\pi$ times the correlation sum plus $C_1(R+1)$.
For the same $T,u_0$, the energy [`weightedL2Energy`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L55-L56) (`w172219`) is at most $\mathrm{ofReal}(C_1R^2)$ for every $0<\delta\le1$.

What `P.M90937` itself proves is the repackaging. It sets $\kappa=\pi\kappa_0>0$, $C=|\pi C_0|+C_1$, and the explicit
threshold $T_1=1$ (same link, lines 27–28); it obtains $R\ge0$ at the given scales from a called logarithm estimate
(`w684890`; proved in ([$\log2\le R$](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L48-L49), `P.M36439 40–41`));
and it proves interval integrability directly, since $u_0+u>0$ on $[0,T]$ makes the target continuous there, after unfolding
the target definition inside $[0,T]$
([integrability](../Edition/P/Zeta/N/NegativeFunctionalFromNonPositiveType.lean#L41-L49), `P.M90937 35–43`). For the main
bound it multiplies the correlation estimate by $\pi\ge0$, enlarges $\pi C_0$ to $|\pi C_0|$, replaces $R+1$ by $R+u_0$ using
$1\le u_0$ and $C\ge0$, and closes by `ring` identities and `linarith`; the $-\kappa R^2$ coefficient is exactly
$\pi\kappa_0$, unchanged ([the main bound](../Edition/P/Zeta/N/NegativeFunctionalFromNonPositiveType.lean#L50-L62),
`P.M90937 44–56`). The companion bound is the called energy estimate enlarged from $C_1$ to $C=|\pi C_0|+C_1$ by monotonicity of
`ENNReal.ofReal` ([the energy bound](../Edition/P/Zeta/N/NegativeFunctionalFromNonPositiveType.lean#L63-L64),
`P.M90937 57–58`). In short: $\psi$, $\kappa_0$, and both spectral estimates are inputs from the two called lemmas; rescaling,
integrability, and the final displayed inequalities are proved in `P.M90937` lines 27–58.

**The negative quadratic bound (`P.M70045`).** The first called lemma is [`exists_target_negative_quadratic_bound`](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L35-L40) (`w983485.w393973`, `P.M70045 30–35`).
Write $Q_\theta(\varphi)=\sum_\sigma\theta(\sigma)\sum_\tau\varphi(\sigma\tau)\overline{\varphi(\tau)}$ for the form in the positivity condition.
The reading edition calls it [`correlationForm`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L20-L21) (`w365541`, `P.M63710 14–15`).
Write $F_\tau(u)=u_0(1+\Re(\psi(\tau)e^{i\gamma u}))/(u_0+u)$ for the target on $[0,T]$ and $\widehat F_\tau(t)=\int_0^TF_\tau(u)e^{itu}\,du$ for its truncated transform [`truncFourier`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L22-L23) (`w857576`, [`P.M04716 16–17`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L22-L23)).
Here $R=u_0\log(1+T/u_0)$ and $\theta_t(\sigma)$ is the weighted zero multiplicity at frequency $t$. The lemma assumes $\sum_\sigma\theta_0(\sigma)=0$ and that $\theta_\gamma$ fails the positivity condition.
It produces $\psi$ with $\|\psi(\tau)\|\le1$ for all $\tau$, a constant $\kappa_0>0$ and a constant $C_0$ such that, for all $u_0>0$ and $T\ge0$,

$$
\sum_{t\in\{0,\gamma,-\gamma\}}\Re\,Q_{\theta_t}\bigl(\tau\mapsto\widehat F_\tau(t)\bigr)\le-\kappa_0R^2+C_0(R+1).
$$

The index set is a finite set of reals, so for $\gamma=0$ the sum has the single term $t=0$.
The proof ([`P.M70045 36–170`](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L41-L175)) treats $\gamma=0$ and $\gamma\ne0$ separately.
Steps 1–3 collect the lemmas it calls, and steps 4–8 follow the two cases.

1. **The transform of the target.** Let $W(\xi)=\int_0^T\frac{u_0}{u_0+u}e^{i\xi u}\,du$, which is [`weightTransform`](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L25-L26) (`w357306`, `P.M12531 20–21`).
   For $u_0>0$ and $T\ge0$, [`target_transform_eq_shift_sum`](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L77-L80) (`w743143`, `P.M12531 72–75`) states $\widehat F_\tau(t)=W(t)+\tfrac12\psi(\tau)\,W(t+\gamma)+\tfrac12\overline{\psi(\tau)}\,W(t-\gamma)$.
   Its proof ([lines 81–108](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L81-L108), `P.M12531 76–103`) writes the real part as half the sum of $\psi(\tau)e^{i\gamma u}$ and its conjugate, and uses $e^{i(t\pm\gamma)u}=e^{itu}e^{\pm i\gamma u}$ under the integral.
   Three facts about $W$ are used later.
   First, $W(0)=R$ ([`weightTransform_zero`](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L110-L111), `w671844`, `P.M12531 105–106`), because $\int_0^Tu_0/(u_0+u)\,du=u_0\log(1+T/u_0)$ ([`integral_reciprocal_weight`](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L45-L46), `w934617`, `P.M12531 40–41`).
   Second, $\|W(\xi)\|\le R$ for every real $\xi$ ([`norm_weightTransform_le_mass`](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L116-L117), `w897723`, `P.M12531 111–112`).
   Third, $\|W(\xi)\|\le2/|\xi|$ for $\xi\ne0$ ([`norm_weightTransform_le_two_div_abs`](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L125-L126), `w605649`, `P.M12531 120–121`).
   The third is an integration by parts ([lines 127–169](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L127-L169), `P.M12531 122–164`).
   The two boundary terms have norms $u_0/((u_0+T)|\xi|)$ and $1/|\xi|$.
   The remaining integral has norm at most $(1-u_0/(u_0+T))/|\xi|$, by [`integral_weight_deriv_neg`](../Edition/P/Zeta/R/ReciprocalWeightFourierTransform.lean#L61-L62) (`w107497`, `P.M12531 56–57`).
   The three bounds add up to $2/|\xi|$.
   For fixed $u_0>0$ and $\gamma\ne0$, $W(0)=R$ grows with $T$, while $W(\pm\gamma)$ and $W(\pm2\gamma)$ stay bounded.
2. **Three rules for the form.** For real $c$, $Q_\theta(c\varphi)=c^2Q_\theta(\varphi)$ ([`correlationForm_real_smul`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L23-L24), `w398745`, `P.M63710 17–18`).
   If $\sum_\sigma\theta(\sigma)=0$, then $Q_\theta(B+e)=Q_\theta(e)$ for every constant $B\in\mathbb C$ ([`correlationForm_const_add_of_sum_zero`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L35-L36), `w924114`, `P.M63710 29–30`).
   In its proof ([lines 37–46](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L37-L46), `P.M63710 31–40`), the terms of $(B+e(\sigma\tau))\overline{(B+e(\tau))}$ that contain $B$ sum over $\tau$ to a value independent of $\sigma$, after the change of variable $\tau\mapsto\sigma\tau$ in one of them.
   That value is then multiplied by $\sum_\sigma\theta(\sigma)=0$.
   If $\|\varphi(\tau)\|\le a$ and $\|e(\tau)\|\le b$ for all $\tau$, then [`norm_correlationForm_sub_le`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L48-L51) (`w247923`, `P.M63710 42–45`) gives $\|Q_\theta(\varphi+e)-Q_\theta(\varphi)\|\le(\sum_\sigma\|\theta(\sigma)\|)\,|G|\,(2ab+b^2)$.
   Its proof ([lines 52–77](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L52-L77), `P.M63710 46–71`) expands each difference into the three products $\varphi(\sigma\tau)\overline{e(\tau)}$, $e(\sigma\tau)\overline{\varphi(\tau)}$ and $e(\sigma\tau)\overline{e(\tau)}$, of norms at most $ab$, $ab$ and $b^2$.
   `P.M70045` first records two consequences.
   [`norm_correlationForm_le`](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L20-L24) (`w189262`, `P.M70045 15–19`) is the case $\varphi=0$, $a=0$: $\|Q_\theta(e)\|\le(\sum_\sigma\|\theta(\sigma)\|)\,|G|\,b^2$.
   [`correlationForm_re_add_le`](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L26-L33) (`w495084`, `P.M70045 21–28`) takes real parts: $\Re Q_\theta(A+e)\le\Re Q_\theta(A)+(\sum_\sigma\|\theta(\sigma)\|)\,|G|\,(2ab+b^2)$ when $\|A(\tau)\|\le a$ and $\|e(\tau)\|\le b$.
3. **Bounded witnesses.** If $\theta$ fails the positivity condition, [`exists_bounded_negative_witness`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L79-L80) (`w579487`, `P.M63710 73–74`) gives $\varphi$ with $\|\varphi(\tau)\|\le1$ for all $\tau$ and $\Re Q_\theta(\varphi)<0$.
   Its proof ([lines 81–92](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L81-L92), `P.M63710 75–86`) takes any $\varphi$ with $\Re Q_\theta(\varphi)<0$ and divides it by $c=1+\sum_\tau\|\varphi(\tau)\|$.
   The form is multiplied by $c^{-2}>0$, so its real part stays negative.
   If $\theta$ is also real-valued, [`exists_real_negative_witness`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L109-L111) (`w649883`, `P.M63710 103–105`) gives a real-valued $x$ with $|x(\tau)|\le1$ and $\Re Q_\theta(x)<0$.
   For real-valued $\theta$, [`correlationForm_re_eq_re_add_im`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L94-L96) (`w700780`, `P.M63710 88–90`) splits $\Re Q_\theta(\varphi)$ as $\Re Q_\theta(\Re\varphi)+\Re Q_\theta(\Im\varphi)$.
   One of the two summands is therefore negative ([lines 112–117](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L112-L117), `P.M63710 106–111`).
4. **The case $\gamma=0$.** [Lines 42–58](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L42-L58) (`P.M70045 37–53`) start from [`value_neg_eq_conj`](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L77-L78) (`w055356`, `P.M87396 72–73`), which states $\theta_{-\gamma}(\sigma)=\overline{\theta_\gamma(\sigma)}$.
   At $\gamma=0$ it makes $\theta_0$ real-valued (`hθ`), so step 3 gives a real-valued $x$.
   The proof takes $\psi=x$, $\kappa_0=-\Re Q_{\theta_0}(x)$ and $C_0=0$.
   By step 1, $\widehat F_\tau(0)=R+Rx(\tau)$, since all three values of $W$ are $W(0)=R$ and $x(\tau)$ is real (`hF`).
   The constant $R$ drops out because $\sum_\sigma\theta_0(\sigma)=0$, and the scaling rule gives $\Re Q_{\theta_0}(Rx)=R^2\,\Re Q_{\theta_0}(x)=-\kappa_0R^2$.
   So for $\gamma=0$ the bound holds with equality and no error term.
5. **The case $\gamma\ne0$: the choice of $\psi$.** [Lines 59–75](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L59-L75) (`P.M70045 54–70`) take $\varphi$ from step 3 for $\theta_\gamma$ and set $\psi=\overline\varphi$ and $\kappa_0=-\Re Q_{\theta_\gamma}(\varphi)/2$.
   With $n=|G|$, $b=3/|\gamma|$ and $S_0$, $S_1$, $S_2$ the sums over $\sigma$ of $\|\theta_0(\sigma)\|$, $\|\theta_\gamma(\sigma)\|$, $\|\theta_{-\gamma}(\sigma)\|$, the constant is $C_0=S_0\,n\,(2/|\gamma|)^2+(S_1+S_2)\,n\,(b+b^2)$.
   The conjugate is what places $\varphi$ itself next to $W(0)$ at $t=\gamma$: with $\psi=\overline\varphi$, step 1 reads $\widehat F_\tau(t)=W(t)+\tfrac12\overline{\varphi(\tau)}\,W(t+\gamma)+\tfrac12\varphi(\tau)\,W(t-\gamma)$.
   Since $\|\varphi(\tau)\|\le1$, the third fact of step 1 bounds both $\tfrac12\overline{\varphi(\tau)}W(\xi)$ and $\tfrac12\varphi(\tau)W(\xi)$ by $1/|\xi|$ for $\xi\ne0$ (`hWeightedNormBounds`, [lines 80–91](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L80-L91), `P.M70045 75–86`).
   The points $0$, $\gamma$, $-\gamma$ are distinct, so the sum splits into three terms ([lines 98–105](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L98-L105), `P.M70045 93–100`).
6. **The term $t=0$.** In [lines 106–123](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L106-L123) (`P.M70045 101–118`, `e0`), $\widehat F_\tau(0)=R+e(\tau)$ with $e(\tau)=\tfrac12\overline{\varphi(\tau)}\,W(\gamma)+\tfrac12\varphi(\tau)\,W(-\gamma)$ and $\|e(\tau)\|\le2/|\gamma|$.
   The constant $R$ drops out as in step 4.
   Then `norm_correlationForm_le` bounds the term by $S_0\,n\,(2/|\gamma|)^2$, which does not depend on $u_0$ or $T$.
7. **The terms $t=\pm\gamma$.** In [lines 124–143](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L124-L143) (`P.M70045 119–138`, `e1`), $W(\gamma-\gamma)=R$ gives $\widehat F_\tau(\gamma)=\tfrac R2\varphi(\tau)+e(\tau)$ with $e(\tau)=W(\gamma)+\tfrac12\overline{\varphi(\tau)}\,W(2\gamma)$.
   Here $\|\tfrac R2\varphi(\tau)\|\le R/2$ and $\|e(\tau)\|\le2/|\gamma|+1/(2|\gamma|)\le b$.
   `correlationForm_re_add_le` with $a=R/2$, followed by the scaling rule, bounds this term by $(R/2)^2\,\Re Q_{\theta_\gamma}(\varphi)+S_1\,n\,(Rb+b^2)$.
   In [lines 144–171](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L144-L171) (`P.M70045 139–166`, `e2`), $\widehat F_\tau(-\gamma)=\tfrac R2\overline{\varphi(\tau)}+W(-\gamma)+\tfrac12\varphi(\tau)\,W(-2\gamma)$, and the same argument gives the leading term $(R/2)^2\,\Re Q_{\theta_{-\gamma}}(\overline\varphi)$ and the error $S_2\,n\,(Rb+b^2)$.
   By `value_neg_eq_conj`, $\theta_{-\gamma}=\overline{\theta_\gamma}$.
   [`correlationForm_conj`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L30-L32) (`w599693`, `P.M63710 24–26`) gives $Q_{\overline\theta}(\overline\varphi)=\overline{Q_\theta(\varphi)}$, so $\Re Q_{\theta_{-\gamma}}(\overline\varphi)=\Re Q_{\theta_\gamma}(\varphi)$ (`hc`).
8. **Adding the three terms.** [Lines 172–175](../Edition/P/Zeta/N/NegativeTargetCorrelationEstimate.lean#L172-L175) (`P.M70045 167–170`) finish the proof.
   The two leading terms add up to $2(R/2)^2\,\Re Q_{\theta_\gamma}(\varphi)=-\kappa_0R^2$.
   The errors add up to $S_0\,n\,(2/|\gamma|)^2+(S_1+S_2)\,n\,(Rb+b^2)$.
   This is at most $C_0(R+1)$, because the difference is $S_0\,n\,(2/|\gamma|)^2R+(S_1+S_2)\,n\,(b+b^2R)\ge0$ (`t1`, `t2`).
   Here $R\ge0$ by the second fact of step 1 (`hB0`), and `nlinarith` closes the inequality.

For $\gamma\ne0$, the negative leading term therefore comes only from the two frequencies $\pm\gamma$, where the modulation $e^{\pm i\gamma u}$ cancels and leaves the full mass $W(0)=R$ next to $\varphi$ or $\overline\varphi$.
At $t=0$ in this case, $R$ enters as a constant and disappears because $\sum_\sigma\theta_0(\sigma)=0$. When $\gamma=0$ all three frequencies coincide, and the nonconstant part $Rx$ survives in the single term.
**The conjugation symmetry (`P.M87396`).** The proof of `value_neg_eq_conj` ([`P.M87396 74–182`](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L79-L187))
reads $\theta_\gamma(\sigma)$ as a residue. Write $g(s)=\sum_k c_{\sigma k}D_k'(s)/D_k(s)$ and
$\rho=1/2+i\gamma$, so $\overline\rho=1/2-i\gamma$
([the setup](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L80-L90), `P.M87396 75–85`).
For every $z$, $(s-z)g(s)$ tends to $\sum_k c_{\sigma k}\operatorname{ord}_z(D_k)$ as $s\to z$ with
$s\ne z$ ([the residue limit](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L91-L105),
`P.M87396 86–100`). For a single factor the proof writes $D_k$ locally as $(s-z)^n$ times an
analytic factor that does not vanish at $z$, so $(s-z)D_k'(s)/D_k(s)$ is $n$ plus a term that tends
to $0$ ([`tendsto_mul_logDeriv_order`](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L18-L54),
`P.M87396 13–49`). The order is finite because infinite order at a point would force $D_k$ to vanish identically,
against the record hypothesis `hNonvanish` at $s=2$.

Conjugation is first checked where the prime-power series converges. For $\Re s>1$, the record
field `seriesHasSum` gives the series at $s$ and at $\overline s$. Each term at $\overline s$ is
the conjugate of the term at $s$ because the prime-power coefficient is real and conjugation commutes with the power of the positive real base
([`prime_power_term_conj`](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L57-L67),
`P.M87396 52–62`). Uniqueness of the sum, plus conjugation of the pole term $1/(|G|(s-1))$, gives
$g(\overline s)=\overline{g(s)}$
([conjugation on the half-plane](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L106-L122),
`P.M87396 101–117`).

Analytic continuation moves this identity to the critical line. Let $P(s)=\prod_k D_k(s)$, and let
$N(s)$ be the sum over $k$ of $c_{\sigma k}D_k'(s)\prod_{j\ne k}D_j(s)$. Where no $D_k$ vanishes,
$N(s)=g(s)P(s)$
([the numerator identity](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L123-L132),
`P.M87396 118–127`). Both $N$ and $P$ are differentiable, and so are their conjugate twists
$s\mapsto\overline{N(\overline s)}$ and $s\mapsto\overline{P(\overline s)}$
([differentiability](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L133-L144),
`P.M87396 128–139`). The two sides of $\overline{N(\overline s)}P(s)=N(s)\overline{P(\overline s)}$
are therefore analytic. They agree near $s=2$, where $\Re s>1$ and the half-plane identity
applies, so they agree everywhere
([analytic continuation](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L145-L156),
`P.M87396 140–151`). Near $\overline\rho$, with $s\ne\overline\rho$, every $D_k$ is eventually
nonzero, since its order there is finite, and the same holds at $\overline s$ near $\rho$.
Cancelling the nonzero factors $P(s)$ and $\overline{P(\overline s)}$ gives
$g(s)=\overline{g(\overline s)}$ on a punctured neighbourhood of $\overline\rho$
([cancellation](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L157-L175),
`P.M87396 152–170`).

The residue limit at $\overline\rho$ now has two values. Directly, it is
$\theta_{-\gamma}(\sigma)$. Through the identity just proved, it is the conjugate of the residue
limit at $\rho$, which is $\overline{\theta_\gamma(\sigma)}$. Uniqueness of limits gives the
stated equality
([the limit comparison](../Edition/P/Zeta/C/CriticalLineMultiplicityConjugation.lean#L176-L187),
`P.M87396 171–182`). The record fields `hDifferentiable`, `hNonvanish` and `seriesHasSum` are used
as hypotheses here. Their own proofs are not traced in this passage.

**The spectral comparison (`P.M36439`).** The second called lemma is [`exists_target_spectral_bounds`](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L60-L68) (`w983485.w199773`, `P.M36439 52–60`), stated in the failed-positivity passage above.
Its proof ([lines 69–328](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L69-L328)) is an assembly of called estimates.
The choices come first ([lines 69–119](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L69-L119)).
For each record index $k$ and center $c\in\{0,\gamma,-\gamma\}$, a called lemma (`spectral_weight_sub_order_kernel_bdd`, traced below) gives a radius and a bound $M_f(k,c)$ on the absolute difference between the shifted spectral weight and the local Poisson kernel multiplied by the order at $c$.
The working radius $r$ is at most $1$, at most $|\gamma|/3$ when $\gamma\ne0$, and small enough to sit below every chosen radius.
Distinct centers are then more than $2r$ apart ([`target_centers_separated`](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L27-L46)).
A second called lemma (`exists_uniform_shifted_weight_bound`, traced below) gives one bound on the integral of the absolute weight against the sum of the three Cauchy kernels for all $k$ and all shifts $0<\delta\le1$.
The constant is $C=A(72nM+24n\,\mathrm{kernelBound}/r^2)+1+K(60n\,\mathrm{kernelBound})$, where $A$ is the coefficient norm sum, $n=|G|$, $K$ is the number of record indices, and $M$ is the sum of $|M_f(k,c)|$ over all indices and distinct centers.

Write $B$ for the logarithmic mass $R$ and $N(t)=\sum_\tau\|\widehat F_\tau(t)\|^2$ for the squared transform mass.
Pointwise, $N(t)\le 3n\cdot2(B^2+4)g(t)$, where $g$ is the sum of the three Cauchy kernels at the centers ([lines 133–144](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L133-L144)).
At distance greater than $r$ from each center, one may replace the factor $2(B^2+4)$ by $8/r^2$ ([lines 145–161](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L145-L161)).
Both bounds come from called transform estimates, cited by statement.
Integrating gives $\int N\le72nB$: the three shifted copies contribute equally by translation invariance, and each copy is at most $8B$ by a called integral estimate ([lines 164–197](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L164-L197)).
Weighting by the shifted logarithmic derivative and using the kernel bound gives the two bounds the rest of the proof consumes, with factors $3n\cdot2(B^2+4)$ in general and $3n(8/r^2)$ away from the centers ([lines 199–238](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L199-L238)).

For the pairing bound, write $q_k(t)$ for the real part of the diagonal correlation and $m_k(c)$ for the order of $D_k$ at $1/2+ci$.
The local Poisson integrals of $q_k$ at the centers tend to $\pi q_k(c)$ as $\delta\to0^+$ (`tendsto_local_poisson_integral`, traced below), so some $\delta_0>0$ makes their weighted sum at most the limit plus $1$ ([lines 241–262](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L241-L262)).
For each $k$, a called comparison lemma (`integral_le_local_poisson_sum_add_error`, traced below) bounds the shifted integral by that local sum plus $(\sum_\sigma\|c_{\sigma k}\|)E$, where $E=72nMB+3n(8/r^2)\mathrm{kernelBound}$ ([lines 263–279](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L263-L279)).
In particular, the proof supplies the pointwise correlation bound and uses $M_f(k,c)\le M$ for the local error inside the chosen radius.
Summing over $k$ turns the error into $AE$.
The limit is identified with $\pi$ times the correlation sum over the centers by `order_sum_eq_correlationForm_re`, traced below ([lines 280–301](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L280-L301)).
Since $B\ge2/3$, the error and the extra $1$ are absorbed into $C(B+1)$ by `nlinarith`.

The energy bound is shorter ([lines 302–328](../Edition/P/Zeta/T/TargetSpectralIntegralEstimates.lean#L302-L328)).
Summing the weighted bound over the $K$ indices gives $K$ copies of $3n\cdot2(B^2+4)\mathrm{kernelBound}$.
The inequality $B^2+4\le10B^2$, again from $B\ge2/3$, bounds each copy by $60n\,\mathrm{kernelBound}\,B^2$.
The total is at most $CB^2$, by the choice of $C$.

**The local spectral weight bound (`P.M23278`).** The first called lemma is
[`spectral_weight_sub_order_kernel_bdd`](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L19-L22).
Fix a record index $k$ and a center $t_0$, and write $\rho=1/2+t_0i$.
The function $D_k$ is analytic everywhere and nonzero at $2$, so its order $m$ at $\rho$ is finite
([lines 23–33](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L23-L33)).
Near $\rho$ it factors as $(z-\rho)^m g(z)$ with $g$ analytic and nonzero
([lines 34–37](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L34-L37)).
On a smaller closed ball, the logarithmic derivative $g'/g$ is continuous, so it has a bound $M$
([lines 38–44](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L38-L44)).
Take $r$ to be a quarter of the factoring radius.
For $0<\delta\le r$ and $|s|\le r$, the point $z=1/2+\delta+(t_0+s)i$ stays in the closed ball and differs from $\rho$
([lines 45–60](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L45-L60)).
The logarithmic derivative splits as $m/(z-\rho)+g'(z)/g(z)$
([lines 61–74](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L61-L74)).
The real part of the pole term is $m\delta/(\delta^2+s^2)$, the order times the Poisson kernel
([lines 75–78](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L75-L78)).
What remains is the real part of $g'(z)/g(z)$, at most $M$ in absolute value
([lines 79–81](../Edition/P/Zeta/L/LocalSpectralWeightExpansion.lean#L79-L81)).

**The uniform shifted weight bound (`P.M63463`).** The second called lemma is
[`exists_uniform_shifted_weight_bound`](../Edition/P/Zeta/S/ShiftedTargetTransformBounds.lean#L132-L134).
It uses the one-center bound `exists_uniform_weight_integral_bound` proved below.
That bound is applied at the three centers $0$, $-\gamma$ and $\gamma$
([lines 135–137](../Edition/P/Zeta/S/ShiftedTargetTransformBounds.lean#L135-L137)).
The constant $C$ is the sum of the three one-center constants, each replaced by its maximum with $0$, so $C$ is nonnegative
([line 138](../Edition/P/Zeta/S/ShiftedTargetTransformBounds.lean#L138)).
The integrand splits into the three one-center terms, since $1/(1+t^2)$, $1/(1+(t+\gamma)^2)$ and $1/(1+(t-\gamma)^2)$ are the Cauchy kernels at those centers
([lines 142–152](../Edition/P/Zeta/S/ShiftedTargetTransformBounds.lean#L142-L152)).
Continuity of the spectral weight gives measurability of each term
([lines 139–141](../Edition/P/Zeta/S/ShiftedTargetTransformBounds.lean#L139-L141)).
The integral of the sum is the sum of the integrals, each term is bounded by its one-center constant, and the three bounds add back up to $C$
([lines 153–164](../Edition/P/Zeta/S/ShiftedTargetTransformBounds.lean#L153-L164)).
The bound holds for every record index and every shift $0<\delta\le1$, which is what the spectral comparison consumes.

**The Poisson kernel limit (`P.M71923`).** The limit lemma is
[`tendsto_local_poisson_integral`](../Edition/P/Zeta/L/LocalPoissonKernelLimit.lean#L126-L128).
For a continuous $h$ and a fixed radius $r>0$, the integral of $\delta/(\delta^2+s^2)$ times $h(s)$ over $[-r,r]$ tends to $\pi h(0)$ as $\delta$ decreases to $0$.
The proof writes $h(s)$ as $h(0)$ plus the difference $h(s)-h(0)$
([lines 130–139](../Edition/P/Zeta/L/LocalPoissonKernelLimit.lean#L130-L139)).
The constant part needs the kernel integral alone.
An antiderivative is $\arctan(s/\delta)$, so the integral over $[-r,r]$ is $2\arctan(r/\delta)$
([lines 31–43](../Edition/P/Zeta/L/LocalPoissonKernelLimit.lean#L31-L43)).
As $\delta$ decreases to $0$, $r/\delta$ grows without bound and $2\arctan(r/\delta)$ tends to $\pi$
([lines 45–54](../Edition/P/Zeta/L/LocalPoissonKernelLimit.lean#L45-L54)).
The difference part tends to $0$
([lines 56–58](../Edition/P/Zeta/L/LocalPoissonKernelLimit.lean#L56-L58)).
Close to $0$, continuity keeps $|h(s)-h(0)|$ small, and the integral of the kernel over the whole interval is at most $\pi$.
Away from $0$, the kernel is at most $\delta/\eta^2$ for the chosen cutoff $\eta$, while $h(s)-h(0)$ stays bounded on the compact interval.
The proof adds the two pointwise bounds and integrates over $[-r,r]$. The contribution from the second bound is at most a constant times $\delta$ and tends to zero
([lines 59–124](../Edition/P/Zeta/L/LocalPoissonKernelLimit.lean#L59-L124)).
Adding the two parts gives the limit $\pi h(0)$
([lines 140–144](../Edition/P/Zeta/L/LocalPoissonKernelLimit.lean#L140-L144)).

**The one-center weight bound (`P.M06283`).** Behind the uniform shifted bound sits
[`exists_uniform_weight_integral_bound`](../Edition/P/Zeta/U/UniformWeightedSpectralIntegrals.lean#L88-L89).
Fix a center $c$.
For every record index $k$ and shift $0<\delta\le1$, it bounds the integral of
$|w_{k,\delta}(t)|/(1+(t-c)^2)$, where $w_{k,\delta}$ is the real part of the logarithmic
derivative on the shifted line.
The bound does not depend on $k$ or $\delta$.
It is the sum over integers $n$ of $3\max(C_0,0)\log(2+|n|)/(1+(n-c)^2)$, where $C_0$
comes from the record bound `D.exists_logDeriv_bound`, cited by statement
([lines 90–99](../Edition/P/Zeta/U/UniformWeightedSpectralIntegrals.lean#L90-L99)).
That series converges
([`summable_log_div_shifted_quadratic`](../Edition/P/Zeta/U/UniformWeightedSpectralIntegrals.lean#L36-L37)).
Far from the origin, $\log(2+|n|)$ grows slower than $|n|^{1/2}$ and $(n-c)^2$ is at
least $|n|^2/4$, so the terms are at most a constant times $|n|^{-3/2}$
([lines 38–86](../Edition/P/Zeta/U/UniformWeightedSpectralIntegrals.lean#L38-L86)).
The integral splits over the unit intervals $(n,n+1]$
([lines 100–107](../Edition/P/Zeta/U/UniformWeightedSpectralIntegrals.lean#L100-L107)).
On one interval the kernel $1/(1+(t-c)^2)$ is at most $3/(1+(n-c)^2)$
([lines 108–122](../Edition/P/Zeta/U/UniformWeightedSpectralIntegrals.lean#L108-L122)).
The record bound controls the integral of $|w_{k,\delta}|$ on that interval by
$\max(C_0,0)\log(2+|n|)$, using continuity of the weight to pass between the two
integral forms
([lines 123–145](../Edition/P/Zeta/U/UniformWeightedSpectralIntegrals.lean#L123-L145)).
Summing over $n$ gives the stated bound.
The three-center bound then applies this at $0$, $-\gamma$ and $\gamma$ and adds.

**The local Poisson comparison (`P.M03918`).** The comparison lemma is
[`integral_le_local_poisson_sum_add_error`](../Edition/P/Zeta/S/SeparatedPoissonIntegralComparison.lean#L18-L29).
It is a general statement about continuous functions $w$, $q$ and $N$ on the real line.
The centers in $S$ are more than $2r$ apart.
Near each center, $w$ differs from $m(c)$ times the Poisson kernel
$\delta/(\delta^2+s^2)$ by at most $M$.
Everywhere, $|q|\le AN$ with $N$ nonnegative, and the absolute integrals of $N$ and
$|w|N$ are finite.
The conclusion bounds $\int wq$ by the sum of the local Poisson integrals, plus $A$
times two errors.
One error is $M$ times the total integral of $N$.
The other is the integral of $|w|N$ outside all the center neighborhoods.
Separation makes the neighborhoods $[c-r,c+r]$ disjoint
([lines 30–44](../Edition/P/Zeta/S/SeparatedPoissonIntegralComparison.lean#L30-L44)).
The size bound on $q$ gives integrability of $wq$ and the pointwise bound
$wq\le A|w|N$ ([lines 45–61](../Edition/P/Zeta/S/SeparatedPoissonIntegralComparison.lean#L45-L61)).
On one neighborhood, shifting the variable to $s=t-c$ and splitting
$w(c+s)q(c+s)$ into the kernel term and the difference term gives the local Poisson
integral plus $AM$ times the integral of $N$ there
([lines 62–95](../Edition/P/Zeta/S/SeparatedPoissonIntegralComparison.lean#L62-L95)).
Summing over the disjoint neighborhoods bounds their total $N$ integral by the total
integral of $N$
([lines 96–116](../Edition/P/Zeta/S/SeparatedPoissonIntegralComparison.lean#L96-L116)).
Outside the neighborhoods, the pointwise bound gives the second error term.
Adding the two parts gives the conclusion.

**The order sum identification (`P.M63710`).** The last identification is
[`order_sum_eq_correlationForm_re`](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L119-L121).
For each record index $k$, take the order of $D_k$ at $1/2+ti$ times the real part of
the diagonal correlation at frequency $t$.
The sum over $k$ equals the real part of the correlation form of the weighted zero
multiplicity $\theta_t$ against the truncated transforms at $t$.
The proof is bookkeeping.
Each real multiple moves inside the real part, and the real part of the sum is the
sum of the real parts
([lines 122–127](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L122-L127)).
Unfolding the diagonal correlation, the correlation form and the weighted zero
multiplicity leaves a triple sum over $k$ and two group elements.
Swapping the order of summation twice aligns the two sides, and each term then
matches by ring normalization
([lines 128–133](../Edition/P/Zeta/G/GroupCorrelationQuadraticForm.lean#L128-L133)).
No estimate enters.
The identity only renames the limit that the local Poisson integrals approach.

## Filling in the removable singularities

`w725925` ([`P.M30959 15–58`](../Edition/P/Zeta/E/EntireIntegerPowerProduct.lean#L20-L63)) uses the meromorphic normal form of the integer product.
Its order at every point is $N(z)$, now nonnegative. Hence the normal form is entire and agrees with the product wherever all factors are nonzero.
For example, $(s-a)^2/(s-a)$ extends with a simple zero at $a$. Equal numerator and denominator orders would instead leave a nonzero value there.
This is why the Lean proof states agreement with the raw product only where the factors are nonzero.

[`P.M29129 178–195`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L190-L207) checks the zero condition and recovers the series identity.
[`P.M20676 49–52`](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L55-L58) transfers that identity back to the original Euler product. Irreducibility removes the remaining power of $s-1$.

## Where the finite-group input is proved

The assemblies in `P.M20676` take the finite-group facts as one hypothesis `hG` of type `characterTheoryInputs` ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L79-L80), `P.M41277 73–74`).
That hypothesis is discharged upstream.
`bundled_inputs_hold` (`w246187`) proves it by naming one theorem for each of its eight components ([the bundle](../Edition/P/Zeta/G/GroupInputBundle.lean#L26-L27), `P.M58902 21–22`).
The call that proves the holomorphy statement passes this theorem as `hG` ([`artin_holomorphy_of_bound`](../Edition/P/Zeta/C/ClassicalZeroFreeImplications.lean#L38-L42), `P.M18124 25–29`).

The eight components and their theorems, in order:

1. **[`monomialDecomposition`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L35-L39):** every character is an integer combination of characters induced from one-dimensional characters of subgroups ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L35-L39), `P.M41277 29–33`; [`character_eq_int_sum_induced`](../Edition/P/Zeta/C/CharacterInducedLinearDecomposition.lean#L22), `P.M76918 16`).
2. **`characterPositivity`:** a function of positive type pairs with every character to a number with nonnegative real part ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L41-L44), `P.M41277 35–38`; [`positiveType_character_pairing_nonneg`](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L46), `P.M33210 40`).
3. **[`cyclicInducedOrthogonality`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L46-L50):** summed over the characters $\psi$ of the cyclic subgroup generated by $\sigma$, $\overline{\psi(\sigma)}\operatorname{Ind}\psi(g)$ gives the order of the centralizer of $\sigma$ if $g$ is conjugate to $\sigma$, and $0$ otherwise ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L46-L50), `P.M41277 40–44`; [`cyclic_orthogonality_holds`](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L105), `P.M16789 99`).
4. **[`inducedPowerSum`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L52-L55):** the characters induced from the powers $\psi^j$, for $j$ below the order of $\psi$, add up to the character induced from the trivial character of $\ker\psi$ ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L52-L55), `P.M41277 46–49`; [`sum_induced_powers_eq_induced_ker`](../Edition/P/Zeta/I/InducedPowerSumKernel.lean#L20), `P.M65693 15`).
5. **[`inducedCharacterAverage`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L57-L59):** the average of $\operatorname{Ind}\psi$ over the group is $1$ if $\psi$ is trivial and $0$ otherwise ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L57-L59), `P.M41277 51–53`; [`averageInducedCharacter_eq_ite`](../Edition/P/Zeta/A/AverageInducedLinearCharacter.lean#L19), `P.M05021 14`).
6. **`characterAverageInvariants`:** the average of a character is the dimension of the invariant subspace ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L61-L64), `P.M41277 55–58`; [`averageCharacter_eq_invariantsDim`](../Edition/P/Zeta/A/AverageCharacterInvariants.lean#L19), `P.M03761 14`).
7. **[`involutionCharacterSplit`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L66-L69):** for $c$ with $c^2=1$ there are natural numbers $a,b$ with $\chi(1)=a+b$, $\chi(c)=a-b$ and $a$ at least the invariant dimension ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L66-L69), `P.M41277 60–63`; [`involution_character_decomp`](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L21), `P.M75350 16`).
8. **`inducedRepresentationExists`:** a representation of a subgroup has an induced representation with the induced character and the same invariant dimension ([definition](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L71-L77), `P.M41277 65–71`; [`inducedRepresentationExists_holds`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L184-L188), `P.M30687 178–182`).

### Proof trace: the monomial decomposition (`P.M76918`)

The first component, `character_eq_int_sum_induced` (`w200920`), combines two cited inputs with one short identity ([the proof](../Edition/P/Zeta/C/CharacterInducedLinearDecomposition.lean#L22-L43), `P.M76918 16–37`). The first input writes the constant function $1$ on $G$ as an integer combination $\sum_i a_i\operatorname{Ind}_{H_i}^G 1$ of characters induced from trivial characters of quasi-elementary subgroups $H_i$ ([`exists_inducedTrivial_combination_eq_one`](../Edition/P/Zeta/T/TrivialCharacterInductionSpan.lean#L118-L120), `P.M77420 111–113`). A quasi-elementary group has a normal cyclic subgroup of order prime to some prime $p$ whose index is a power of $p$ ([definition](../Edition/P/Zeta/I/InducedCharacterPredicates.lean#L24-L26), `P.M55825 18–20`). The second input says that every character of a quasi-elementary group is an integer combination of characters induced from one-dimensional characters of its subgroups ([`character_monomial_of_quasiElementary`](../Edition/P/Zeta/Q/QuasiElementaryMonomialCharacters.lean#L87-L89), `P.M91716 81–83`).

The identity is [`character_mul_induced_one`](../Edition/P/Zeta/I/InducedCharacterProjectionIdentity.lean#L19-L29) (`P.M79939 14–24`): $\chi\cdot\operatorname{Ind}_H^G 1=\operatorname{Ind}_H^G(\chi|_H)$. Since $\chi$ is a class function, $\chi(x^{-1}gx)=\chi(g)$ for every $x$. So multiplying the induction formula for $\operatorname{Ind}_H^G 1$ by $\chi(g)$ term by term gives the induction formula for $\chi|_H$.

Multiplying $\chi$ by the combination for $1$ and applying the identity to each term gives $\chi=\sum_i a_i\operatorname{Ind}_{H_i}^G(\chi|_{H_i})$ ([lines 25–34](../Edition/P/Zeta/C/CharacterInducedLinearDecomposition.lean#L25-L34)). Each restriction $\chi|_{H_i}$ is a character of the quasi-elementary group $H_i$, so it is an integer combination of induced one-dimensional characters. Inducing that combination from $H_i$ to $G$ keeps its form, by transitivity of induction: a character induced from $K\le H_i$ and then to $G$ is the character induced from $K$ viewed inside $G$ ([`isIntCombInducedLinear.inducedFunction2`](../Edition/P/Zeta/I/InductionTransitivity.lean#L125-L126), `P.M34343 117–118`). The integer combination over $i$ then keeps the same form ([lines 35–43](../Edition/P/Zeta/C/CharacterInducedLinearDecomposition.lean#L35-L43)).

### Proof trace: summing the induced powers (`P.M65693`)

The fourth component, `sum_induced_powers_eq_induced_ker` (`w006355`), sets $n=\operatorname{ord}(\psi)$. This is positive because $h^{|H|}=1$ for each $h\in H$, hence $\psi^{|H|}=1$. Each value $\psi(h)$ is an $n$-th root of unity. Its geometric sum over $0\le j<n$ is $n$ on $\ker\psi$ and zero elsewhere ([the order and geometric sum](../Edition/P/Zeta/I/InducedPowerSumKernel.lean#L22-L37), `P.M65693 17–32`).

The proof counts $\sum_{h\in H}\sum_{j<n}\psi(h)^j$ twice. The geometric sum gives $n|\ker\psi|$ ([counting by group elements](../Edition/P/Zeta/I/InducedPowerSumKernel.lean#L51-L58), `P.M65693 46–53`). In the opposite order, only $j=0$ contributes: every power with $0<j<n$ is a nontrivial character, whose sum over $H$ is zero by `sum_hom_units_eq_zero`. Thus the double sum is $|H|$, giving $n|\ker\psi|=|H|$ ([counting by character powers](../Edition/P/Zeta/I/InducedPowerSumKernel.lean#L38-L69), `P.M65693 33–64`).

Write $K$ for the image of $\ker\psi$ under the inclusion $H\hookrightarrow G$. It has the same cardinality as the kernel ([the kernel in the ambient group](../Edition/P/Zeta/I/InducedPowerSumKernel.lean#L70-L76), `P.M65693 65–71`). Now fix $g$ and exchange the sum over powers with the sum over conjugating elements $x$. For each $x$, the powers contribute $n$ if $x^{-1}gx\in K$ and zero otherwise, including when the conjugate is outside $H$. The induction formula divides by $|H|$, so the factor becomes $n/|H|=1/|K|$. This is exactly the normalization for $\operatorname{Ind}_K^G 1$ ([the pointwise sum and normalization](../Edition/P/Zeta/I/InducedPowerSumKernel.lean#L77-L94), `P.M65693 72–89`).

The off-critical-line proof uses this identity as its `inducedPowerSum` hypothesis to group the completed factors associated with the powers of $\psi$ ([grouping the completed factors](../Edition/P/Zeta/C/CompletedInducedZerosOnLine.lean#L53-L55), `P.M73415 41–43`).

### Proof trace: characters pass the positive-type test (`P.M33210`)

The second component, `positiveType_character_pairing_nonneg` (`w081724`), shows that $\operatorname{Re}\sum_g\theta(g)\chi(g)\ge0$ for a function $\theta$ of positive type and the character $\chi$ of any finite-dimensional representation $\rho$ ([the proof](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L46-L91), `P.M33210 40–85`). It writes $M(g)$ for the matrix of $\rho(g)$ in a fixed basis, so that $M(gh)=M(g)M(h)$, $M(1)=1$ and $\chi(g)=\operatorname{tr}M(g)$ ([lines 48–57](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L48-L57), `P.M33210 42–51`). No unitarity is assumed.

Put $P=\sum_\tau M(\tau)M(\tau)^*$. Each $M(\tau)$ is invertible, with inverse $M(\tau^{-1})$, so each summand is positive definite, and so is $P$ ([lines 58–66](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L58-L66), `P.M33210 52–60`). Its inverse is positive semidefinite, hence a sum $P^{-1}=\sum_k v_kv_k^*$ ([lines 67–68](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L67-L68), `P.M33210 61–62`). Set $\varphi_{k,j}(\tau)=(v_k^*M(\tau))_j$. Inserting $PP^{-1}=1$ into $\operatorname{tr}M(\sigma)$ and expanding both sums gives

$$
\operatorname{tr}M(\sigma)=\sum_{k,j}\sum_\tau\varphi_{k,j}(\sigma\tau)\overline{\varphi_{k,j}(\tau)}
$$

([`key`](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L69-L81), `P.M33210 63–75`). The two matrix identities used there are [`trace_mul_rankOne`](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L23-L29), $\operatorname{tr}(A\,xx^*)=x^*Ax$ (`P.M33210 17–23`), and [`sum_vecMul_conj_eq_dotProduct`](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L31-L41), which turns $v^*AB\,B^*v$ into a sum over coordinates (`P.M33210 25–35`). Multiplying by $\theta(\sigma)$, summing over $\sigma$ and exchanging the sums writes the pairing as a sum over $(k,j)$ of the expressions that the positive-type condition makes nonnegative in real part, one for each $\varphi_{k,j}$ ([lines 82–91](../Edition/P/Zeta/C/CharacterPairingPositivity.lean#L82-L91), `P.M33210 76–85`). A worked note with a Lean replay of the same argument is in [`Notes/CharacterPairingPositivity`](../Notes/CharacterPairingPositivity/README.md).

### Proof trace: averaging an induced linear character (`P.M05021`)

The fifth component, `averageInducedCharacter_eq_ite` (`w400534`), starts with the [induction formula](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L26-L30) (`P.M41277 20–24`): for each $g$ it sums $\psi(x^{-1}gx)$ over $x\in G$ for which $x^{-1}gx\in H$, and divides by $|H|$.
To average over $g$, fix $x$ and reindex $g$ by the bijection $g\mapsto x^{-1}gx$. Terms outside $H$ are zero, so the inner sum is $\sum_{h\in H}\psi(h)$, independent of $x$ ([reindexing](../Edition/P/Zeta/A/AverageInducedLinearCharacter.lean#L23-L34), `P.M05021 18–29`).

If $\psi=1$ that subgroup sum is $|H|$. Otherwise the composition with $\mathbb C^\times\to\mathbb C$ is still nontrivial, since the inclusion of units is injective; the library lemma `sum_hom_units_eq_zero` makes the sum vanish ([subgroup sum](../Edition/P/Zeta/A/AverageInducedLinearCharacter.lean#L35-L45), `P.M05021 30–40`).
After exchanging the sums, the $|G|$ equal inner sums cancel the $1/|G|$ from the average. The remaining $1/|H|$ makes the trivial case $1$ and leaves the nontrivial case $0$ ([normalization](../Edition/P/Zeta/A/AverageInducedLinearCharacter.lean#L46-L53), `P.M05021 41–48`).

In the number-field assembly, [`average_induced_combination`](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L43-L54) (`P.M29129 31–42`) averages the integer combination for $\chi$ term by term. It keeps exactly the coefficients $n_i$ with $\psi_i=1$. The assembly identifies this sum with $m$ using its hypothesis `hm` ([identifying the trivial coefficients](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L136-L138), `P.M29129 124–126`).

### Proof trace: orthogonality for a cyclic subgroup (`P.M16789`)

The third component, `cyclic_orthogonality_holds` (`w305324`), fixes $\sigma$ and $g$ and works in $H=\langle\sigma\rangle$, a finite abelian group. Its complex characters form a finite set, and $|H|$ is nonzero in $\mathbb C$ ([the setup](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L106-L109), `P.M16789 100–103`).

Two facts about the characters of a finite abelian group $H$ come first. Each value satisfies $\psi(h)^{|H|}=1$, so it has norm one and its conjugate is its inverse. Hence $\overline{\psi(a)}\psi(b)=\psi(a^{-1}b)$ ([norm one and conjugation](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L40-L48), `P.M16789 34–42`).
The sum of $\psi(k)$ over all characters is $|H|$ at $k=1$, because $H$ has exactly $|H|$ characters ([counting characters](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L31-L33), `P.M16789 25–27`). At $k\ne1$, Mathlib supplies a character $\varphi$ with $\varphi(k)\ne1$. Multiplying by $\varphi$ permutes the characters, so the sum $S$ satisfies $S=\varphi(k)S$ and must vanish ([the identity test](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L50-L68), `P.M16789 44–62`).
Together these make $\sum_\psi\overline{\psi(s)}\psi(h)$ equal to $|H|$ when $h=s$ and $0$ otherwise ([the equality test](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L70-L75), `P.M16789 64–69`).

The step `key` applies the equality test with $s=\sigma$ to each conjugate $x^{-1}gx$. When the conjugate lies in $H$, the weighted sum over $\psi$ is $|H|$ exactly when $x^{-1}gx=\sigma$. When it lies outside $H$, the induction formula contributes $0$, and the conjugate cannot be $\sigma$ because $\sigma\in H$ ([`key`](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L110-L128), `P.M16789 104–122`).

The assembly unfolds the [induction formula](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L26-L30) (`P.M41277 20–24`), moves the factor $|H|^{-1}$ in front of each term, and exchanges the sum over characters with the sum over $x\in G$. By `key`, the inner sum is $|H|$ for each $x$ with $x^{-1}gx=\sigma$ and $0$ for every other $x$. The $|H|$ cancels the normalization, leaving the number of such $x$ ([the assembly](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L129-L135), `P.M16789 123–129`).

[`card_conjugators_eq`](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L79-L103) (`w625770`) counts them. If $g=c\sigma c^{-1}$, the map $x\mapsto c^{-1}x$ sends them bijectively to the centralizer of $\sigma$, with inverse $y\mapsto cy$. If $g$ is not conjugate to $\sigma$, no $x$ qualifies ([counting conjugators](../Edition/P/Zeta/F/FiniteAbelianCharacterOrthogonality.lean#L79-L103), `P.M16789 73–97`). The [note on this theorem](../Notes/CyclicCharacterOrthogonality/README.md) gives the same argument with its replay table.

The log-derivative construction uses the identity in [`character_inversion_class_function`](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L101-L143) (`w283381`) to recover $D(\sigma)$ for a function $D$ that is constant on the conjugacy class of $\sigma$. For each $g$, the weighted sum is zero unless $g$ is conjugate to $\sigma$, and then $D(g)=D(\sigma)$ ([the support step](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L106-L117), `P.M78042 100–111`). The [note on that recovery](../Notes/CyclicClassFunctionInversion/README.md) explains the rest of its proof.

### Proof trace: a character average counts invariants (`P.M03761`)

The sixth component, `averageCharacter_eq_invariantsDim` (`w641140`), takes the trace of the averaging operator $P=|G|^{-1}\sum_{g\in G}\rho(g)$ on a finite-dimensional complex representation $V$. Lean first makes $|G|$ invertible in $\mathbb C$ because the finite group is nonempty. The imported `Representation.isProj_averageMap` identifies $P$ as a projection onto $V^G$: left multiplication permutes the summands, so $P$ lands in the invariants, and every invariant vector is fixed by $P$. The projection trace lemma therefore replaces $\dim V^G$ by $\operatorname{tr}(P)$ ([the averaging projector](../Edition/P/Zeta/A/AverageCharacterInvariants.lean#L19-L23), `P.M03761 14–18`).

Unfolding `Representation.averageMap` and `GroupAlgebra.average` exposes the scalar and the finite sum. Linearity of trace gives $\operatorname{tr}(P)=|G|^{-1}\sum_g \operatorname{tr}(\rho(g))$, which is the claimed character average by the definition of `Representation.character` ([expanding the trace](../Edition/P/Zeta/A/AverageCharacterInvariants.lean#L24-L25), `P.M03761 19–20`).

This supplies `hm` in the main proof: apply the identity to the induced representation $\rho'$ of $\operatorname{Gal}(M/\mathbb Q)$, rewrite its character using `hRestrict`, and use `hdim` to identify its invariant dimension with the invariant dimension $m$ of the original $\rho$ ([identifying the invariant dimension](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L48-L51), `P.M20676 42–45`). Together with the preceding trace, this explains why the signed sum of the trivial-character coefficients is the exponent $m$.

### Proof trace: the induced representation (`P.M30687`)

In this subsection $G$ is any finite group, $H$ is any subgroup, and $\tau$ is a representation of $H$ on a complex vector space $W$ ([the variables](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L68-L69), `P.M30687 62–63`).
The assembly applies the result to $\operatorname{Gal}(M/\mathbb Q)$ and its subgroup fixing $K$ ([the application](../Edition/P/Zeta/I/InductionFromGaloisFixingSubgroups.lean#L66), `P.M53769 61`).

**The space and the action.**
Let $E$ be the space of functions $f\colon G\to W$ with $f(hx)=\tau(h)f(x)$ for all $h\in H$ and $x\in G$ ([`equivariantSpace`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L71-L81), `P.M30687 65–75`).
Right translation $R_g$ sends $f$ to the function $x\mapsto f(xg)$ ([`rightTranslate`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L83-L86), `P.M30687 77–80`).
It preserves $E$, because the condition acts on the left of $x$ and the translation on the right ([`rightTranslate_mem`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L117-L123), `P.M30687 111–117`).
The induced representation is $g\mapsto R_g$ restricted to $E$ ([`inducedRep`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L125-L134), `P.M30687 119–128`).
Its two group laws reduce to $x\cdot1=x$ and $x(g_1g_2)=(xg_1)g_2$.

**A projection onto $E$.**
For any $f\colon G\to W$ define ([`subgroupEquivariantAverage`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L88-L95), `P.M30687 82–89`)

$$
(Pf)(x)=\frac1{|H|}\sum_{h\in H}\tau(h^{-1})f(hx).
$$

Then $Pf$ lies in $E$.
Replacing $x$ by $kx$ and reindexing the sum by $h\mapsto hk^{-1}$ moves $\tau(k)$ outside the sum ([`averageProj_mem`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L100-L106), `P.M30687 94–100`).
If $f$ is already in $E$, every summand equals $f(x)$, so $Pf=f$ ([`averageProj_of_mem`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L108-L115), `P.M30687 102–109`).

**Two trace lemmas.**
Let $T$ be an endomorphism of a finite-dimensional space that preserves a subspace $S$.
Let $P$ be an endomorphism that maps into $S$ and fixes every element of $S$.
Then $\operatorname{tr}(T|_S)=\operatorname{tr}(T\circ P)$ ([`trace_restrict_eq_trace_comp_proj`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L34-L42), `P.M30687 28–36`).
The proof writes $T|_S$ as $P$, with codomain $S$, after $T$ on $S$, and then uses $\operatorname{tr}(AB)=\operatorname{tr}(BA)$.
The second lemma computes a trace on a space of functions $I\to W$, for a finite set $I$ and a finite-dimensional $W$, by diagonal blocks ([`trace_pi_eq_sum`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L21-L32), `P.M30687 15–26`):

$$
\operatorname{tr}T=\sum_{i\in I}\operatorname{tr}(p_i\circ T\circ e_i).
$$

Here $e_i$ places a vector at $i$ and $p_i$ evaluates at $i$.
The proof writes $T=\sum_i e_i\circ(p_i\circ T)$ and again uses $\operatorname{tr}(AB)=\operatorname{tr}(BA)$.

**The diagonal blocks.**
Take $T=R_g\circ P$ on all functions $G\to W$.
Its block at $x\in G$ is ([`diag_block_translate_proj`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L136-L146), `P.M30687 130–140`)

$$
p_x\circ R_g\circ P\circ e_x=\frac1{|H|}\sum_{h\in H,\ hxg=x}\tau(h^{-1}).
$$

The value $(P(e_xw))(xg)$ is the average of $\tau(h^{-1})$ applied to $(e_xw)(hxg)$, and $(e_xw)(hxg)$ is $w$ when $hxg=x$ and $0$ otherwise.

**The character.**
[`inducedRep_character`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L148-L161) (`w309825`) states that, when $W$ is finite-dimensional, the character of the induced representation is the induced function of $\operatorname{tr}\tau$ ([statement](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L148-L149), `P.M30687 142–143`).
The first lemma, with the projection $P$, turns the trace on $E$ into $\operatorname{tr}(R_g\circ P)$, and the second lemma turns that into a sum of blocks ([the two rewrites](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L150-L152), `P.M30687 144–146`).
The block formula turns each block trace into a sum over $H$ ([the simplification](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L153-L154), `P.M30687 147–148`).
With the constant taken outside, the whole sum is

$$
\frac1{|H|}\sum_{x\in G}\ \sum_{h\in H,\ hxg=x}\operatorname{tr}\tau(h^{-1}).
$$

The target is a sum over $y\in G$ with $y^{-1}gy\in H$ ([`inducedFunction2`](../Edition/P/Zeta/I/InducedCharacterStatements.lean#L26-L27), `P.M41277 20–21`).
The proof unfolds the target, takes the constant out of the sum, and substitutes $x=y^{-1}$ in the outer sum and $h^{-1}$ for $h$ in the inner sum ([the reindexing](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L155-L159), `P.M30687 149–153`).
The condition becomes $h^{-1}y^{-1}g=y^{-1}$, which holds exactly when $h=y^{-1}gy$ ([`conj_eq_inv_iff`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L58-L66), `P.M30687 52–60`; [its use](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L160), `P.M30687 154`).
A sum over $h\in H$ of terms that vanish unless $h=a$ is the term at $a$ if $a\in H$, and $0$ otherwise ([`sum_ite_eq_mem`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L44-L56), `P.M30687 38–50`; [its use](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L161), `P.M30687 155`).
With $a=y^{-1}gy$ this is the summand of the induced function.

**The invariants.**
A function $f\in E$ fixed by every right translation satisfies $f(xg)=f(x)$ for all $x$ and $g$ ([`invariant_right_translate`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L163-L166), `P.M30687 157–160`).
So $f$ is constant, with value $f(1)$.
That value is fixed by $\tau$: for $h\in H$, $\tau(h)f(1)=f(h)$ because $f\in E$, and $f(h)=f(1)$ because $f$ is invariant.
In the other direction, a vector $w$ fixed by $\tau$ gives the constant function with value $w$, which lies in $E$ and is fixed by every right translation.
The two maps are inverse linear maps between the invariants of the induced representation and the invariants of $\tau$ ([`invariantsEquiv`](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L168-L180), `P.M30687 162–174`).

**The proposition.**
`inducedRepresentationExists_holds` (`w633951`) supplies the space $E$, the representation `inducedRep`, the character formula, and the equality of dimensions that the linear equivalence gives ([statement and proof](../Edition/P/Zeta/I/InducedRepresentationConstruction.lean#L184-L188), `P.M30687 178–182`).
The module structure and the finite dimensionality of $E$ are found by instance search.

### Proof trace: an involution splits a character (`P.M75350`)

The seventh component, `involution_character_decomp` (`w893056`), fixes $c$ with $c^2=1$ and writes $T=\rho(c)$, so that $T^2=1$ ([lines 21–27](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L21-L27), `P.M75350 16–22`). It sets $P=\tfrac12(1+T)$ and $Q=\tfrac12(1-T)$ ([lines 28–33](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L28-L33), `P.M75350 23–28`). Both are idempotent: $T^2=1$ gives $P^2=\tfrac14(1+2T+T^2)=P$, and the same for $Q$ ([lines 34–41](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L34-L41), `P.M75350 29–36`). They add up to $1$ and differ by $T$ ([lines 42–49](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L42-L49), `P.M75350 37–44`).

The trace of an idempotent is the dimension of its range ([lines 50–51](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L50-L51), `P.M75350 45–46`). Write $a$ and $b$ for the dimensions of the ranges of $P$ and $Q$. Taking traces of $1=P+Q$ gives $\chi(1)=a+b$, and taking traces of $T=P-Q$ gives $\chi(c)=a-b$ ([lines 52–55](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L52-L55), `P.M75350 47–50`). An invariant vector $v$ has $Tv=v$, so $Pv=v$ and $v$ lies in the range of $P$. This gives $a\ge\dim V^G$ ([lines 56–59](../Edition/P/Zeta/I/InvolutionCharacterSplitting.lean#L56-L59), `P.M75350 51–54`).

[`artin_factorization_of_inputs`](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L40-L45) (`w347739`, `P.M05175 35–40`) unpacks this component as `hInv` and applies it to the induced representation $\rho'$ of $\operatorname{Gal}(M/\mathbb Q)$ and an involution $\tau$. After the rewrites by `hRestrict`, $(\chi(1)+\chi(\tau))/2$ and $(\chi(1)-\chi(\tau))/2$ become the natural numbers $a$ and $b$, named `gammaExp` and `shiftedGammaExp` there, and `hdim` turns the last bound into $a\ge\dim$ of the invariants of the original $\rho$ ([the step `hN`](../Edition/P/Zeta/A/ArtinInflationAndRiemannInputs.lean#L50-L59), `P.M05175 45–54`).

## Line-anchored passage translations

<!-- passage-translation:start -->
The two passages below are translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in project-zeros,
recoverable byte-for-byte (SHA-256 checked against the source inventory) with
`python3 scripts/edition.py --restore project-zeros P.Mxxxxx`. No Lean build is claimed
here; the verification is source-level. Renamed counterparts live in the reading edition
and are cited as `Edition/...lean:a–b`.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w725925` | `P.M30959:15–18` | `theorem w725925 {ι : Type} [Fintype ι] (F : ι → ℂ → ℂ) (n : ι → ℤ)` | entire continuation of an integer-power product with nonnegative total order |
| `w203289` | `P.M30959:16` | `∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0` | each factor is nonzero on the half-plane $\Re s>1$ |
| `w472461` | `P.M30959:17` | `∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ)` | the total order $N(z)=\sum_i n_i\operatorname{ord}_z(F_i)$ is nonnegative everywhere |
| `w220495` | `P.M30959:36–42` | `meromorphicOrderAt (fun x => F i x ^ n i) z = (n i * (analyticOrderNatAt (F i) z : ℤ) : WithTop ℤ)` | an integer power multiplies the order by its signed exponent |
| `w728137` | `P.M30959:51–52` | `AnalyticAt ℂ (∏ i ∈ Finset.univ, F i ^ n i) s` | the raw product is analytic where every factor is nonzero |
| `v478720` | `P.M98670:21–35` | `structure v478720 (sh : G → ℕ → ℝ) where idx; fn; coef; C; B; ...` | record of entire functions with a prime-power logarithmic-derivative identity |
| `v384309` | `P.M98670:38–39` | `∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) (1 / 2 + γ * I) : ℂ)` | $\theta_\gamma(\sigma)=\sum_k c_{\sigma k}\operatorname{ord}_{1/2+i\gamma}(D_k)$ |
| `w959766` | `P.M41277:26–27` | `∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)).re` | positive-definiteness of $\theta$ against all autocorrelations |
| `w897420` | `P.M41277:35–38` | `w959766 θ → 0 ≤ (∑ g : G, θ g * ρ.character g).re` | positivity transfers to the pairing with any character |
| `w780900` | `P.M41277:23–24` | `w376962 H (fun h => (ψ h : ℂ)) g` | the induced character $\operatorname{Ind}_H^G\psi$ |
| `w184098` | `P.M71019:22–23` | `theorem v478720.w184098 (D : v478720 sh) (hq : w285283 sh) ... (h0 : ∑ σ : G, D.v384309 0 σ = 0) (γ : ℝ) : w959766 (D.v384309 γ)` | critical-line positivity from the central-value vanishing and the arithmetic estimate |
| `w423961` | `P.M90937:16–24` | `¬ w959766 (D.v384309 γ) → ∃ ψ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ > 0, ...` | failure of positivity produces a bounded test function and a quadratic negative upper bound |
| `target` | `P.M04716:32–33` | `if 0 ≤ u ∧ u ≤ T then u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re) else 0` | the test function $u_0(1+\Re(\psi(\tau)e^{i\gamma u}))/(u_0+u)$ on $[0,T]$ |
| `w089582` | `P.M04716:35–36` | `u0 * Real.log (1 + T / u0)` | the scale $R=u_0\log(1+T/u_0)$ |
| `w229162` | `P.M04716:26–30` | `∑ p ... ∑ j ... Real.log p * Real.exp (-(δ * j * Real.log p)) * ...` | damped prime-power sum with Frobenius weights `sh` |
| `w334233` | `P.M04716:23–24` | `fun τ u => Real.exp (u / 2) * F τ u` | the damping $e^{u/2}$ moving the critical line to the imaginary axis |
| `w553128` | `P.M04716:19–21` | `∀ τ, Measurable (F τ) ∧ BoundedVariationOn (F τ) (Set.Icc 0 T) ∧ ...` | admissibility: measurable, bounded variation, supported on $[0,T]$ |
| `w857576` | `P.M04716:16–17` | `∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)` | truncated Fourier transform $\widehat F_T(t)$ |
| `w874905` | `P.M04716:46–47` | `∑ k, ∫ t : ℝ, D.v668546 k δ t * (D.v137121 T k F F t).re` | the logarithmic-derivative integral along $\Re s=1/2+\delta$ |
| `w172219` | `P.M04716:49–50` | `∑ k, ∫⁻ t, ENNReal.ofReal (\|D.v668546 k δ t\| * ∑ τ, ‖w857576 T (F τ) t‖ ^ 2)` | error lintegral controlled by squared Fourier norms |
| `w502354` | `P.M04716:52–53` | `∑ k, ∑ σ : G, ‖D.coef σ k‖` | total coefficient norm, nonnegative by construction |
| `w809984` | `P.M50667:102–109` | `w229162 sh 0 T δ (w334233 F) = ... - 1 / (2 * Real.pi) * D.w874905 T δ F` | the explicit identity: the damped prime sum **subtracts** the log-derivative integral |
| `w789340` | `P.M32764:21–37` | `∃ C0 > 0, ∀ m β, 4 ≤ m → ... ∃ K0 A C1, ∀ ε δ ..., ∃ T ≥ ..., ∃ F ...` | quantifier package supplying admissible test data at arbitrarily large $T$ |
| `v490586` | `P.M28572:16–19` | `(analyticOrderNatAt F (1 / 2 + γ * I) : ℂ) = ∑ g, D.v384309 γ g * w780900 H ψ g` | bridge: orders of induced-character factors are pairings with $\theta_\gamma$ |
| `w991658` | `P.M29129:87–95` | `... (hE : ∀ D, ∑ σ, D.v384309 0 σ = 0 → ... → ∀ γ, w959766 (D.v384309 γ)) ...` | assembly: nonnegative total order everywhere, then the entire continuation |
| `w113187` | `P.M29129:24` | `(k : ℂ) = z → 0 ≤ z.re → 0 ≤ k` | an integer with nonnegative real part is nonnegative |

### Passage 1: the meromorphic normal form is entire (`P.M30959:15–58`)

Exact statement, in namespace `w920300.w930170` (`P.M30959:11`), with hypotheses named as in the source (`P.M30959:15–18`):

```lean
theorem w725925 {ι : Type} [Fintype ι] (F : ι → ℂ → ℂ) (n : ι → ℤ)
    (hF : ∀ i, Differentiable ℂ (F i)) (w203289 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0)
    (w472461 : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, (∀ i, F i s ≠ 0) → f s = ∏ i, F i s ^ n i
```

No hypothesis is added or dropped: the index type is finite, the factors are entire, they are nonzero somewhere on $\Re s>1$ (the proof uses only $s=2$), and the signed total order is nonnegative at **every** complex point. The conclusion asserts agreement with the raw product only where all factors are nonzero, because Lean's `zpow` evaluates $0^{-1}=0$ and the raw value at a zero can differ from the analytic extension.

Proof walk-through, anchored to the restored source:

1. Differentiability gives analyticity on all of `Set.univ` (`P.M30959:20`).
2. Every order is finite: if `analyticOrderAt (F i) z = ⊤`, the identity principle on the preconnected universe forces `F i ≡ 0`, contradicting `w203289` at `s = 2` (`P.M30959:21–26`). This is the only place the half-plane hypothesis is used.
3. Each integer power is meromorphic, and so is the product `g` (`P.M30959:27–30`).
4. The witness is the meromorphic normal form `toMeromorphicNFOn g Set.univ`; its order at each point equals the order of `g`, because the normal form agrees with `g` off a discrete set (`P.M30959:31–35`).
5. The signed-order computation `w220495` rewrites `meromorphicOrderAt (F i ^ n i) z` as `n i * analyticOrderNatAt (F i) z`, using finiteness from step 2 (`P.M30959:36–42`).
6. Summing over the finite product and casting `w472461` into `WithTop ℤ` gives `0 ≤ meromorphicOrderAt g z`; a meromorphic function in normal form with nonnegative order is analytic, hence differentiable (`P.M30959:43–49`).
7. Where every factor is nonzero, the raw product is analytic (`w728137`), so the normal form equals it pointwise (`P.M30959:50–58`).

The reading edition names this theorem `exists_entire_prod_zpow`, with `w203289` renamed `hNonvanish8` and `w472461` renamed `hOrderNonneg8` (`P.M30959:16–17`); the type is unchanged (`Edition/P/Zeta/E/EntireIntegerPowerProduct.lean:20–23`). A standalone teaching proof and definitional-equality check already exist in [ArtinHolomorphy/](../ArtinHolomorphy/README.md).

In the assembly, the nonnegativity hypothesis is exactly the output of the critical-line argument: `w991658` (`P.M29129:87`) builds `w472461` by cases on `z.re = 1/2` (`P.M29129:134–136`), then applies `w725925` (`P.M29129:178`).

### Passage 2: critical-line positivity by contradiction (`P.M71019:22–149`, `P.M50667:102–109`)

The record `v478720` packages the analytic input (`P.M98670:21–35`):

```lean
structure v478720 (sh : G → ℕ → ℝ) where
  idx : Type
  [fin : Fintype idx]
  fn : idx → ℂ → ℂ
  coef : G → idx → ℂ
  C : ℝ
  B : ℝ
  w112260 : ∀ k, Differentiable ℂ (fn k)
  w566979 : ∀ k s, 1 / 2 < s.re → fn k s ≠ 0
  w127987 : ∀ k s, 0 ≤ s.re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  w611589 : ∀ σ k, coef σ⁻¹ k = starRingEnd ℂ (coef σ k)
  w930249 : ∀ σ s, 1 < s.re → HasSum (w150584 sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))
```

The last field is the prime-power identity: for $\Re s>1$ the weighted prime-power series `w150584` (`P.M98670:16–20`) sums to the pole term $1/(|G|(s-1))$ minus the coefficient-weighted logarithmic derivatives. The coefficients are conjugate-symmetric under inversion (`w611589`, `P.M98670:32`), the functions are entire, nonzero on $\Re s>1/2$, of polynomial growth on $\Re s\ge0$, and bounded below on $\Re s=2$. The order pairing is `v384309` (`P.M98670:38–39`).

The series is [`frobeniusPowerTerm`](../Edition/P/Zeta/F/FrobeniusLogDerivativeData.lean#L22-L25) in the reading edition.
A term is zero unless $p$ is prime and $j\ge1$.
Otherwise it is $\log p$ times the sum of the shares $sh\ c\ p$ over $c^j=\sigma$, times $p^{-js}$.
Summability for $\Re s>1$ is [`summable_frobeniusPowerTerm`](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L75-L115) (`P.M90468:70–110`).
Each term has norm at most $2N(\log p)p^{-\Re s}2^{-j}$, where $N$ is the order of the Galois group.
The shares lie in $[0,1]$ ([share bounds](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L20-L39), `P.M90468:15–34`), so the share sum over $c^j=\sigma$ is at most $N$.
The power bound $p^{-j\Re s}\le2p^{-\Re s}2^{-j}$ is [the geometric estimate](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L58-L71) (`P.M90468:53–66`).
The majorant is summable as a product: $\sum_n(\log n)n^{-\Re s}$ converges ([logarithmic factor](../Edition/P/Zeta/F/FrobeniusShareSeriesBounds.lean#L41-L56), `P.M90468:36–51`) and the factor in $j$ is geometric.
`Summable.of_norm_bounded` then gives summability of the prime-power terms.
In the construction, the field is filled at `P.M78042:287–327` ([field proof](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L293-L333)).
`convert` with the `HasSum` form of `summable_frobeniusPowerTerm` reduces the field to identifying the sum value (`P.M78042:290–291`).
For each character of the cyclic subgroup generated by $\sigma$, the logarithmic derivative is the trivial character indicator divided by $s-1$ minus a sum of Frobenius log series weighted by the induced character (`P.M78042:298–306`).
Character inversion over that subgroup then collects the pole term and the coefficient-weighted logarithmic derivatives, and `field_simp` with `ring` closes the identity (`P.M78042:307–327`).
The inversion needs the function it recovers to be constant on the conjugacy class of $\sigma$. For the Frobenius log series this is [`frobeniusLogSeries_conj_invariant`](../Edition/P/Zeta/R/RamifiedCorrectionForFrobeniusSeries.lean#L147-L168) (`w889552`), proved term by term ([the series transport](../Edition/P/Zeta/R/RamifiedCorrectionForFrobeniusSeries.lean#L147-L168), `P.M55677:141–162`).
In the $(p,j)$ term for $\tau\sigma\tau^{-1}$, it reindexes the $c$ with $c^j=\tau\sigma\tau^{-1}$ by $c\mapsto\tau^{-1}c\tau$. This lands on the $c$ with $c^j=\sigma$, because conjugation commutes with powers.
Each share is unchanged by [`frobeniusShare_conj`](../Edition/P/Zeta/F/FrobeniusShareConjugationInvariance.lean#L20-L38) (`w139192`): $\tau^{-1}$ permutes the primes above $p$ and sends a prime where $\tau c\tau^{-1}$ is an arithmetic Frobenius to one where $c$ is. The denominator of the share does not depend on the element ([the share transport](../Edition/P/Zeta/F/FrobeniusShareConjugationInvariance.lean#L20-L38), `P.M88876:14–32`).
The field proof passes this invariance to `character_inversion_class_function` as its hypothesis on $D$ ([the inversion call](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L328-L329), `P.M78042:322–323`). The [note on this invariance](../Notes/FrobeniusSeriesConjugation/README.md) replays both transports.

The target predicate and the character lemma (`P.M41277:26–27`, `P.M41277:35–38`):

```lean
def w959766 (θ : G → ℂ) : Prop :=
  ∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)).re

def w897420 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (θ : G → ℂ),
    w959766 θ → 0 ≤ (∑ g : G, θ g * ρ.character g).re
```

Exact statement of the passage (`P.M71019:22–23`), for a finite group `G` and weights `sh : G → ℕ → ℝ`:

```lean
theorem v478720.w184098 (D : v478720 sh) (hq : w285283 sh) (w800729 : w883580.w909312 sh)
    (h0 : ∑ σ : G, D.v384309 0 σ = 0) (γ : ℝ) : w959766 (D.v384309 γ)
```

The hypotheses are: the record `D`; the arithmetic estimate `hq` (the weighted correlation bound `w285283`, used at `P.M71019:22`); the weight-normalization input `w800729`; and the central-value vanishing `h0`, which the assembly obtains from the nonvanishing of the Riemann zeta function at $1/2$ (`P.M29129:106–118`). The conclusion is positivity of $\theta_\gamma$ for **every** real $\gamma$, not merely nonnegativity of the single pairing with $\chi$.

The explicit identity that fixes the sign (`P.M50667:102–109`), for admissible `F` and $0<\delta\le1/4$:

```lean
theorem v478720.w809984 (D : v478720 sh) (w800729 : w883580.w909312 sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : w553128 T F) :
    w229162 sh 0 T δ (w334233 F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.w874905 T δ F
```

The damped prime-power sum equals a product of two damped integrals, plus a pole-term integral with a **positive** sign, **minus** the logarithmic-derivative integral `w874905` (`P.M04716:46–47`) divided by $2\pi$. This subtraction is why a negative upper bound on `w874905` forces the prime sum to be large, and it is the only place the sign of the order enters the arithmetic.

**The prime sum on the line $\Re s=2$.** For the explicit formula, take $0<\delta\le1/4$ and put $b=1/2+\delta$ and $c=2-b$. Thus $1/2<b<1$, so moving from $2$ to $b$ crosses the pole at $1$. The [prime-power series](../Edition/P/Zeta/P/PrimePowerCorrelationSums.lean#L109-L113) (`P.M16257 103–107`) writes the damped sum as a `HasSum` over $(p,j)$: multiply `frobeniusPowerTerm` at $b$ by the shifted correlation at $y=j\log p$, then sum over $\sigma$. The theorem [`hasSum_eq_vertical_integral`](../Edition/P/Zeta/P/PrimeSumAsVerticalIntegral.lean#L21-L27) (`P.M83333 14–20`) gives a second value for that same series.

For $f$ on $[0,T]$ write $\mathcal Lf(z)=\int_0^T f(u)e^{zu}\,du$ ([`truncatedLaplace`](../Edition/P/Zeta/T/TruncatedLaplaceCorrelation.lean#L20-L21), `w293982`, `P.M05692 14–15`). The shifted correlation at $y$ is $\sum_\tau\int_0^T F_\tau(u-y)F_{\sigma\tau}(u)\,du$, where $F_\tau$ is `F τ` ([`shiftedCorrelation`](../Edition/P/Zeta/T/TruncatedLaplaceCorrelation.lean#L23-L24), `w061942`, `P.M05692 17–18`). Write $K_\sigma$ for `twistedCorrelationTransform` of $F$, that is $K_\sigma(z)=\sum_\tau\mathcal LF_{\sigma\tau}(z)\,\mathcal LF_\tau(-z)$ ([`twistedCorrelationTransform`](../Edition/P/Zeta/T/TruncatedLaplaceCorrelation.lean#L26-L27), `w996487`, `P.M05692 20–21`). Fourier inversion replaces the shifted correlation at $y$ by the integral of $K_\sigma(c+it)e^{-(c+it)y}$ with the factor $1/(2\pi)$ ([inverting each term](../Edition/P/Zeta/P/PrimeSumAsVerticalIntegral.lean#L103-L124), `P.M83333 96–117`). The exponential converts the factor $p^{-jb}$ to $p^{-j(2+it)}$, since $b+c=2$. Terms outside the prime-power support are zero on both sides ([moving the prime-power weight](../Edition/P/Zeta/P/PrimeSumAsVerticalIntegral.lean#L28-L46), `P.M83333 21–39`).

The norm of each term at $2+it$ is the same as at $2$. These norms are summable in $(p,j)$ by `D.seriesHasSum` at $2$, while $K_\sigma(c+it)$ is integrable in $t$ ([the summable weights](../Edition/P/Zeta/P/PrimeSumAsVerticalIntegral.lean#L47-L60), `P.M83333 40–53`). The proof bounds the integral of each summand's norm by the sum over $\sigma$ of the weights times the corresponding transform's $L^1$ norm. Summing these bounds justifies exchanging the infinite sum and the integral. Now `D.seriesHasSum` at $2+it$ replaces the inner series with the pole term **minus** the weighted logarithmic derivatives ([exchanging sum and integral](../Edition/P/Zeta/P/PrimeSumAsVerticalIntegral.lean#L81-L102), `P.M83333 74–95`).

**Moving the pole term past $s=1$.** For a line of real part $d\ne1$, consider $K_\sigma(d-b+it)/(d-1+it)$. The lemma [`vertical_difference_eq_residue`](../Edition/P/Zeta/V/VerticalLineIntegrals.lean#L145-L151) (`P.M46169 139–145`) says that the integral on a line $d_1>1$ minus the integral on a line $d_0<1$, each divided by $2\pi$, equals $K_\sigma(1-b)$.

Instead of applying a residue theorem, Lean integrates the exponential $e^{-(d-1+it)y}$ on two half-lines. For $d>1$, its integral on $y>0$ is $1/(d-1+it)$; for $d<1$, its integral on $y\le0$ is $-1/(d-1+it)$ ([the half-line kernels](../Edition/P/Zeta/V/VerticalLineIntegrals.lean#L154-L173), `P.M46169 148–167`). The transform is integrable on the vertical line, and the exponential's norm depends only on $y$, so the product is integrable on the product measure ([product integrability](../Edition/P/Zeta/V/VerticalLineIntegrals.lean#L85-L101), `P.M46169 79–95`).

Fubini and Fourier inversion then turn each vertical integral into an integral of the shifted correlation in $y$ ([Fubini and inversion](../Edition/P/Zeta/V/VerticalLineIntegrals.lean#L102-L140), `P.M46169 96–134`). Both sides have the same exponential weight $e^{(1-b)y}$, because $(d-b)-(d-1)=1-b$ ([the common exponent](../Edition/P/Zeta/V/VerticalLineIntegrals.lean#L174-L179), `P.M46169 168–173`). The minus sign from the left-line kernel means that **subtracting** the left-line integral adds its half-line contribution. The two halves make the full correlation integral, which is $K_\sigma(1-b)$ ([joining the half-lines](../Edition/P/Zeta/V/VerticalLineIntegrals.lean#L196-L203), `P.M46169 190–197`).

**Moving the logarithmic derivatives without a residue.** The other part of the integral is handled by [`contour_shift_to_critical_strip`](../Edition/P/Zeta/C/CriticalLineContourShift.lean#L20-L28) (`P.M13286 14–22`). It packages the integrand as a function of $s$: multiply $K_\sigma(s-b)$ by the weighted sum of logarithmic derivatives at $s$, then sum over $\sigma$. The truncated Laplace transforms are entire, while every `D.fn k` is nonzero for $\Re s>1/2$. Since $b>1/2$, the quotients defining the logarithmic derivatives are holomorphic on the closed strip from $b$ to $2$ ([differentiability on the strip](../Edition/P/Zeta/C/CriticalLineContourShift.lean#L30-L51), `P.M13286 24–45`).

Lean proves [vertical integrability](../Edition/P/Zeta/C/CriticalLineContourShift.lean#L52-L66) (`P.M13286 46–60`) separately from uniform decay. For the latter, the two truncated Laplace factors give a bound $A/(1+|y|)^2$ for each $K_\sigma$ ([decay of the transform](../Edition/P/Zeta/C/CriticalLineContourShift.lean#L96-L108), `P.M13286 90–102`). Bounding the logarithmic factor by $B(1+|y|)$ and summing the coefficient norms gives $K/(1+|y|)$ for the whole integrand, uniformly in the real part ([decay of the product](../Edition/P/Zeta/C/CriticalLineContourShift.lean#L109-L145), `P.M13286 103–139`).

The [rectangle argument](../Edition/P/Zeta/V/VerticalContourShift.lean#L30-L75) (`P.M42665 24–69`) sets the boundary integral at heights $\pm R$ to zero. The horizontal integrals vanish in the limit by the uniform bound times the strip width; the truncated vertical integrals converge by integrability. Cancelling the factor $i$ on the vertical sides gives equality of the full line integrals. At the left edge $s=b+it$, the transform argument $s-b$ becomes $it$, but the logarithmic derivatives are still evaluated at $b+it$ ([evaluating at the left edge](../Edition/P/Zeta/C/CriticalLineContourShift.lean#L154-L165), `P.M13286 148–159`).

**Putting the explicit formula together.** In [`primeSumFunctional_explicit_formula`](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L108-L115) (`P.M50667 102–109`), [uniqueness of the series sum](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L116-L121) (`P.M50667 110–115`) identifies the prime sum with the integral on $\Re s=2$. The proof splits the integral into the pole and logarithmic-derivative pieces before moving them separately. In [the complex identity](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L141-L172) (`P.M50667 135–166`), the pole shift adds $\sum_\sigma K_\sigma(1-b)/|G|$ to the pole integral on $\Re s=b$; the logarithmic-derivative integral moves unchanged and retains its minus sign.

For the first two terms, [the transform product](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L49-L64) (`P.M50667 43–58`) sums $K_\sigma(z)$ by reindexing $\sigma\mapsto\sigma\tau$ for each fixed $\tau$. This gives the product of the sum of the truncated Laplace transforms at $z$ and the sum at $-z$. At $z=1-b$, these are the two real integrals with opposite exponential weights. At $z=it$, the sums are complex conjugates, so their product is the squared norm of the Fourier sum. The norm square is real, leaving only the real part of the inverse denominator in the integral ([the residue and the remaining pole integral](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L173-L202), `P.M50667 167–196`).

Finally, Lean interchanges the finite sums over $\sigma$ and $k$ and recognizes the coefficient-weighted transform sum as `D.weightedGroupCorrelation T k F F t`. This correlation is real, so taking the real part of its product with the logarithmic derivative keeps only the real part of that derivative. Integrability lets Lean pass the real part through the integral and recover `D.explicitFormulaPairing T δ F` ([the logarithmic derivative pairing](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L203-L237), `P.M50667 197–231`).

The failure-of-positivity package (`P.M90937:16–24`) turns `¬ w959766 (D.v384309 γ)` into a bounded function `ψ : G → ℂ`, a constant `κ > 0`, and constants `C, T1` such that for all `T ≥ T1` and `1 ≤ u0 ≤ T`, the test function `target γ ψ u0 T` is interval-integrable and, for all sufficiently small positive shifts `δ`,

```lean
D.w874905 T δ (target γ ψ u0 T) ≤ -(κ * w089582 u0 T ^ 2) + C * (w089582 u0 T + u0)
```

with the companion error bound `D.w172219 T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * w089582 u0 T ^ 2)` for `0 < δ ≤ 1` (`P.M90937:22–24`). The upper bound is negative quadratic in $R$ `w089582` (`P.M04716:35–36`) with only linear error.

Proof walk-through of `w184098` (`P.M71019:22`):

1. Assume positivity fails and extract `ψ, κ, C, T1` from `D.w423961` (`P.M71019:24–25`).
2. The quantifier package `w789340` supplies `C0` and, for each integer `m ≥ 4` and tolerance `0 < β ≤ 1/(4m)`, a prime cutoff `K0`, constants `A', C1`, and — for every `0 < ε < 1/8` and `δ > 0` — a time `T` beyond any threshold with an admissible nonnegative `F` decomposing as `target + w047994 + w260135`, whose Fourier transforms obey the two decay bounds and whose truncated prime sum `w417772` is bounded by the product term plus an explicit error (`P.M71019:26`, `P.M32764:21–37`).
3. Fix the numerical constants: `w668633` gives the pole/error coefficient `w145145` (`P.M71019:27`); `w893701` converts `κ`, the coefficient norm `D.w502354` and `C` into the slack constant `w873201` (`P.M71019:28–30`).
   The pole coefficient comes from [`real_kernel_integral_lower_bound`](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L21-L27) (`w668633`, `P.M35945:16–21`).
   It states that one constant works for every $T>0$, every $0<\delta\le1/4$ and every family $F$ with the bounded-variation and support condition.
   The proof takes the constant to be $8\pi$ (line 26).
   At the call site this constant is `groupConstant`, and its bound is `hGroupBound` ([`P.M71019:27`](../Edition/P/Zeta/C/CriticalLineOrderPositivity.lean#L33), originally `w145145` and `w906346`).
   Bounded variation and support make each $F_\tau$ bounded, with $F_\tau$ and $F_\tau^2$ integrable ([lines 28–34](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L28-L34)).
   The sum of the truncated transforms is then the Fourier integral of the summed family $\sum_\tau F_\tau$ ([lines 41–59](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L41-L59)).
   The kernel $\operatorname{Re}(1/(-1/2+\delta+it))$ is nonpositive and at least $-4$, so the negative of the integrand is at most $(4/|G|)$ times the squared norm of that transform ([lines 77–93](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L77-L93)).
   The [Plancherel estimate](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L40) bounds the integral of the squared transform by $2\pi\int(\sum_\tau F_\tau)^2$.
   Cauchy–Schwarz over the group bounds $\int(\sum_\tau F_\tau)^2$ by $|G|$ times the squared-norm sum $\sum_\tau\int_0^T F_\tau^2$ ([lines 62–72](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L62-L72)).
   Multiplying the three factors, $(4/|G|)\cdot2\pi\cdot|G|=8\pi$, gives the stated lower bound ([lines 94–121](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L94-L121)).
   The proof splits on whether the integrand is integrable.
   In the integrable case it negates the integral ([lines 122–123](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L122-L123)).
   In the other case the integral is zero by `integral_undef`, and $8\pi$ times the squared-norm sum is nonnegative ([lines 124–126](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L124-L126)).
   The slack constant comes from [`exists_constant_cross_term_small`](../Edition/P/Zeta/P/ParameterChoiceInequalities.lean#L30-L74) (`w893701`, `P.M45707:20–64`).
   Given $\kappa>0$, a coefficient norm $A\ge0$ and the constant $C$ from the test-function package, it produces a tolerance $\tau>0$ (the witness `w873201`) with this property.
   For every real scale $B$, assume $Z\le\operatorname{ofReal}(CB^2)$ and $Z'\le 2\operatorname{ofReal}(\tau B^2/4)+2\operatorname{ofReal}(\tau B^2/4)$ in the extended nonnegative reals. Here `ENNReal.ofReal` sends negative inputs to zero. Applying `toReal` to both energies gives $A(2\sqrt{ZZ'}+Z')\le\kappa B^2/4$ (`P.M45707:20–23`), where $Z,Z'$ in this inequality denote the real values.
   The proof sets $K=\max(C,0)$ and $s=\min(1,\kappa/(4(A+1)(2\sqrt K+1)))$, then takes the tolerance to be $s^2$ (`P.M45707:24–33`).
   The choice of $s$ gives $s\le1$ and $4s(A+1)(2\sqrt K+1)\le\kappa$ (`P.M45707:28–32`).
   The two energy bounds become $Z\le K B^2$ and $Z'\le s^2B^2$ as real numbers (`P.M45707:35–45`), so $\sqrt{ZZ'}\le\sqrt K\,sB^2$ (`P.M45707:47–55`).
   Since $s\le1$, the coefficient satisfies $A(2\sqrt K\,s+s^2)\le(A+1)s(2\sqrt K+1)\le\kappa/4$ (`P.M45707:56–60`).
   Multiplying by $B^2$ gives the stated bound (`P.M45707:61–64`).
   At the call site $A$ is `D.w502354` and $B$ is the scale $R$ from step 7.
   Step 11 supplies the bound on $Z'$, and the conclusion is the $\kappa R^2/4$ cross term used in step 12.
4. First choose `e2` using `D.w395792` at scale `w873201/(4(C0(1+|γ|))²)`. Next choose an integer `m > max 4 (1/e2)`, so `1/m ≤ e2`. Only now is the second scale `w873201/(4(C0 m)²)` fixed. Use it to choose `e1` (`P.M71019:32–43`).
   The choice uses [`energy_small_of_fourier_decay`](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L149-L152) (`D.w395792`, in `P.M06171`).
   Given a tolerance $\eta>0$, it produces a threshold $\varepsilon_0>0$ with this property.
   For every $0<\varepsilon\le\varepsilon_0$, every $M\ge0$, every $T\in\mathbb R$, every $0<\delta\le1$ and every family $F$ whose truncated transforms obey $\|\widehat F_\tau(t)\|\le M\varepsilon$ and, for $t\ne0$, $\|\widehat F_\tau(t)\|\le M/|t|$, the energy `D.weightedL2Energy T δ F` is at most $\operatorname{ofReal}(\eta M^2)$.
   The proof splits the frequency line into unit intervals $(n,n+1]$ for integers $n$.
   On one interval the two transform bounds combine into a single squared bound.
   If $\varepsilon|t|\le1$ the first bound gives the estimate, and if $\varepsilon|t|>1$ the second bound does ([two bounds](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L108-L130)).
   The result is $\|\widehat F_\tau(t)\|^2\le M^2\cdot 2\varepsilon^2/(1+\varepsilon^2t^2)$.
   On $(n,n+1]$ the shifted quantity $\max(|n|-1,0)$ is at most $|t|$ ([shift](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L36-L43)), so $t^2$ in the denominator can be replaced by $\max(|n|-1,0)^2$.
   Summing over $\tau$ gives a factor $|G|$ ([interval bound](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L170-L181)).
   For each fixed index $k$, the integral of the absolute weight over the interval is at most $\max(C,1)\log(2+|n|)$.
   Here $C$ comes from the record bound `D.exists_logDeriv_bound` ([weight bound](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L193-L197)).
   That bound is [`exists_logDeriv_bound`](../Edition/P/Zeta/L/LogDerivativeZeroExpansion.lean#L187-L306) (`D.w157998`, `P.M30363:181–300`), which gives one $C$ for two estimates on each factor $f=$ `D.fn k`: $\int_t^{t+1}|\operatorname{Re}(f'/f)(1/2+\delta+iu)|\,du\le C\log(2+|t|)$, and $\|f'/f(s)\|\le C\log(2+|\operatorname{Im}s|)/\delta$ when $1/2+\delta\le\operatorname{Re}s\le3$, both for $0<\delta\le1$.
   Both rest on [`exists_uniform_log_deriv_partial_fractions`](../Edition/P/Zeta/L/LogDerivativeZeroExpansion.lean#L59-L183) (`w391324`, `P.M30363:53–177`). For every centre $c$ with $\operatorname{Re}c=2$ it gives $n\le L\log(2+|\operatorname{Im}c|)$ points $\rho_i$ with $\operatorname{Re}\rho_i\le1/2$ and $\|f'/f(z)-\sum_i1/(z-\rho_i)\|\le L\log(2+|\operatorname{Im}c|)$ wherever $\|z-c\|\le13/8$ and $f(z)\ne0$.
   The record fields supply the growth data ([`LogDerivDecomposition`](../Edition/P/Zeta/F/FrobeniusLogDerivativeData.lean#L27-L40), `P.M98670:21–34`): $\|f(c)\|\ge1/C_D$ on $\operatorname{Re}=2$, and $\|f(z)\|\le C_D(1+\|z\|)^{B}$ on $\operatorname{Re}z\ge0$, which contains the disc $\|z-c\|\le15/8$.
   So $\|f(z)\|\le M\|f(c)\|$ there with $M=C_D^2(5+|\operatorname{Im}c|)^{|B|}+2$ (`P.M30363:79–116`), and $\log M$ is at most a constant times $\log(2+|\operatorname{Im}c|)$ (`P.M30363:122–132`).
   Three disc estimates supply the factorization, the zero count and the quotient bound (`P.M30363:134–136`). Each now has its own passage.

   The factorization is [`exists_zero_free_factor_on_closed_ball`](../Edition/P/Zeta/E/EntireDiskZeroFactorization.lean#L124-L127) (`P.M92634`). It writes $f=\prod_i(z-\rho_i)\,g$ with every $\rho_i$ in the disc of radius $7/4$ around $c$ and $g$ zero-free on that disc. The zeros of $f$ in the closed disc form a finite set.

   The function is analytic there and nonzero at $c$, so its zero set is discrete in the disc, and a discrete subset of a compact disc is finite ([lines 26–38](../Edition/P/Zeta/E/EntireDiskZeroFactorization.lean#L26-L38)). One zero $\rho$ comes out with its full multiplicity.

   The analytic order at $\rho$ is finite, since $f$ is not identically zero ([lines 40–46](../Edition/P/Zeta/E/EntireDiskZeroFactorization.lean#L40-L46)).

   Dividing by $(z-\rho)^m$ away from $\rho$ and taking the local quotient value at $\rho$ gives an entire quotient that is nonzero at $\rho$ and has the same zeros as $f$ elsewhere ([lines 48–80](../Edition/P/Zeta/E/EntireDiskZeroFactorization.lean#L48-L80)). Induction on the number of distinct zeros in the disc finishes the factorization. With no zeros, $g$ is $f$ itself.

   Otherwise one zero comes out as above, the quotient has one fewer distinct zero in the disc, and the induction appends $m$ copies of that zero to the list from the quotient ([lines 82–120](../Edition/P/Zeta/E/EntireDiskZeroFactorization.lean#L82-L120)).

   The zero count is [`zero_count_mul_log_le_log_bound`](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L17-L21) (`P.M06376`). It assumes $\|f(z)\|\le M\|f(c)\|$ on the disc of radius $15/8$ and concludes $n\log(15/14)\le\log M$. The proof reflects each zero across the circle of radius $15/8$.

   The reflected function $F$ is $g$ times the product of the factors $((15/8)^2-\overline{\rho_i-c}\,(z-c))/(15/8)$ ([lines 30–34](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L30-L34)).

   On the circle each reflected factor has the same modulus as $z-\rho_i$, so $\|F\|=\|f\|$ there ([lines 22–29](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L22-L29), [lines 35–41](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L35-L41)). The maximum modulus principle then bounds $\|F(c)\|$ by $M\|f(c)\|$ ([lines 42–49](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L42-L49)).

   At the centre every reflected factor equals $15/8$, so $\|F(c)\|=\|g(c)\|(15/8)^n$ ([lines 50–53](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L50-L53)). Each factor of $f$ at $c$ is at most $7/4$, so $\|f(c)\|\le(7/4)^n\|g(c)\|$ ([lines 58–63](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L58-L63)).

   Cancelling $\|g(c)\|$, which is positive since $f(c)\ne0$, gives $(15/8)^n\le M(7/4)^n$. Dividing and taking logarithms gives the stated count ([lines 64–83](../Edition/P/Zeta/E/EntireDiskZeroCountBound.lean#L64-L83)).

   The quotient bound is [`norm_nonvanishing_factor_le`](../Edition/P/Zeta/N/NonvanishingFactorModulusBound.lean#L17-L21) (`P.M05478`). Under the same growth bound it gives $\|g(z)\|\le M\cdot14^n\|g(c)\|$ for $z$ in the disc of radius $7/4$.

   On the circle of radius $15/8$ each factor $w-\rho_i$ has modulus at least $15/8-7/4=1/8$, so the product has modulus at least $(1/8)^n$ ([lines 30–38](../Edition/P/Zeta/N/NonvanishingFactorModulusBound.lean#L30-L38)). The growth bound on $f$ then gives $\|g(w)\|\le M\|f(c)\|8^n$ on that circle ([lines 39–46](../Edition/P/Zeta/N/NonvanishingFactorModulusBound.lean#L39-L46)).

   The maximum modulus principle carries the same bound inside the disc, where $z$ sits ([lines 47–52](../Edition/P/Zeta/N/NonvanishingFactorModulusBound.lean#L47-L52)). The centre estimate $\|f(c)\|\le(7/4)^n\|g(c)\|$ and the identity $14^n=(7/4)^n8^n$ finish the bound ([lines 53–63](../Edition/P/Zeta/N/NonvanishingFactorModulusBound.lean#L53-L63)).
   The fourth disc estimate is [`exists_logDeriv_linear_bound`](../Edition/P/Zeta/E/EntireLogDerivDiskBounds.lean#L103-L107) (`w537355`, `P.M70364:97–101`). It gives a uniform constant $K$ and proves the estimate with $K=864$. Suppose $g$ is entire, $A\ge0$, and on the closed disc of radius $7/4$ about $c$ we have $g(w)\ne0$ and $\|g(w)\|\le e^A\|g(c)\|$. Then $\|g'/g\|\le KA$ on the closed disc of radius $13/8$ about $c$.

   The auxiliary estimate [`norm_logDeriv_le_of_exp_bound`](../Edition/P/Zeta/E/EntireLogDerivDiskBounds.lean#L30-L33) (`w450058`, `P.M70364:24–27`) first works with a positive upper bound $M_0\ge A$. On the open disc of radius $7/4$, $g'/g$ is holomorphic because $g$ has no zeros, so it has a primitive $H$ with $H(c)=0$ ([the primitive](../Edition/P/Zeta/E/EntireLogDerivDiskBounds.lean#L34-L41), `P.M70364:28–35`).

   The derivative of $g\exp(-H)$ vanishes, so this product is constant on the disc. Its value at $c$ gives $g(w)=g(c)\exp(H(w))$. Taking norms and cancelling $\|g(c)\|>0$ turns the growth assumption into $\Re H(w)\le A\le M_0$ ([the real-part bound](../Edition/P/Zeta/E/EntireLogDerivDiskBounds.lean#L42-L65), `P.M70364:36–59`).

   Borel–Carathéodory, applied to the translated primitive $w\mapsto H(c+w)$, gives $\|H\|\le54M_0$ on the closed disc of radius $27/16$ ([the modulus bound](../Edition/P/Zeta/E/EntireLogDerivDiskBounds.lean#L66-L81), `P.M70364:60–75`). For $\|z-c\|\le13/8$, the circle of radius $1/16$ about $z$ lies in that disc since $13/8+1/16=27/16$. The Cauchy derivative estimate on that circle gives $\|H'(z)\|\le54M_0/(1/16)=864M_0$, and $H'(z)=g'(z)/g(z)$ ([the derivative bound](../Edition/P/Zeta/E/EntireLogDerivDiskBounds.lean#L82-L99), `P.M70364:76–93`).

   To obtain the linear bound even when $A=0$, take $M_0=A+\eta/864$ for every $\eta>0$. The resulting bounds $864A+\eta$ imply the bound $864A$ ([removing the slack](../Edition/P/Zeta/E/EntireLogDerivDiskBounds.lean#L108-L112), `P.M70364:102–106`). At the call site the quotient estimate gives the exponential bound with $A=\log M+n\log14$, since $e^A=M\cdot14^n$ ([the application](../Edition/P/Zeta/L/LogDerivativeZeroExpansion.lean#L143-L151), `P.M30363:137–145`). Once the pole terms have been subtracted, $g'/g$ is exactly the remainder to which the bound applies ([the remainder](../Edition/P/Zeta/L/LogDerivativeZeroExpansion.lean#L177-L183), `P.M30363:171–177`).
   Each $\rho_i$ is a zero of $f$, so `hNonvanish` forces $\operatorname{Re}\rho_i\le1/2$, and [`logDeriv_prod_sub_mul`](../Edition/P/Zeta/L/LogDerivativeZeroExpansion.lean#L27-L40) splits $f'/f$ as $\sum_i1/(z-\rho_i)+g'/g$ (`P.M30363:160–177`).
   For the integral bound take $c=2+i(t+1/2)$. Every $s=1/2+\delta+iu$ with $u\in[t,t+1]$ is within $13/8$ of $c$, and $\operatorname{Re}\,1/(s-\rho_i)$ is the Poisson kernel $a_i/(a_i^2+(u-\operatorname{Im}\rho_i)^2)$ with $a_i=1/2+\delta-\operatorname{Re}\rho_i>0$ (`P.M30363:205–242`).
   Each kernel integrates to at most $\pi$ over a unit interval, by the arctangent ([`integral_poisson_kernel_le_pi`](../Edition/P/Zeta/L/LogDerivativeZeroExpansion.lean#L42-L57), `w782459`). So the integral is at most $n\pi+L\log(2+|t+1/2|)\le(\pi+1)L\cdot2\log(2+|t|)$ (`P.M30363:243–262`).
   For the pointwise bound take $c=2+i\operatorname{Im}s$. Then $\|s-c\|\le3/2$, and $\operatorname{Re}(s-\rho_i)\ge\delta$ gives $\|\sum_i1/(s-\rho_i)\|\le n/\delta$. Adding the error term and using $\delta\le1$ gives $2L\log(2+|\operatorname{Im}s|)/\delta$ (`P.M30363:263–300`). Both estimates hold with $C=2(\pi+1)L$.
   So one interval contributes at most $|G|M^2\max(C,1)$ times the term $2\varepsilon^2\log(2+|n|)/(1+\varepsilon^2\max(|n|-1,0)^2)$ ([per-interval bound](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L187-L220)).
   The series of these terms over $n$ tends to $0$ as $\varepsilon\to0$.
   For $\varepsilon^2\le1$ each term is at most $2\log(2+|n|)/(1+\max(|n|-1,0)^2)$ ([domination](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L54-L57)), and that dominating series converges because its terms are at most $40|n|^{-3/2}$ for $|n|\ge1$ ([summable](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L84-L92)).
   Dominated convergence then gives the limit ([limit](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L94-L106)).
   The threshold $\varepsilon_0$ is chosen so the series is below $\eta/(|\mathrm{idx}|\cdot|G|\max(C,1)+1)$ ([choice](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L156-L165)).
   Summing the interval bounds over $n$ ([sum over intervals](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L221-L234)) and then over the index set ([final sum](../Edition/P/Zeta/S/SmallEnergyFromFourierDecay.lean#L242-L249)) gives the stated energy bound.
   At the two calls (`P.M71019:33,43`) $\eta$ is first `w873201/(4(C0(1+|γ|))²)`, which fixes `e2`, and then `w873201/(4(C0 m)²)`, which fixes `e1`.
   Step 11 (`P.M71019:94–99`) first applies the $e_1$ estimate to `w047994` with $M=C_0mR$ and $\varepsilon=\min(e_1,1/(4m))$. It then applies the $e_2$ estimate to `w260135` with $M=C_0(1+|\gamma|)R$ and $\varepsilon=1/m$.
   Each application gives an error energy of at most `w873201/4·R²`.
5. Instantiate the package at `m` and `min e1 (1/(4m))` to get `K0, A', C1, hK`; `w760272` supplies the prime-sum lower-bound data at `K0`, and `w783792` fixes the shift thresholds (`P.M71019:45–48`).
   The prime-sum data comes from [`exists_explicit_formula_comparison`](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L136-L139) (`w760272`, `P.M99978:130–133`).
   Given the share system and the cutoff $K_0$, it produces one constant $C$ that works for every $T>0$, every $\delta\ge0$ and every nonnegative family $F$ with the bounded-variation and support condition.
   The conclusion bounds the cutoff-zero prime sum of the half-twisted family by the cutoff-$K_0$ correlation plus $C$ times the squared-norm sum $\sum_\tau\int_0^T F_\tau^2$.
   The proof takes $C=\sum_{p\le K_0\text{ prime}}\log p\cdot r_p/(1-r_p)$ with $r_p=e^{-\log p/2}=p^{-1/2}$ ([lines 141–149](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L141-L149)).
   For one prime power, the shifted correlation bound and the share bounds (shares nonnegative, share sum at most $1$) give a weighted sum at most $e^{-j\log p/2}$ times the squared-norm sum ([lines 166–196](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L166-L196)).
   The damping factor $e^{-\delta j\log p}$ is at most $1$, and summing over $j$ uses the geometric bound $\sum_{j=1}^N r_p^j\le r_p/(1-r_p)$ ([lines 128–131](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L128-L131), [lines 197–227](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L197-L227)).
   Splitting the prime sum at $K_0$, for primes above $K_0$ the damped terms are bounded above by the corresponding correlation terms, since the undamped contributions are nonnegative ([lines 228–242](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L228-L242)).
   The primes at most $K_0$ are bounded prime by prime as above, and nonnegativity extends their sum to $C$ times the squared-norm sum ([lines 243–256](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L243-L256)).
   At the call site the inputs are the share-system hypothesis and $K_0$. The constant is `formulaConstant` and the bound is [applied at $\delta'$](../Edition/P/Zeta/C/CriticalLineOrderPositivity.lean#L86) in step 9 ([`P.M71019:46`](../Edition/P/Zeta/C/CriticalLineOrderPositivity.lean#L52)).
6. Run `hK` at `ε, δ` beyond `max w744651 T1` to obtain `T`, the admissible `F`, its decomposition, the squared-norm bound `∑ τ, ∫ F τ² ≤ C0·u0` and the instantiated prime-sum upper bound `w540136` (`P.M71019:49–50`).
7. Set `u0 := 2εT` and `R := w089582 u0 T ≥ 0`; the test-function package applies because `T1 ≤ T` and `1 ≤ u0 ≤ T` (`P.M71019:55–61`).
8. Choose `δ' := min (min δ0 (1/4)) (1/(T(|w620971|+1)))`, where `w620971` is the product of the two mass factors divided by `|G|`. This forces `δ'·T·|w620971| ≤ 1` (`P.M71019:67–78`).
    The first factor is [`dampedMass`](../Edition/P/Zeta/P/PrimeShiftCorrelationEstimates.lean#L36-L37) (`w917169`, in `P.M45704`). For a family $f$ it is $\sum_\tau\int_0^T f_\tau(u)e^{-u}\,du$.
    At the call site $f$ is the half-twisted family, $f_\tau(u)=e^{u/2}F_\tau(u)$ ([`expHalfTwist`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L29-L30)), so the factor equals $\sum_\tau\int_0^T F_\tau(u)e^{-u/2}\,du$.
    The product comparison in step 9 proves this rewriting ([lines 57–62](../Edition/P/Zeta/T/TwistedMassCauchySchwarz.lean#L57-L62)) and the factor's nonnegativity when $F$ is nonnegative ([lines 68–71](../Edition/P/Zeta/T/TwistedMassCauchySchwarz.lean#L68-L71)).
    The second factor is [`mass2`](../Edition/P/Zeta/P/PrimeShiftCorrelationEstimates.lean#L39-L40) (`v296260`, in `P.M45704`). For a family $f$ it is the plain mass $\sum_\tau\int_0^T f_\tau(u)\,du$, with no damping weight.
    At the call site $f$ is the half-twisted family, so the factor equals $\sum_\tau\int_0^T F_\tau(u)e^{u/2}\,du$.
    The product comparison in step 9 proves this rewriting ([lines 63–67](../Edition/P/Zeta/T/TwistedMassCauchySchwarz.lean#L63-L67)) and the factor's nonnegativity when $F$ is nonnegative ([lines 72–75](../Edition/P/Zeta/T/TwistedMassCauchySchwarz.lean#L72-L75)).
9. Apply the explicit identity `D.w809984` at `δ'` (`P.M71019:79`), and collect the lower bounds: the prime-sum lower bound `w222260`, the pole-integral comparison `w906346`, and the product comparison `w723341` (`P.M71019:80–82`).
    The product comparison is [`exp_mass_le_product_integrals`](../Edition/P/Zeta/T/TwistedMassCauchySchwarz.lean#L51-L100) (`w723341`, `P.M64099:45–94`).
    It assumes $T\ge0$, $\delta\ge0$, the bounded-variation and support condition on $F$, and $F_\tau(u)\ge0$ everywhere.
    The conclusion bounds $e^{-\delta T}$ times the product of the damped mass and the second mass of the half-twisted family by the product of two sums of integrals, with weights $e^{-(1/2-\delta)u}$ and $e^{(1/2-\delta)u}$.
    Unfolding the two masses gives $\sum_\tau\int_0^T F_\tau(u)e^{-u/2}\,du$ and $\sum_\tau\int_0^T F_\tau(u)e^{u/2}\,du$ (`P.M64099:51–61`).
    Both are nonnegative, since $F$ is (`P.M64099:62–69`).
    The first mass is at most the first sum on the right. Pointwise, $-u/2\le-(1/2-\delta)u$ because $\delta u\ge0$ on $[0,T]$ (`P.M64099:70–77`).
    The factor $e^{-\delta T}$ times the second mass is at most the second sum. Pointwise, $-\delta T+u/2\le(1/2-\delta)u$ because $\delta(T-u)\ge0$ on $[0,T]$ (`P.M64099:78–91`).
    Multiplying the two factor bounds, with the nonnegativity above as side conditions, gives the conclusion (`P.M64099:92–94`).
    At the call site the inputs are $T$, $\delta'$, the support condition on $F$, and the nonnegativity of $F$.
    Dividing by the positive group order $|G|$ (`P.M71019:83–88`) turns the conclusion into the bound on $e^{-\delta'T}$ times the product term that step 10 uses.
10. Since `exp(-δ'T)·w620971 ≤` the product term and `exp(-x)r ≥ r−1` when `x|r| ≤ 1` (`w509761`), the product term is at least `w620971 − 1` (`P.M71019:84–89`).
    The estimate is [`sub_one_le_exp_neg_mul`](../Edition/P/Zeta/P/ParameterChoiceInequalities.lean#L19-L28) (`P.M45707:9–18`): for $x\ge0$ and $x|r|\le1$, it states $r-1\le e^{-x}r$.
    If $r\ge0$, `Real.add_one_le_exp` gives $1-x\le e^{-x}$. Multiplying by $r$ and using $xr\le1$ closes the case (`P.M45707:11–15`).
    If $r<0$, then $e^{-x}\le1$. Multiplying by the negative $r$ gives $r\le e^{-x}r$, which is stronger than the stated bound (`P.M45707:16–18`).
    At the call site $x=\delta'T$ and $r$ is `w620971`. Step 8 supplies $x|r|\le1$ (`P.M71019:89`).
11. The two approximation pieces have error lintegrals each at most `w873201/4·R²`, by the tolerance choices of step 4 and the Fourier decay bounds of step 2; together `D.w172219 T δ' (w047994 + w260135) ≤ w873201·R²` (`P.M71019:94–105`).

    The combination uses `D.w454395`, reading name [`energy_add_le`](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L260-L262) in `P.M27915`. For interval-integrable families $P$ and $Q$, it bounds the energy of $P+Q$ by twice the energy of $P$ plus twice the energy of $Q$. The energy here is `D.w172219`.

    Pointwise, the truncated transform of a sum is the sum of the transforms ([additivity](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L42-L50)). The triangle inequality and $(a+b)^2\le 2a^2+2b^2$ then bound the summed squared norms ([pointwise bound](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L68-L80)).

    Multiplying by the nonnegative weight $|D.\mathtt{v668546}\ k\ \delta\ t|$ preserves the bound. Measurability of the weighted integrand ([measurability](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L129-L132)) lets the proof pull the factors of $2$ out of the nonnegative integrals (`lintegral`) and add them ([per-index bound](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L263-L280)).

    Summing over $k$ gives the stated energy bound ([summation](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L281-L286)).

    At the call site (`P.M71019:107`), $P$ and $Q$ are the two approximation pieces. Their separate bounds then give the combined bound above.
12. Transfer the test-function upper bound across the decomposition `F = target + (w047994 + w260135)` using `D.w689551`: `D.w874905 T δ' F ≤ −κR² + C(R+u0) + κ/4·R²` (`P.M71019:114–121`).

    The transfer uses `D.w689551`, reading name [`pairing_perturbation_le`](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L289-L294) in `P.M27915`. For interval-integrable families $F$ and $P$ with finite energies, it bounds the change in the pairing `D.explicitFormulaPairing` (`D.w874905`) when $P$ is added to $F$.

    The bound is `D.coefNormSum` (`D.w502354`) times $2\sqrt{E_F E_P}+E_P$. Here $E_F$ and $E_P$ are the real values of the energies `D.weightedL2Energy T δ F` and `D.weightedL2Energy T δ P` (`D.w172219`). The hypothesis $0<\delta$ is not used in the proof.

    The proof writes the pairing difference as a sum over $k$ of integrals ([difference](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L296-L305)). Finite energy for $F+P$ comes from the energy bound for a sum. Each pairing integral is integrable, so the integrals subtract term by term.

    Pointwise, expanding the correlation for $F+P$ leaves two cross terms and one $P$ term ([pointwise bound](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L194-L215)). Each term is bounded by the coefficient norm sum for that $k$, the weight $|D.\mathtt{v668546}\ k\ \delta\ t|$, and products of square roots of the summed squared transform norms. The two cross terms give the factor $2$.

    Integrating that bound uses integrability of the cross integrand ([cross integrability](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L174-L192)) and of the $P$ energy integrand ([weighted energy](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L141-L147)).

    The cross integral is bounded by a product of square roots ([cross bound](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L217-L255)). The integrand is rewritten as a product of two square roots, and Hölder with exponents $2$ and $2$ applies.

    Each index $k$ contributes at most the total energy, since all terms are nonnegative ([per-index bound](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L306-L317)). Summing over $k$ gives the stated bound ([summation](../Edition/P/Zeta/P/PairingPerturbationBound.lean#L318-L344)).

    At the call site (`P.M71019:119`), $F$ is the target family and $P$ is `w047994 + w260135`. The upper half of the absolute bound, the target bound, and the tolerance bound from step 3 give the inequality above.
13. The squared-norm bound of step 6 controls both the prime-sum error coefficient and the pole coefficient: `(w686899 + w145145/(2π))·∑∫F² ≤ (|w686899| + |w145145|/(2π))·C0·u0` (`P.M71019:128–135`).
14. Substitute the identity and the bounds: the prime sum is at least `w620971 − 1` minus the pole term minus `(1/2π)(−κR² + C(R+u0) + κ/4·R²)` (`P.M71019:139–143`), while the upper bound of step 2 gives `(1/2π)(3κ/4)R² ≤ 1 + (1/2π)C(R+u0) + (w417772 − w620971) +` the controlled error (`P.M71019:144–148`).
15. The upper bound `w540136` controls the difference `w417772 − w620971`. Use `hS` for the squared-norm contribution. The resulting right side is strictly below the left side by `w619423`, the numerical estimate chosen in step 5 and applied in `P.M71019:53`. Lean finishes by linear arithmetic (`P.M71019:149`).

**Why the parameter order matters.** The minus sign in `w809984` turns the negative quadratic term into a positive contribution $3\kappa R^2/(8\pi)$ to the lower bound. The arithmetic upper bound also has a quadratic term. Put $L=\log(1+1/(2\varepsilon))$, so $R=u_0L$ and $u_0=2\varepsilon T$. The quadratic error in `P.M32764:34–37` is

$$
A' u_0^2\bigl(|C_1|L+\delta e^L\bigr).
$$

Choose $L$ large enough that $3\kappa L^2/(8\pi)$ exceeds $|A'||C_1|L$ with room to spare. This fixes $\varepsilon$. Next choose $\delta$ so that $|A'|\delta e^L\le1$. Increasing $T$ now absorbs the constant and linear terms into the remaining gap (`P.M45707:66–146`). The later shift $\delta'$ in step 8 controls the explicit identity separately.

### How the passages close the proof

The assembly `w991658` (`P.M29129:87–95`) takes the critical-line positivity as the hypothesis `hE`, instantiated upstream with `w184098` (`P.M71019:22`). It derives the central vanishing `h0` and the real-part nonnegativity from the order of the trivial-character factor (`P.M29129:106–122`), obtains `B ≥ 0` and `A ≥ m` from the eigenspace multiplicities (`P.M29129:127–133`), and proves the total order nonnegative by cases: on the critical line the bridge `v490586` (`P.M28572:16`) rewrites the order sum as `∑ g, θ_γ(g)·χ(g)` and the character positivity closes it (`P.M29129:139–147`); off the line the exact-order table and the sign bounds close it (`P.M29129:148–177`). Passage 1 then supplies the entire continuation `w725925` (`P.M29129:178`), and the zero-location and series-identity conclusions follow (`P.M29129:179–195`).

The record $D$ itself comes from `w131417`, called at `P.M29129:104`.
Its reading name is [`nonempty_log_deriv_decomposition`](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L194-L196) (`P.M78042:188–190`).
The hypotheses are the continuation and realization packages `hH` and `hR`, the Dedekind completion package, the right half-plane zero-free input, and the induced-power-sum, cyclic-orthogonality, and character-average identities.
None of those hypotheses is proved in this module.
The index set is every pair $(H,\psi)$ with $H$ a subgroup of $\operatorname{Gal}(M/\mathbb Q)$ and $\psi$ a one-dimensional character of $H$ ([the choices](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L197-L205), `P.M78042:191–199`).
For each pair, `w201118` supplies the entire factor $F_k$, and the ramified correction supplies a factor $E_k$ with a logarithmic-derivative identity.
The [record function](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L258-L263) is the product $F_kE_k$.
The coefficient $c_{\sigma k}$ is $\overline{\psi(\sigma)}/|G|$ when $H$ is the cyclic subgroup generated by $\sigma$, and $0$ otherwise ([the coefficient](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L55-L58), `P.M78042:49–52`).
That support condition is what later restricts the coefficient sum to characters of one cyclic subgroup.
The lower bound on $\Re s=2$ combines the expression for $F_k$ as an exponential times a possible factor $s-1$, a bound on the real part of the logarithmic series, and the lower bound for $E_k$ ([the product bound](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L208-L231), `P.M78042:202–225`).
One constant $C$ then works for every index, because the index set is finite.
It is built as one plus a finite sum of the products of the absolute growth constants and the reciprocals of the lower bounds ([the uniform constant](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L232-L249), `P.M78042:226–243`).
The exponent $B$ is the sum of the absolute values of the individual growth exponents ([the uniform exponent](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L250-L252), `P.M78042:244–246`).
Nonvanishing for $\Re s>1/2$ comes from the completed factor $\Xi_k$, which has no zero off the critical line under the stated hypotheses, together with nonvanishing of $E_k$ ([the nonvanishing field](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L264-L270), `P.M78042:258–264`).
Growth and the lower bound are then read off from $C$ and $B$ ([the bound fields](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L271-L291), `P.M78042:265–285`).
The conjugate symmetry of the coefficients is the separate lemma [`conjCharCoeff_inv`](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L60-L73) ([the symmetry](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L60-L73), `P.M78042:54–67`).
The remaining field is the prime-power identity, traced with the series above.

The last assembly input is `w254530`, the positivity hypothesis `hpos` in the statement of `w991658` (`P.M29129:93`, [statement](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L99-L107)). Its reading name is [`isPositivityCompatible`](../Edition/P/Zeta/T/TrivialCharacterPositivity.lean#L27-L28) (`P.M51632 22–23`). For every positive-type $\theta$, the required inequality is $0\le\Re\sum_g\theta(g)\chi(g)$.

The assembly uses it twice. First, `w961033` feeds it the two delta test functions and gives $B\ge0$ and $A\ge m$ ([the call](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L141-L145), `P.M29129 129–133`). That lemma is traced above.

Second, on the critical line it is applied to $\theta_\gamma$ itself, whose positive type comes from `hE`. The pairing sum equals $N(1/2+i\gamma)$ as a complex number, so the cast lemma gives $N\ge0$ there ([the pairing](../Edition/P/Zeta/I/InducedCharacterCombinations.lean#L151-L159), `P.M29129 139–147`).

In `P.M20676` the relevant character is `inducedRestrictedCharacter M ρ`. The proof applies the second component `hPD` of the character-theory input package to the induced representation $\rho'$, then uses `hRestrict` to transfer positivity to this character ([the supply](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L37-L47), `P.M20676 31–41`).

The package itself stays a hypothesis, like `hH` and `hR` above. The assembly call then passes this `hpos` ([the call](../Edition/P/Zeta/A/ArtinConjecturesFromInputs.lean#L52-L55), `P.M20676 46–49`).

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered source, but the following inputs are used as black boxes at the cited call sites; their own proofs were not inspected:

- The ERH-guide inputs (completion and right half-plane nonvanishing) remain upstream hypotheses, as in the existing guide text.

The final `linarith` at `P.M71019:149` was verified at the level of the named inequalities fed to it. Passage 3 below traces the construction in `w789340`; the layered correlation estimate it uses remains an input.
<!-- passage-translation:end -->

### Passage 3 · How the two errors depend on the same quantity

<!-- passage-translation:start -->
For a real test family $F$ supported on $[0,T]$, write

$$
S(F)=\sum_{\tau\in G}\int_0^T F_\tau(u)^2\,du.
$$

The pole term needs a **lower** bound and the damped prime sum needs an
**upper** bound. Both errors are proportional to $S(F)$. This matters
because the test-function construction below makes $S(F)$ grow only
linearly in $2\varepsilon T$. All module references here are in
`project-zeros`.

#### The pole term

[The kernel estimate](../Edition/P/Zeta/K/KernelIntegralLowerBound.lean#L21-L26)
(`w668633`, `P.M35945:16–21`) assumes $T>0$, $0<\delta\le1/4$ and the
bounded-variation and support condition `w553128 T F`. The assertion
quantifies over a constant. Line 21 chooses $8\pi$. With $\widehat F_\tau$
denoting the truncated transform, this gives

$$
-8\pi S(F)\le
\int_{\mathbb R}\operatorname{Re}\!\left(\frac{1}{-1/2+\delta+it}\right)
\frac{\left|\sum_\tau\widehat F_\tau(t)\right|^2}{|G|}\,dt.
$$

The kernel has negative real part. The restriction on $\delta$ keeps
the denominator away from zero. The proof uses the Fourier norm
identity (line 35) and a bound for the kernel (lines 77 and 91).

#### What it costs to omit the small primes

[The comparison](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L128-L149)
(`w760272`, `P.M99978:130–143`) fixes the arithmetic hypothesis
`w800729` and a natural cutoff $K_0$. It requires $T>0$, $\delta\ge0$
and the same support and variation condition, now with $F_\tau\ge0$.
It bounds the damped sum `w229162` at cutoff zero by `w417772` at $K_0$
plus $C S(F)$, where the proof takes

$$
r_p=e^{-\log(p)/2}=p^{-1/2},\qquad
C=\sum_{p\le K_0\text{ prime}}\log(p)\frac{r_p}{1-r_p}.
$$

For a fixed prime, `w417596` (lines 122–125) bounds
$\sum_{j=1}^N r_p^j$ by $r_p/(1-r_p)$. Line 219 applies this to the
prime powers. [The split at the cutoff](../Edition/P/Zeta/S/ShiftedTwistCorrelationBounds.lean#L229-L253)
keeps $p>K_0$ in the comparison sum and bounds the contribution of
$p\le K_0$ by the error. In particular $C$ is independent of $T$.

#### Choosing the family

[The construction](../Edition/P/Zeta/T/TestFunctionPrimeCorrelationBound.lean#L27-L43)
(`w789340`, `P.M32764:21–37`) assumes the correlation and arithmetic
hypotheses, a real $\gamma$ and a complex family with
$|\psi(\tau)|\le1$. First choose $C_0>0$. Given $m\ge4$ and
$0<\beta\le1/(4m)$, it supplies $K_0,A,C_1$. **Only then** choose
$0<\varepsilon<1/8$, $\delta>0$ and any lower bound on $T$.
The theorem supplies a $T$ at least as large as that bound and a
nonnegative admissible family with $S(F)\le C_0 R$, where $R=2\varepsilon T$.

It writes $F$ as the target plus two errors. Write $L$ for `w089582 R T`.
For each component the transform bounds in lines 30–33 are

| Error | All frequencies | Additional bound for nonzero $t$ |
| --- | --- | --- |
| `w047994` | $C_0 m L\beta$ | $C_0 m L/\lvert t\rvert$ |
| `w260135` | $C_0(1+\lvert\gamma\rvert)L/m$ | $C_0(1+\lvert\gamma\rvert)L/\lvert t\rvert$ |

Lines 34–37 give a separate bound on `w417772`. Its main term is the
product of `w917169` and `v296260` evaluated at $T$ and the twisted family,
divided by $|G|$. Writing $u=1+1/(2\varepsilon)$, the additive term is

$$
A\left[R^2\bigl(|C_1|\log u+\delta u\bigr)+(1+|C_1|)R\right].
$$

The sum itself is [`primeShiftCorrelation`](../Edition/P/Zeta/P/PrimeShiftCorrelationEstimates.lean#L30-L34) (`w417772`). It runs over primes $K_0<p\le e^T$. For each such prime, the power $j$ runs from $1$ to $\lfloor T/\log p\rfloor$, so $p^j\le e^T$. Each term carries a factor $\log p$.

Inside, each group element $c$ is weighted by the share $\mathrm{sh}\,c\,p$. Each $\tau$ then contributes the integral of $f_\tau(u-j\log p)f_{c^j\tau}(u)e^{-u}$ over $[0,T]$. At the call site (`P.M32764:34`), $f$ is the half-twist [`expHalfTwist`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L29-L30), so $f_\tau(u)=e^{u/2}F_\tau(u)$. The two exponential factors and $e^{-u}$ combine to $e^{-j\log p/2}=p^{-j/2}$.

The damped sum [`primeSumFunctional`](../Edition/P/Zeta/L/LogDerivativePairingDefinitions.lean#L32-L36) has the same shape, with an extra factor $e^{-\delta j\log p}$ in each term. Setting $\delta=0$ in that definition gives this sum at the same cutoff.

**Choosing a profile scale for each bin.** In the construction, use bins of width $\Delta=1/m$ and put $u_0=2\varepsilon T$. For the bin starting at $r\Delta$, [`binScale_and_profileSum_bounds`](../Edition/P/Zeta/B/BinScaleAndProfileSumBounds.lean#L22-L37) (`P.M75958 13–28`) controls the integer scale $n$ supplied to the layered profile. It is the ceiling of
$E=e^{\varepsilon T}\,[u_0/(u_0+r\Delta)]\,e^{r\Delta/2}/\varepsilon$.
The ratio in brackets lies between $\varepsilon$ and $1$ for $0\le r\Delta\le T$. Thus $n\ge E\ge e^{\varepsilon T}$. For the [upper endpoint of the scale range](../Edition/P/Zeta/B/BinScaleAndProfileSumBounds.lean#L60-L95) (`P.M75958 51–86`), Lean absorbs the ceiling's extra $1$ into $(1/\varepsilon+1)e^{(\varepsilon+1/2)T}$ and uses the lower bound on $T$ to fit this below $e^{9T/10}$.

This places $n$ in the range where the arithmetic input controls the profile mass. If $P$ is the sum of the profile values through index $\lfloor\beta/\eta\rfloor$, the [two mass bounds](../Edition/P/Zeta/B/BinScaleAndProfileSumBounds.lean#L110-L133) (`P.M75958 101–124`) give $c_1 n\le\eta P\le n$. The lower bound comes from the arithmetic input; the upper bound uses the pointwise cap $n$ and $\eta(\lfloor\beta/\eta\rfloor+1)\le\beta+\eta\le1$. In particular $P>0$, which will allow the construction to normalize each block by its bin integral.

**A windowed block has mass and is nearly constant.** For the bin $[a,a+\Delta)$ let $H$ be the windowed, damped sum of translates of its profile, and let $P$ be the profile sum. [`windowedBlock_bounds_and_variation`](../Edition/P/Zeta/W/WindowedBlockProfileBounds.lean#L23-L43) (`P.M08832 17–37`) gives $0\le H\le P$, zero outside the bin, and total variation at most $4P$. On $[a+\beta,a+\Delta-\beta-\eta]$ it gives the stronger bound $H\ge(1-\beta)P$.

Write $M=\int_a^{a+\Delta}H$. The [interior contribution](../Edition/P/Zeta/I/IntervalMeanOscillationBound.lean#L31-L64) (`P.M57483 25–58`) controls both the mass and its deficit: the interior has length at least $\Delta/4$ and $1-\beta\ge3/4$, giving $M\ge P\Delta/8$. Also, the whole bin loses at most $2\beta+\eta$ of length to the ends and at most a $\beta$ fraction of the height in the interior. With $\eta\le\beta$ and $\Delta\le1$, this bounds $P\Delta-M$ by $4\beta P$. To [bound the oscillation about the mean](../Edition/P/Zeta/I/IntervalMeanOscillationBound.lean#L65-L83) (`P.M57483 59–77`), Lean bounds $|H-M/\Delta|$ by $(P-H)+(P-M/\Delta)$. The integral is at most twice the deficit, hence at most $64\beta M/\Delta$. Both estimates are needed: the mass lower bound permits normalization, and the relative oscillation bound controls the error after normalization.

**Replacing the bin average by a block of equal mass.** [The bin coefficient](../Edition/P/Zeta/B/BinApproximantConstruction.lean#L23-L33) (`P.M48169 17–27`) is the target's bin integral divided by $M$, the block's bin integral. The approximant $F$ sums these rescaled blocks. [`fourier_blockSum_sub_stepApprox_le`](../Edition/P/Zeta/B/BlockSumFourierDifferenceBounds.lean#L23-L41) (`P.M77031 17–35`) assumes equality of the two bin integrals after rescaling. Write $L=\texttt{logScaleBound}\;u_0\;T$. To bound the first error, $F$ minus the target bin average, Lean splits its $L^1$ integral over disjoint bins. On each bin the difference is the coefficient times the deviation of $H$ from its own mean. Thus the block oscillation bound costs at most $64\beta/\Delta$ times the target's bin integral. The target mass summed over the bins is at most $2L$, giving the [Fourier bound at all frequencies](../Edition/P/Zeta/B/BlockSumFourierDifferenceBounds.lean#L225-L257) (`P.M77031 219–251`) of $128\beta L/\Delta$.

For the [decay bound at nonzero frequency](../Edition/P/Zeta/B/BlockSumFourierDifferenceBounds.lean#L258-L283) (`P.M77031 252–277`), Lean adds the variation bounds of the block sum and the bin average, obtaining $68L/\Delta$. Together with the pointwise bound $18$ on the absolute difference, the bounded-variation Fourier estimate gives $208L/(\Delta|t|)$. This bound is independent of $\beta$: the narrower profiles improve the error's size, while the variation estimate supplies its decay.

**Replacing the target by its bin averages.** The second error is the bin average minus the target, not the profile approximation from the preceding step. [`stepApprox_sub_target_bounds`](../Edition/P/Zeta/S/StepApproximationTargetError.lean#L23-L46) (`P.M85071 17–40`) packages its absolute bound $4$, its $L^1$ bound $8(1+|\gamma|)\Delta(1+L)$, and its variation bound $20(1+|\gamma|)(1+L)$.

For the [$L^1$ estimate](../Edition/P/Zeta/S/StepApproximationL1ErrorBound.lean#L40-L106) (`P.M71877 35–101`), the pointwise error in a complete bin is at most $(2+|\gamma|)\Delta\,u_0/(u_0+r\Delta)$. Integrating and summing uses the bound $\Delta+L$ for the sum of $\Delta u_0/(u_0+r\Delta)$. After the last bin the average is zero; that tail has length at most $2\Delta$ and the target is at most $2$, so the tail costs at most $4\Delta$.

The [variation estimate](../Edition/P/Zeta/S/StepApproximationVariationBound.lean#L140-L252) (`P.M78253 134–246`) also counts the jumps. At an interior bin boundary, Lean compares both adjacent averages with the target at that boundary and adds the two discrepancies. At the last boundary the average jumps to zero. It adds these jump bounds to the target's variation on each bin and on the tail. The construction then applies the [$L^1$ and variation Fourier estimates](../Edition/P/Zeta/T/TestFunctionPrimeCorrelationBound.lean#L210-L244) (`P.M32764 204–238`): substituting $\Delta=1/m$ gives the factor $1/m$ in the all-frequency bound, while the variation bound gives the $1/|t|$ decay without that factor.

**Assembling the test family.** The [order of choices](../Edition/P/Zeta/T/TestFunctionPrimeCorrelationBound.lean#L44-L70) (`P.M32764 38–64`) matters: Lean fixes $C_0=1100(|G|+1)$, then uses the layered correlation input at $\beta$ to obtain $c_1,C_1,K_0$ and fix $A$. When $\varepsilon,\delta$ and the requested lower bound on $T$ arrive, it raises that lower bound to at least $1/(2\varepsilon)+4\log(1/\varepsilon+1)+2$. This ensures both $u_0\ge1$ and the logarithmic threshold used in the bin-scale proof. It [keeps $N$ full bins](../Edition/P/Zeta/T/TestFunctionPrimeCorrelationBound.lean#L71-L95) (`P.M32764 65–89`), where $N=\lfloor T/\Delta\rfloor-1$ satisfies $N\Delta\le T\le(N+2)\Delta$.

The [normalization and assembly](../Edition/P/Zeta/T/TestFunctionPrimeCorrelationBound.lean#L133-L164) (`P.M32764 127–158`) use positivity of the profile sum and the block mass bound to cancel the denominator in the bin coefficient. The two errors telescope to $F-\text{target}$. For the squared mass, [disjoint support reduces the square to one block per bin](../Edition/P/Zeta/B/BlockSumFourierDifferenceBounds.lean#L194-L224) (`P.M77031 188–218`); the squared envelope is bounded in sum by $256(\Delta+u_0)\le512u_0$ per group element. Summing over $G$ gives $S(F)\le C_0u_0$ without using the prime correlation estimate. The [last call](../Edition/P/Zeta/T/TestFunctionPrimeCorrelationBound.lean#L245-L246) (`P.M32764 239–240`) supplies that separate estimate for the half-twist of this same $F$, using the arithmetic profile data and the pointwise bound $0\le F\le16$.

#### From deterministic shifts to the prime correlation bound

**Average the deterministic estimates.** [`primeShiftCorrelation_weighted_avg_le`](../Edition/P/Zeta/W/WeightedAverageCorrelationBound.lean#L21-L44) (`w544590`, `P.M34637 15–38`) takes, for each index $i$, a finite set of shifts $S_i$ and nonnegative weights $w_{i,s}$ with sum at most one. To average the estimate for deterministic selections, Lean [adds a no-shift outcome](../Edition/P/Zeta/W/WeightedAverageCorrelationBound.lean#L45-L63) (`P.M34637 39–57`) of weight $1-\sum_s w_{i,s}$, contributing the zero function. It then weights a joint selection by the product of its coordinate weights.

The [correlation of the weighted sum equals the mean of the selected correlations](../Edition/P/Zeta/W/WeightedAverageCorrelationBound.lean#L189-L237) (`P.M34637 183–231`). Terms from different indices factor by the product weights; terms from the same index vanish before and after averaging. Indeed, all atoms for one index live in a common interval of width $1/2$, while every prime-power displacement is at least $\log 2>1/2$ ([the separation argument](../Edition/P/Zeta/W/WeightedAverageCorrelationBound.lean#L106-L130), `P.M34637 100–124`). The unshifted mass product does not have this vanishing: [its expectation](../Edition/P/Zeta/W/WeightedAverageCorrelationBound.lean#L263-L269) (`P.M34637 257–263`) subtracts the product of the two mean masses at each index and adds the mean of the same-atom mass products. Lean [drops the subtracted nonnegative quantity](../Edition/P/Zeta/W/WeightedAverageCorrelationBound.lean#L323-L332) (`P.M34637 317–326`), leaving the same-atom correction in the weighted error.

**Make the shift weights fit in one bin.** [`singleBin_error_term_bound`](../Edition/P/Zeta/S/SingleBinErrorTermBound.lean#L22-L42) (`w791364`, `P.M35510 16–36`) supplies both the total weight bound and the error bound for one group element and one bin. For the bin starting at $x=r\Delta$, write $b=u_0/(u_0+x)$, $n$ for its integer scale, and $c$ for its bin coefficient. Set $B=e^{\varepsilon T}c_1/(40\Delta\varepsilon)$; the weight at $s$ is $cBe^{s\eta/2}$. The target mass is at most $2b\Delta$ and the block mass is at least $P\Delta/8$, where $P$ is the profile sum. Their ratio gives $cP\le16b$, and $c_1n\le\eta P$ gives $cnc_1\le16b\eta$. Combining this with the exponential sum over shifts and the lower bound for $n$ gives [total weight at most $(2/5)e^{\Delta/2}\le1$](../Edition/P/Zeta/S/SingleBinErrorTermBound.lean#L73-L136) (`P.M35510 67–130`).

For the [same-atom correction](../Edition/P/Zeta/S/SingleBinErrorTermBound.lean#L183-L211) (`P.M35510 177–205`), the plain atom mass is at most $\eta P\le n$. Its damped mass is at most $e^{-s\eta}\eta P$ because the atom starts at $s\eta$. Their product divided by $|G|$ is at most $n^2e^{-s\eta}$, accounting for the extra $1$ in the local error factor beside $|C_1|((u_0+x)/2+\log(2/\varepsilon))+\delta T$. After multiplying by the shift weights, the exponentials in the sum are $e^{-s\eta/2}$. Using the ceiling upper bound for $n$ leaves the squared envelope $b^2$ and the rounding term $\varepsilon e^{-\varepsilon T}e^{-x/2}$ after extracting the global scale. The [last estimate](../Edition/P/Zeta/S/SingleBinErrorTermBound.lean#L231-L297) (`P.M35510 225–291`) bounds the resulting coefficient $640e^{\Delta/2}$ by $730$.

**Identify the weighted expansion with the test function.** [`weightedStepSum_eq_scaled_assembled`](../Edition/P/Zeta/W/WeightedSumAssembledIdentity.lean#L19-L35) (`w657871`, `P.M47311 14–30`) compares the two functions pointwise. With $\Delta=1/m$, the allowed shifts in a bin have $r/m\le s\eta<(r+1)/m$, so the natural floor at $s\eta$ equals that at $r\Delta$. Thus each atom uses the same profile as the bin block. In the [finite-sum calculation](../Edition/P/Zeta/W/WeightedSumAssembledIdentity.lean#L36-L65) (`P.M47311 31–60`), evaluating at $\tau$ selects only the group coordinate $\tau$, and `Fin R` becomes `Finset.range R`. Inserting $e^{u/2}e^{-u/2}=1$ turns $e^{s\eta/2}$ inside each summand into the damping factor $e^{-(u-s\eta)/2}$, with the common $e^{u/2}$ outside. The resulting function is $B$ times the half-exponentially twisted bin approximant.

**Sum the error over the bins.** [`sum_binError_terms_le`](../Edition/P/Zeta/B/BinErrorSumEstimate.lean#L17-L41) (`w386475`, `P.M53280 12–36`) sums the single-bin envelope after removing $B^2$. The [pointwise split](../Edition/P/Zeta/B/BinErrorSumEstimate.lean#L106-L181) (`P.M53280 101–176`) uses $\Delta^2\le\Delta$ and $b^2(u_0+x)=u_0b$ to put the summands into three forms: $\Delta b$, $\Delta b^2$, and $\Delta e^{-x/2}$. The last form absorbs the ceiling error: $\varepsilon T e^{-\varepsilon T}\le1$ controls the $T$ factors in its coefficient, while $\varepsilon\log(2/\varepsilon)\le2$ controls the remaining logarithm.

Writing $M=1+1/(2\varepsilon)$, the three sums are bounded by $\Delta+u_0\log M$, $\Delta+u_0$, and $\Delta+2$, respectively. The [final comparison](../Edition/P/Zeta/B/BinErrorSumEstimate.lean#L182-L227) (`P.M53280 177–222`) uses $\log(2/\varepsilon)\le2\log M$, $T\le u_0M$, and $u_0\ge1$ to absorb the endpoint and rounding terms into the common envelope $u_0^2(|C_1|\log M+\delta M)+(1+|C_1|)u_0$. The original $730/c_1^2$ is multiplied by $9$, yielding $6570/c_1^2$.

**Apply the bound to the assembled profile.** [`assembledProfile_correlation_bound`](../Edition/P/Zeta/A/AssembledProfileCorrelationBound.lean#L24-L46) (`w871785`, `P.M14861 18–40`) applies the weighted average with one index per pair of a group element and a bin. To [supply the deterministic estimate](../Edition/P/Zeta/A/AssembledProfileCorrelationBound.lean#L81-L142) (`P.M14861 75–136`), Lean reindexes each selected subset by `Fin J.card`. Two distinct selected indices in the same group coordinate have different bins, so their starts are separated by the margin in the definition of `blockIndices`. This lets Lean apply the assumed estimate and then transport its error sum back to the original indices.

The [assembly identity and bin sum](../Edition/P/Zeta/A/AssembledProfileCorrelationBound.lean#L143-L162) (`P.M14861 137–156`) put the correlation and the main mass product on the same $B^2$ scale. Since the bin bound no longer depends on the group coordinate, summing it over $G$ gives the coefficient $6570|G|/c_1^2$. The deterministic remainder $e^{\varepsilon T}(1+B\,\mathrm{dampedMass})$ contributes two more coefficients: the [damped integrand is bounded by $16$](../Edition/P/Zeta/A/AssembledProfileCorrelationBound.lean#L163-L188) (`P.M14861 157–182`) since the exponential twist leaves a factor $e^{-u/2}\le1$ on $[0,T]$. Using this mass bound and the definition of $B$, Lean [bounds the constant and mass parts](../Edition/P/Zeta/A/AssembledProfileCorrelationBound.lean#L190-L236) (`P.M14861 184–230`) by $B^2$ times the common envelope with coefficients $2/c_1^2$ and $80|G|/c_1$, respectively. The [last comparison](../Edition/P/Zeta/A/AssembledProfileCorrelationBound.lean#L237-L273) (`P.M14861 231–267`) absorbs all three coefficients into $7000(|G|+1)(1/c_1^2+1/c_1)$ and cancels the positive $B^2$.

The additional estimate used in step 2 has a different role.
[The proof of `w314569`](../Edition/P/Zeta/A/AuxiliaryStatementProof.lean#L25-L30)
(`P.M42831:18–23`) applies `w665743.w953440` to `w501828` and three
arguments built by `v468098.w784141.w942170`, `w771498.w293010` and
`v468098.v426013.w659873`. The middle one uses `w502244.w986831`.
Those lines assemble the three inputs to the profile statement. Their
individual proofs lie in the imported modules.

#### Building the arithmetic profile

**Extend the filter lift to controlled approximation.** [`mainApproximation_of_hypotheses`](../Edition/P/Zeta/M/MainApproximationStatement.lean#L63-L76) (`w864162`, `P.M86618 58–71`) gets an indexed filter family from the filter and band hypotheses. The lift supplies the matrix description, injectivity, and atom count before any truncation radius $R$ is chosen. For each allowed $R$, Lean passes the same family and the lift's three conclusions at $R$ into `controlled_approx_core`; it does not choose new filters for the grouped estimate. The core needs $\log Y\le\Theta$ rather than $n\log Y\le\Theta$: Lean [splits on the sign of $\log Y$](../Edition/P/Zeta/M/MainApproximationStatement.lean#L56-L61) (`w425000`, `P.M86618 51–56`), using $n\ge1$ in the positive case. The [added conclusion](../Edition/P/Zeta/M/MainApproximationStatement.lean#L42-L54) (`P.M86618 37–49`) controls the combination of projective nodes after addition on a common modulus, with the per-node errors measured against the stack of reweighted filters.

**Construct the depth-one plateau.** [`depth_one_plateau_of_main_approx`](../Edition/P/Zeta/D/DepthOnePlateauApproximation.lean#L31-L58) (`w942170`, `P.M80924 26–53`) takes the maximum of the base-approximation and stage-dominance thresholds, so the same scale can support both arguments. It sets the plateau parameter to $1/500$, but uses a separate $1/20$ cutoff when [building the tagged threshold counts](../Edition/P/Zeta/D/DepthOnePlateauApproximation.lean#L129-L142) (`P.M80924 124–137`). Repeating those counts along an extra finite coordinate preserves their unit-interval values and support bounds: the count function ignores that coordinate. The base approximation supplies the controlled input; the [dominance step](../Edition/P/Zeta/D/DepthOnePlateauApproximation.lean#L145-L183) (`P.M80924 140–178`) combines it with an admissible defect on the same scale. The proof reserves dyadic exponent slack before passing the approximation on, using `eq₁ - 3 * (1200 * sc.n) - 6 * sc.n`, and then relaxes the resulting error bounds to the requested exponents.

**Grow the stage exponents one move at a time.** [`iteration_statement_holds`](../Edition/P/Zeta/I/IterationTheoremAssembly.lean#L29-L70) (`w293010`, `P.M44983 24–65`) handles depth zero by transporting along equal moduli: the only exponent is the unchanged exponent at index zero. At positive depth the [schedule construction](../Edition/P/Zeta/I/IterationTheoremAssembly.lean#L71-L108) (`P.M44983 66–103`) extends the target exponent by the old exponent outside the active levels. This lets the scheduling lemma produce admissible increments whose total size is bounded by $m\sum_{s=0}^{m}(e'_s-e_s)$. Folding the schedule realizes the target exponents, so the weighted cost computed along the chain can be rewritten using the prescribed exponent differences.

The [transfer back to the original weights](../Edition/P/Zeta/I/IterationTheoremAssembly.lean#L109-L162) (`P.M44983 104–157`) inverts the positive weight factor left by the iteration, $1-2\,L.\mathrm{sum}\,\mathrm{smallWeight}(\Theta)$. After the scaling step the inverse restores the original weight system, and equality of the final dyadic moduli transports the local product expansion to $e'$. The proof then propagates the approximation through those equalities, rather than estimating another error for the transports.

**Convert plateaus into segment outputs.** [`segment_outputs_assembly`](../Edition/P/Zeta/S/SegmentOutputsAssembly.lean#L25-L52) (`w659873`, `P.M26647 20–47`) runs two constructions at a common scale: the asymptotic block-stack approximation uses the reduced width, while the uniform band construction uses the original width and the fraction $c_p^2/4$. Taking the maximum of their thresholds allows the block-stack construction to supply the replicated weights and dyadic exponents to the band construction.

The [segment witnesses](../Edition/P/Zeta/S/SegmentOutputsAssembly.lean#L85-L110) (`P.M26647 80–105`) use rank $\lfloor c_p m/2\rfloor$. Lean bounds this rank below by $(c_p^2/4)n$, so the density bound at the rounded rank yields the claimed lower bound on average mass. The [dominance certificate](../Edition/P/Zeta/S/SegmentOutputsAssembly.lean#L111-L142) (`P.M26647 106–137`) comes from composing the controlled block approximation with the band witness. In particular the uniform error contributes $x^{-A_1/3}$: Lean absorbs it, together with $C x^{-\max(A',A_1)}$, into $x^{-A_1/4}$ before applying the witness.

**Assemble the shifted profile and its certificate.** [`profile_family_of_stage_inputs`](../Edition/P/Zeta/P/ProfileFamilyConstructionAssembly.lean#L37-L103) (`w953440`, `P.M00410 32–98`) budgets for two applications of exponent growth: one for the initial plateau and one for the replicated profile. It takes maxima to make all the scale thresholds hold together. The integer cutoff `cutBoxAtSix` is instead a sum of four requirements: adjusted scales, initial stage growth, growth for the replicated profile, and transport back from the adjusted grid. Each requirement is bounded by the sum, so each lemma can use the same cutoff.

The [profile witnesses](../Edition/P/Zeta/P/ProfileFamilyConstructionAssembly.lean#L124-L155) (`P.M00410 119–150`) first take the plateau data and then run the segment construction. Lean returns the translated counts $g(t,k+k_0)$, using the shifted admissibility lemma to preserve the average-mass bound. For the [certificate](../Edition/P/Zeta/P/ProfileFamilyConstructionAssembly.lean#L156-L223) (`P.M00410 151–218`), Lean next changes the scale to compensate for this shift, builds the initial expansion there, and feeds it through segment dominance and replicated stage growth. It transports the resulting expansion back to the original grid. The last monotonicity step uses the shifted profile weight bound to put the transported certificate under the weight bound in the statement.

<!-- passage-translation:end -->

## Read the original

All numbered modules here are in `Arithmetic_part12of14.tar.gz`. With the archive in the repository root, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-zeros P.M29129 | cat -n | sed -n '87,195p'
```

For a focused translation, start with [`P.M30959 15–58`](../Edition/P/Zeta/E/EntireIntegerPowerProduct.lean#L20-L63). For the step specific to the critical line, trace [`P.M71019 22–149`](../Edition/P/Zeta/C/CriticalLineOrderPositivity.lean#L28-L155) alongside [`P.M50667 102–109`](../Edition/P/Zeta/T/TruncatedLaplaceExplicitFormula.lean#L108-L115) and keep the shifts and error terms explicit.
