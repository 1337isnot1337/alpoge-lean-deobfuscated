# Artin holomorphy and the sign of an order of vanishing

An integer combination of induced characters leads to a product of entire functions with **possibly negative exponents**.
To extend that product holomorphically, the proof needs a nonnegative total order of vanishing at every point.
The difficult case is the critical line. There the proof turns the order into a pairing with a character and argues that the pairing is nonnegative.

This guide follows the Alpöge–Anonymous–Claude `project-zeros` source. The [reading edition entry](../EntryPoints/project-zeros/ArtinHolomorphy.lean#L12-L15) names the imported theorem `holomorphyProof`.
The guide traces the argument in the archive without a fresh Lean build or independent verification of the estimates.

## The precise target

In `Statements.ArtinHolomorphy 42–58`, $L/K$ is Galois and $\rho$ is a finite-dimensional complex representation of $\operatorname{Gal}(L/K)$.
The space is nonzero, every stable submodule is zero or the whole space, and some group element acts nontrivially.

1. For each finite prime $v$ of $K$ there exists a valid Euler factor $P_v$.
2. For **every** family of valid factors there is an entire $f$ such that, for $\Re s>1$,

$$
\prod_v P_v((Nv)^{-s})^{-1}=f(s).
$$

`HasProd` asserts convergence to this value. The statement does not require the Euler product to converge on the rest of the plane.

The source entry `Statements.ArtinHolomorphyProved 1–4` uses `w920300.v556251.w562178` directly.
`P.M58662 25–38` and `P.M58662 52–61` spell out the matching internal definitions.
The route through `P.M13623 13–14`, `P.M86128 18–19` and `P.M18124 25–29` reaches `w831666` in `P.M20676 64–87`.

### What irreducibility buys

The stronger intermediate theorem `w619974`, of type `w934547` (`P.M62342 30–38`), treats any finite-dimensional $\rho$ and a given valid family.
It gives an entire $f$ whose zeros in $\Re s>0$ lie on $\Re s=1/2$ and whose Euler product formula has value $f(s)/(s-1)^m$, with $m=\dim V^{\operatorname{Gal}(L/K)}$.
`P.M20676 72–87` observes that the invariant subspace is stable. If it were everything then all elements would act trivially.
Irreducibility therefore gives $m=0$. The public theorem keeps the entire continuation and discards the extra zero-location conclusion.

## Local factors, including the ramified ones

`Statements.ArtinHolomorphy 27–40` chooses a prime $Q$ over $v$ and an arithmetic Frobenius lift $\sigma$ acting as $x\mapsto x^{Nv}$ modulo $Q$.
The operator $A$ acts by $\rho(\sigma)$ on $V^{I_Q}$, the subspace fixed by inertia, and $P_v(z)=\det(1-zA)$.
This local invariant space can differ from the global invariant space determining $m$.

* `w499763` (`P.M30947 16–18` and `P.M30947 34–72`) obtains $Q$ by integrality and chooses a lift stabilizing $Q$. Conjugation by $\sigma^{-1}$ preserves inertia, so $A$ restricts to the required space.
* For $j\ge1$, `P.M82919 23–39` defines a character average over **pairs** consisting of a prime above $v$ and an automorphism acting modulo that prime by the $(Nv)^j$ power map. Denote the average of $\chi$ by $b_{v,j}(\chi)$.
* `w236791` (`P.M43301 161–166`) identifies $b_{v,j}(\chi_\rho)$ with $\operatorname{tr}(A^j)$ for each valid choice. This handles the dependence on the chosen lift.
* `P.M81545 41–76` uses $A^{\operatorname{ord}(\sigma)}=1$ and the trace expansion of the inverse determinant for $|z|<1$ (`P.M41335 32–43`). It assembles the local expansions into `w434123`.

Write $\mathcal L$ for `w258296`. On $\Re s>1$ this gives

$$
\mathcal L(\chi,s)=\sum_v\sum_{j\ge1}b_{v,j}(\chi)\frac{(Nv)^{-js}}j,\qquad
\prod_v P_v((Nv)^{-s})^{-1}=\exp\mathcal L(\chi_\rho,s).
$$

## From a representation to an integer product

`P.M20676 26–52` passes to a Galois overfield $M/\mathbb Q$ (`P.M19830 11–29`).
It pulls the representation back to $\operatorname{Gal}(M/K)$ and induces it to $G=\operatorname{Gal}(M/\mathbb Q)$.
`P.M52468 18–19` defines the resulting character $\chi$.
`P.M53769 46–58` preserves the invariant dimension and `P.M05175 23–33` preserves $\mathcal L$ for $\Re s>1$.

The finite-group input `w246187` (`P.M58902 21–22`) packages the results in `P.M41277 20–74`.
Brauer induction supplies subgroups $H_i$, one-dimensional characters $\psi_i$ and integers $n_i$ such that

$$
\chi=\sum_i n_i\chi_i,\qquad \chi_i=\operatorname{Ind}_{H_i}^G\psi_i.
$$

Let $e_i=1$ for the trivial $\psi_i$ and $0$ otherwise (`P.M51632 19–20`).
Averaging characters gives $\sum_i n_i e_i=m$ (`P.M29129 123–126`).
`w201118` (`P.M28332 130–134`) gives entire $F_i$ agreeing with $(s-1)^{e_i}\exp\mathcal L(\chi_i,s)$ on $\Re s>1$.
Its inputs include continuation of ideal-character series and a correspondence matching local and real-place data (`P.M79029 46–53`, `P.M84816 14–22`, `P.M73338 36–44`).

`w763718` (`P.M29129 65–71`) now gives $\prod_i F_i(s)^{n_i}=(s-1)^m\exp\mathcal L(\chi,s)$ in this half-plane.
The central task of `w991658` (`P.M29129 87–104`) is to show that

$$
N(z)=\sum_i n_i\operatorname{ord}_z(F_i)\ge0
$$

for **every** complex $z$. The factors are nonzero on $\Re s>1$, so none vanishes identically.

## Away from the critical line

For a complex conjugation $\tau\in G$ set $a_i=(\chi_i(1)+\chi_i(\tau))/2$ and $b_i=(\chi_i(1)-\chi_i(\tau))/2$.
`P.M98843 56–62` constructs entire $\Xi_i$ satisfying
$\Xi_i(s)=s^{e_i}\Gamma_{\mathbb R}(s)^{a_i}\Gamma_{\mathbb R}(s+1)^{b_i}F_i(s)$ for $\Re s>0$.

Why can the proof use $\Xi_i(z)\ne0$ when $\Re z\ne1/2$?
`P.M73415 18–49` groups all powers of $\psi_i$.
The sum of the corresponding induced characters is induced from the trivial character on the kernel.
The product of their completed functions, with a discriminant factor, matches a completed Dedekind zeta function.
`P.M73415 92–130` extends the identity by analyticity and extracts the desired factor from a nonzero product.
This step uses the completion and right half-plane nonvanishing inputs discussed in the [ERH guide](ERH.md#the-two-inputs-have-different-jobs).

`w074658` (`P.M02924 88–98`) converts this into exact orders for $F_i$.
Put $A=\sum_i n_i a_i$ and $B=\sum_i n_i b_i$.

| Point off the critical line | $N(z)$ |
| --- | --- |
| $0$ | $A-m$ |
| Negative even integer | $A$ |
| Negative odd integer | $B$ |
| Any other such point | $0$ |

The correction at zero comes from $s^{e_i}$. `P.M29129 127–133` establishes $B\ge0$ and $A\ge m$ using character positivity.
Concretely, $A$ and $B$ are the multiplicities of the $+1$ and $-1$ eigenspaces for $\tau$ on the induced representation, and every globally invariant vector lies in the first.
`P.M29129 148–177` carries out the sign calculation.

## On the critical line

Set $z_\gamma=1/2+i\gamma$.
`P.M98670 16–39` packages a finite family of entire functions $D_k$ and coefficients $c_{\sigma k}$ with a prime-power identity for their logarithmic derivatives.
`P.M78042 188–198` begins the construction of this data.
For a rational prime $p$ away from the discriminant, the weight `w761053` (`P.M29208 50–55`) is the fraction of primes over $p$ with a given arithmetic Frobenius. The weight vanishes at primes dividing the discriminant.

Define $\theta_\gamma(\sigma)=\sum_k c_{\sigma k}\operatorname{ord}_{z_\gamma}(D_k)$.
The bridge `v490586` in `P.M28572 16–19` identifies each $\operatorname{ord}_{z_\gamma}(F_i)$ with $\sum_{\sigma\in G}\theta_\gamma(\sigma)\chi_i(\sigma)$.
Thus `P.M29129 134–147` computes

$$
N(z_\gamma)=\sum_{\sigma\in G}\theta_\gamma(\sigma)\chi(\sigma).
$$

There is no complex conjugate on $\chi$ in this formula.
The left side is an integer. The character lemma `w897420` (`P.M41277 26–38`) gives a nonnegative real part on the right provided that, for every $\varphi:G\to\mathbb C$,

$$
\Re\sum_{\sigma\in G}\theta_\gamma(\sigma)
   \sum_{\tau\in G}\varphi(\sigma\tau)\overline{\varphi(\tau)}\ge0.
$$

This is `w959766`. Its proof needs an additional arithmetic estimate beyond the zero-free half-plane.

### Where the positivity comes from

1. **The central value.** `P.M29129 104–122` uses the trivial character of $G$ to identify $\sum_\sigma\theta_\gamma(\sigma)$ with the order of an entire function agreeing with $(s-1)\zeta_{\mathbb Q}(s)$.
   `P.M88604 54–88` uses the nonvanishing of the Riemann zeta function at $1/2$, giving $\sum_\sigma\theta_0(\sigma)=0$.
   This does not say that every $F_i(1/2)$ is nonzero.
2. **A bound involving prime powers.** `P.M86128 7–13` combines the arithmetic record `w257672` (`P.M26845 13–15`) and the additional estimate `w314569` (`P.M42831 18–23`) through `P.M92361 17–20`.
   The result `w285283` in `P.M45704 23–53` bounds a weighted sum of correlations between $f_\tau(u-j\log p)$ and $f_{c^j\tau}(u)$.
   Its quantifiers produce special test functions at arbitrarily large $T$. An arbitrary test function need not satisfy that bound.
3. **Contradiction.** `P.M20676 46–49` invokes `w184098` (`P.M71019 22–33`).
   If positivity fails, `P.M90937 16–24` produces a bounded $\psi$ and $\kappa>0$.
   With $R=u_0\log(1+T/u_0)$ the logarithmic-derivative integral is bounded above by $-\kappa R^2+C(R+u_0)$ for sufficiently small positive shifts.
   The test on $[0,T]$ is $u_0(1+\Re(\psi(\tau)e^{i\gamma u}))/(u_0+u)$ (`P.M04716 32–47`).
4. **Why the sign matters.** The explicit identity `P.M50667 102–109` **subtracts** this integral divided by $2\pi$ when expressing a damped prime-power sum.
   `P.M32764 21–37` supplies admissible approximations with error bounds.
   `P.M71019 55–81` chooses the shift and `P.M71019 139–149` compares the resulting lower and upper bounds to reach a contradiction.

Two error terms are controlled by the same sum of squared norms. `P.M35945 16–21` bounds the integral from the pole term below, while `P.M99978 130–133` bounds the damped prime sum above by the sum with small primes omitted plus this kind of error. The approximation bounds, the error estimates in this comparison and the proof of `w314569` deserve separate translations.

## Filling in the removable singularities

`w725925` (`P.M30959 15–58`) uses the meromorphic normal form of the integer product.
Its order at every point is $N(z)$, now nonnegative. Hence the normal form is entire and agrees with the product wherever all factors are nonzero.
For example, $(s-a)^2/(s-a)$ extends with a simple zero at $a$. Equal numerator and denominator orders would instead leave a nonzero value there.
This is why the Lean proof states agreement with the raw product only where the factors are nonzero.

`P.M29129 178–195` checks the zero condition and recovers the series identity.
`P.M20676 49–52` transfers that identity back to the original Euler product. Irreducibility removes the remaining power of $s-1$.

## Read the original

All numbered modules here are in `Arithmetic_part12of14.tar.gz`. With the archive in the repository root, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-zeros P.M29129 | cat -n | sed -n '87,195p'
```

For a focused translation, start with `P.M30959 15–58`. For the step specific to the critical line, trace `P.M71019 22–149` alongside `P.M50667 102–109` and keep the shifts and error terms explicit.
