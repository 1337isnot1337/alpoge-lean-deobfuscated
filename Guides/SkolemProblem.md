# Skolem’s problem and the first zero

A late zero can have two explanations. The entire residue class may vanish, or there may be an exceptional cancellation.
The central estimate in this proof rules out exceptional cancellations beyond a computable threshold.
One additional period then suffices to search for a first zero.

The [entry point](../EntryPoints/project-03/SkolemProblem.lean#L78-L100) collects seven results from the Alpöge–Anonymous–Claude archive `project-03`.
Write **S** for `Statements.SkolemProblem`. Its conjunction (**S** 172–179) has three themes.

| Clauses | Input | Conclusion |
| --- | --- | --- |
| 1, 2 | Two lists of integers | Decide existence of a zero and compute a finite description of all zeros |
| 3, 4, 6 | Order $N$ and size bound $M$ | Explicit computable bound on a first zero, and periodicity of the zero predicate beyond the bound |
| 5, 7 | Simple recurrence in the second convention below | Decide nonnegativity, with explicit thresholds for eventual and global nonnegativity |

This guide follows the source and identifies where it imports its arithmetic estimates. It does not independently verify the estimates or run the algorithms.

## Which way does the coefficient list go?

For zero detection let $N$ be the length of the coefficient list $c$ and store a window of $N$ consecutive terms.
The state shifts left and appends

$$
u_{m+N}=\sum_{i=0}^{N-1}c_i u_{m+N-1-i}.
$$

This is `Fin.rev` in **S** 20–33. The initial list is read with a default of zero and only its first $N$ positions matter.
When $N=0$ the sequence is identically zero. No separability or nonzero constant term is required.

The sign questions in **S** 47–55 and 142–158 instead use
$u_{m+k}=\sum_{i<k}a_i u_{m+i}$, with a list promise of equal lengths.
For matching lengths, reverse the **coefficients** to describe the same sequence. Keep the initial terms in their original order.

For example, take coefficients `[2, -1]` and initial terms `[1, 0]`.

* The zero convention gives $1,0,-1,-2,-3,\ldots$ since $u_m=1-m$. The characteristic polynomial is $(X-1)^2$. The zero at $1$ is isolated.
* With the same lists the sign convention gives $1,0,2,-2,6,\ldots$ since $u_{m+2}=2u_m-u_{m+1}$.
* With coefficients `[-1, 2]` the sign convention gives the first sequence again. Its repeated root excludes it from the simple sign theorem here.

## The last coefficient may vanish

The proof works by induction on order in `P.M55575 17–41`.
Suppose the order is $n+1$. If $c_n=0$, the oldest term plays no role in the next step.
The shifted sequence $v_j=u_{j+1}$ has order $n$ with coefficients $c_0,\ldots,c_{n-1}$ and initial terms $u_1,\ldots,u_n$.
`P.M49425 21–48` proves the shift identity, including the drop to order zero.

The induction needs a threshold that pays for the shift and a new period divisible by the previous period.
Both checks occur in `P.M55575 25–36`.
For example, `[1, 0]` with initial terms `[0, 3]` gives $0,3,3,\ldots$. Dropping the initial term preserves the tail but loses a zero. The prefix search below keeps it.

## Splitting the nonsingular recurrence

Assume now that the order $N$ is positive and $c_{N-1}\ne0$.
Over the splitting field $K$ of $X^N-\sum_i c_i X^{N-1-i}$ the sequence has the form

$$
D u_j=\sum_i P_i(j)\alpha_i^j,\qquad D\ne0.
$$

`P.M40951 11–21` fixes the polynomial and notation. `P.M24575 17–46` enumerates the distinct nonzero roots $\alpha_i$, records their multiplicities and uses interpolation to obtain $D$ and the $P_i$.
For a root of multiplicity $e_i$, a nonzero $P_i$ has degree below $e_i$.
`P.M24575 47–80` checks the recurrence on the terms $j^h\alpha_i^j$ and uses agreement of the first $N$ terms.
The bounds on the algebraic integers and their conjugates are in `P.M75280 61–68`.

The action of the Galois group on the roots gives $[K:\mathbb Q]\le N!$, and the roots generate $K$ (`P.M50225 24–58`).
Write $F=N!$ and

$$
L=\big((2F)^{F+1}\big)!.
$$

This is `skolemPeriod` in **S** 57 and 69–72.
`P.M67970 62–67` gives an exponent for all roots of unity in $K$. `P.M28172 27–33` shows it divides $L$.
For each $0\le r<L$, substitute $j=Lm+r$ and collect equal powers $b=\alpha_i^L$.

$$
D u_{Lm+r}=\sum_b Q_b(m)b^m,\qquad
Q_b(X)=\sum_{\alpha_i^L=b}\alpha_i^r P_i(LX+r).
$$

`P.M10217 48–68` drops identically zero $Q_b$. Distinct remaining bases have no root of unity as their quotient.
Indeed, if $(\alpha_i^L/\alpha_j^L)^h=1$ for some positive $h$, then $\alpha_i/\alpha_j$ is torsion, so already $\alpha_i^L=\alpha_j^L$.

## Why a sufficiently late zero forces the entire class to vanish

Read `P.M75280 92–104` for the precise implication. Its proof is `w366719` in `P.M28172 25–86`.
An empty sum gives zero at every index of this class. Otherwise suppose the sum vanishes at $m$.

**Every polynomial evaluates to zero.** Choose any surviving $Q_b$. Its leading coefficient is a nonzero algebraic integer, so some embedding gives it absolute value at least one.
All coefficients have absolute value at most a common $R$ in that embedding.
The Cauchy root bound gives $m\le R+1$ (`P.M97121 10–49`). This is the branch in `P.M28172 49–54`.

**At least one polynomial evaluates to a nonzero value.** Here the proof uses the arithmetic estimate in `P.M44426 86–99`.
For $n$ bases, polynomial degrees bounded by $e$ and field degree $d$, the estimate bounds the index by

$$
|m|\le A(n,e,d)\big(1+h_e(b,Q)+\log|\operatorname{disc} K|\big).
$$

Here $h_e$ is the height of the base tuple plus the sum of the heights of the coefficient tuples through degree $e$.
The estimate requires the non-torsion quotient condition **and** a nonzero evaluation. This explains the preceding branch.
A second estimate (`P.M44426 139–144`) bounds the log discriminant by $C(n_0,d)$ times one plus the height of a generating tuple of length $n_0$.
The proof uses the original roots as generators, even if grouping the powers eliminated some of them.

`P.M28172 55–86` bounds these contributions and obtains a contradiction above the class threshold.
`P.M50225 59–71` translates back from $m$ to $j$ by division with remainder and cancels $D$.
The resulting theorem controls whether a term is zero. The values $u_j$ themselves need not become periodic.

## From periodicity to a decision

Let $B$ be the internal threshold. `ZerosPeriodicFrom` compares two indices only when **both are strictly greater** than $B$.
If $k>B+L$ is a zero, then

$$
k'=B+1+((k-B-1)\bmod L)
$$

is another zero with $B<k'\le B+L$. This is `P.M14204 8–20`.
The two internal bounds differ by exactly $L$ (`P.M40951 41–49`). `P.M85133 27–38` assembles periodicity and then the bounded search using this lemma.

* **Decision.** `P.M29899 24–25` takes the maximum absolute value in the two input lists, defaulting to zero. `P.M29899 60–66` and `P.M29899 106–120` test indices from zero through the witness bound inclusively.
* **Whole zero set.** `P.M96593 15–28` uses a different size majorant, the maximum natural encoding of an entry. `P.M96593 52–58` lists zeros through $B$ and, for each zero $s$ in $[B+1,B+L]$, outputs the progression $(s,L)$. The test is $s\le k$ and $k\bmod L=s\bmod L$ (**S** 35–37). `P.M96593 113–139` proves both directions.

`P.M59839 19–38` supplies computable bounds for these procedures using the arithmetic results in `P.M21545 52–62`.
The public formula `skolemExplicit` (**S** 94–102) is a separate upper bound.
Its proof uses $C(n,d)=2d^3$ (`P.M83133 9`), and an explicit $A$ from `P.M15024 22–36` and `P.M15024 354–365`.
`P.M74068 100–118` bounds the internal search limit by the formula. `P.M44661 5–12` uses the larger limit for periodicity as well.
`P.M72402 45–64` proves primitive recursiveness and hence computability. Even at order two the displayed period is $64!$. No practical runtime guarantee follows.

## The two sign thresholds

For the second coefficient convention require the characteristic polynomial to be separable with nonzero constant term and the coefficients and initial terms bounded in absolute value by $H$.
Starting at $k!+H+490$, iterate $x\mapsto2^x$ seven times to get $T$ (**S** 124–130 and 166–168).

* If the sequence is eventually nonnegative, then $u_m\ge0$ for every $m\ge T$.
* If $u_m\ge0$ for every $m\le T$, then $u_m\ge0$ for every $m$.

The second implication needs a way to detect late failures even without an eventual sign hypothesis.
In `P.M76481 130–199`, assume a negative term beyond the proposed finite test. Pass to its residue class and use agreement of signs with the dominant sum.
An imported bound on a negative value of the dominant sum gives another negative term in the same class inside the tested prefix, a contradiction.
`P.M76481 201–209` supplies two results. `P.M76209 159–182` enlarges their cutoffs to the same explicit $T$.
The list decision in `P.M89629 22–30` uses computable bounds via `P.M01656 45–52`.
The [companion positivity entry point](../EntryPoints/project-03/SkolemPositivity.lean#L126-L142) gives another route for simple lists and also addresses eventual positivity.

`Statements.SkolemProblemProved 33–50` identifies the conjunction by reflexivity and supplies each theorem.
To read the two cancellation cases use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-03 P.M28172
python3 scripts/inventory.py --read . project-03 P.M28172 | cat -n | sed -n '25,86p'
```
