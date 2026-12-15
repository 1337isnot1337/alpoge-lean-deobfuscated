# What does it cost to copy a common color?

Take a tensor $T(a,b,d)$ indexed by three bits, supported on $a=b$.
Give each of the first two vertices its own bit as its color. The
[recording operation](Proof.lean#L16) adds a bit at every vertex and
keeps the entry exactly when the **third** added bit equals $a=b$.
The other two added bits are free. If we record at the first vertex
instead, we need only test its own bit against its added bit.

In general fix vertex labels $y$ and write $F(T)$ for the valuation of
the labeled tensor. Write $g_U$ for the valuation's function $g$ on the
labels of $U$. Let $S$ be nonempty, with $s=|S|$, and let $M$ be the
finite color set, with $m=|M|$. At each nonzero entry of $T$, the colors
$c_u(x_u)$ for $u\in S$ must all agree. If $C$ records this common color
at $q$, the [bound](Proof.lean#L120) is

$$
F(C)\le F(T)+(g_{S\cup\{q\}}-g_S)\log m.
$$

## How two diagonal costs enter

First take $q\notin S$ and $C\ne 0$. An entry witnessing nonvanishing
supplies a color, so $m>0$. The diagonal tensor for an alphabet of size
$k$ tests equality of the extra coordinates on a set $U$. Its valuation
is $g_U\log k$.

The [first estimate](Proof.lean#L21) uses the source's polynomial
degeneration and monotonicity under degeneration. The input is $T$
times a diagonal of size $2sm+1$ on $S\cup\{q\}$. The output tests
both the recording condition at $q$ and equality of the extra
coordinates on $S$. Since $q\notin S$, a local restriction can use
the recorded coordinate at $q$ and an independent diagonal coordinate
at every vertex in $S$. This gives $C$ times an $m$-symbol diagonal on $S$.
That product has nonzero factors, so their valuations add exactly.

$$
F(C)+g_S\log m\le F(T)+g_{S\cup\{q\}}\log(2sm+1).
$$

## Why the fixed overhead disappears

For the three-bit example the first estimate uses a diagonal of size
$9$. For ten copies, treating colors as ten-bit words uses just
$4\cdot 2^{10}+1=4097$ symbols. Applying the first estimate ten times
separately would cost $10\log 9$ in place of $\log 4097$.

[Bundle the copies](Proof.lean#L56) by splitting a word of pairs
into a word of indices and a word of colors. All copies pass the test
exactly when each vertex passes the word test. A nonzero product of
entries has every factor nonzero, so the support assumption holds
coordinate by coordinate. The word alphabet has size $m^n$, and

$$
\log(2sm^n+1)\le n\log m+\log(2s+1)
$$

because $m^n\ge 1$. Applying the first estimate once to the words
gives $n$ times the desired inequality with the extra constant
$g_{S\cup\{q\}}\log(2s+1)$ on the right. The same constant works for
all $n$, so the [linear comparison](Proof.lean#L79) removes it.

When $q\in S$, [one local test](Proof.lean#L108) suffices because
the support assumption already identifies every color with the one at
$q$. Here the two $g$ terms cancel. For $C=0$, nonnegativity of $F$
and monotonicity of $g$ under enlarging the label range give the bound,
even for an empty color set under Lean's logarithm convention.

## Source and replay

Original mathematics by Alpöge, Anonymous and Claude. The proof uses
the [earlier degeneration and monotonicity](../../Edition/P/Auxiliary/T/TensorDegenerationAndColorConstraints.lean#L33-L66)
and the general tensor and valuation laws from the reading edition.
It reproves the overhead estimate and all subsequent steps.

| Project 11 source | Coded name | Teaching proof |
| --- | --- | --- |
| [P.M86327 59–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L59-L61) | `w374491` | [`recordColor`](Proof.lean#L16) |
| [P.M86327 63–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L63-L84) | `w722056` | [`withOverhead`](Proof.lean#L21) |
| [P.M86327 86–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L86-L92) | `w626032` | [`bundleCopies`](Proof.lean#L56) |
| [P.M86327 94–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L94-L100) | `w405144` | [`logBudget`](Proof.lean#L68) |
| [P.M86327 102–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L102-L119) | `w145383` | [`outside`](Proof.lean#L79) |
| [P.M86327 134–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L134-L140) | `v412880.w542858` (member case) | [`inside`](Proof.lean#L108) |
| [P.M86327 121–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M86327.lean#L121-L144) | `v412880.w542858` | [`copyCost`](Proof.lean#L120) |

The [checker](Check.lean) compares all six declaration types and the body
of the recording definition. It also audits axiom dependencies.
It checks the public theorem by `rfl`, checks the private declarations
by Lean definitional equality and verifies the direct proof dependencies.
The member case is a separate teaching lemma extracted from the final proof.

```sh
lake env python3 scripts/check_examples.py Notes/CopyCost
```
