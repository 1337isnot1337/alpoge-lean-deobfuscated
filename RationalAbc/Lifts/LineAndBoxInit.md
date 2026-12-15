# Line Averages and Initialization of the Lift Box

Two bridge arguments in Project 11 connect one-step metric-cone estimates to global
inductive invariants: transporting residue-class averaging bounds onto injectively
labelled integer lines (`P.M16024`, lines 11–55), and assembling scaled coordinate
lifts into an initial box with zero shift error (`P.M48471`, lines 12–57).

## 1. Line-Average Transport (`P.M16024`, lines 11–55)

On a $k$-point integer line $c_1, \dots, c_k \in \mathbb{Z}$ with distinct residues
modulo $p$, the theorem controls both the splitting error for combining $x(c_i)$ with
an auxiliary sequence $y_i$ and the concentration of the line mean around any $x(s)$:

- **Tower functoriality and descent** (`P.M16024`, lines 13–26). For $j + 1 \le n$,
  lifting from level $j$ to $j+1$ and then to $n$ equals lifting directly to $n$.
  Combined with radial scaling of the shift law, this identifies $x(t)$ with a
  residue-indexed family at $t \bmod p$ and reduces $(E_1, E_2)$ modulo $p^{j+1}$.
- **Fiberwise persistence of independence** (`P.M16024`, lines 27–29). Modular
  reduction preserves uniformity, and $(r(E_1), r(E_2))$ factors deterministically
  through $(E_1, E_2)$, so monotonicity of independence carries independence from
  the auxiliary variable $Z$ directly down to level $j+1$.
- **Injective reindexing and extension** (`P.M16024`, lines 30, 34–38). Injectivity
  of $i \mapsto c_i \bmod p$ yields a support $S \subseteq \mathbb{Z}/p\mathbb{Z}$
  of size $|S| = k$, so $(y_i)$ extends uniquely on $S$ while preserving goodness.
  Reindexing turns the line means into averages over $S$, invoking one-step splitting.
- **Support threshold and concentration** (`P.M16024`, lines 39–53). Combining
  $2e^{\varepsilon} \le 3$ with $|S| = k \ge 3$ verifies $2e^{\varepsilon} \le |S|$
  (`P.M16024`, lines 39–44). Evaluating the convex interpolation at $1 - 1 = 0$ and
  pulling scaling through the cone family (`P.M16024`, lines 46–50) identifies $x(s)$
  with the scaled base at $s \bmod p$, giving concentration of the line mean.

## 2. Initialization of the Lift Box (`P.M48471`, lines 12–57)

The initial box aggregates $n$ radially scaled coordinate lifts at levels $n - i \le n$:

- **Scaled coordinate invariants** (`P.M48471`, lines 12–16). Homogeneity of the
  cone move and binary combination under scaling by $a \in \mathbb{R}_{\ge 0}$
  preserves coordinate equivariance and domination under independent shifts.
- **Global equivariance** (`P.M48471`, lines 18–20). Because the cone move
  distributes over $n$-fold aggregation and sample transformations act coordinatewise,
  coordinate equivariance lifts immediately to equivariance of the initial box.
- **Box domination via splitting** (`P.M48471`, lines 22–45). For a jointly uniform
  independent pair $(E, E')$, each $E_i + E'_i$ stays uniform, independent of $E'_i$,
  and—like $E_i$—factors through $(E_i, E'_i)$ (`P.M48471`, lines 24–29, 42–44).
  Decomposing the reference and splitting combination inside the aggregate
  (`P.M48471`, lines 32–41) reduces box domination to coordinate domination.
- **Channel restriction and zero initial error** (`P.M48471`, lines 49–57). The
  shift principle renders any equivariant, dominated box invariant under independent
  shifts $\varphi(Y)$. Since the channel reads only coordinates named in $I$, it
  factors through the $I$-restricted sample (`P.M48471`, lines 51–54), transferring
  independence to the channel and yielding exact shift distance $0$.
