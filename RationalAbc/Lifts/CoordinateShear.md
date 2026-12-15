# Coordinate Shears, Uniformity Preservation, and Disjoint-Slice Independence

## Problem Setup and Structural Goal

Let $E : \Omega \to (\mathbb{Z}/N\mathbb{Z})^{n+1}$ be a uniformly distributed tuple of residue classes that is independent of an auxiliary observation $Z : \Omega \to \Delta$. For a chosen index $i \in \{0,\dots,n-1\}$ and integer parameter $v \in \mathbb{Z}$, the coordinate-shear construction (`P.M23321`, lines 22–35) replaces the $i$-th entry by $E_i + v E_{i+1}$ and discards the final coordinate $E_n$. Two probabilistic properties drive the subsequent splitting argument (`P.M23321`, lines 75–135):

1. The sheared, truncated $n$-tuple remains uniformly distributed on $(\mathbb{Z}/N\mathbb{Z})^n$.
2. The active adjacent pair $(E_i, E_{i+1})$ is jointly independent of all unaffected coordinates and of $Z$.

Both properties follow purely from the additive group structure of $(\mathbb{Z}/N\mathbb{Z})^{n+1}$ and the translation invariance of the uniform law, requiring no analytic or density estimates.

## Why the Shear-and-Drop Map Preserves Uniformity

Define the map $\Phi_{i,v} : (\mathbb{Z}/N\mathbb{Z})^{n+1} \to (\mathbb{Z}/N\mathbb{Z})^n$ by
$$(\Phi_{i,v}(x))_a = \begin{cases} x_i + v x_{i+1} & \text{if } a = i, \\ x_a & \text{if } a \neq i. \end{cases}$$
Because addition and integer scaling by $v$ are linear in $x$, $\Phi_{i,v}$ is an additive group homomorphism (`P.M23321`, lines 24–28). Conceptually, $\Phi_{i,v}$ factors as the unipotent shear $S_{i,v}(x)_b = x_b + \mathbf{1}_{b=i}\, v x_{i+1}$ on $(\mathbb{Z}/N\mathbb{Z})^{n+1}$ followed by truncation to the first $n$ coordinates. Since $i + 1 \neq i$, the shear $S_{i,v}$ fixes coordinate $i+1$, making $S_{i,-v}$ its exact two-sided inverse.

For the truncated homomorphism $\Phi_{i,v}$ directly, uniformity follows from surjectivity (`P.M23321`, lines 29–35). Given any $u \in (\mathbb{Z}/N\mathbb{Z})^n$, let $\tilde{u} = (u_0,\dots,u_{n-1},0) \in (\mathbb{Z}/N\mathbb{Z})^{n+1}$ be its zero-padded extension and define the right-inverse section
$$(\sigma_{i,v}(u))_b = \tilde{u}_b - \mathbf{1}_{b=i}\, v \tilde{u}_{i+1}.$$
Using $i + 1 \neq i$ again, the $(i+1)$-st entry of $\sigma_{i,v}(u)$ equals $\tilde{u}_{i+1}$. Applying $\Phi_{i,v}$ therefore cancels the subtracted term at index $i$ while leaving every coordinate $a \neq i$ equal to $u_a$, so $\Phi_{i,v} \circ \sigma_{i,v} = \mathrm{id}$. Surjectivity ensures that every shift $d \in (\mathbb{Z}/N\mathbb{Z})^n$ lifts to $x = \sigma_{i,v}(d)$ with $\Phi_{i,v}(x) = d$. By additivity,
$$\Phi_{i,v}(E) + d = \Phi_{i,v}(E + x),$$
so translation invariance of $E$ under $x$ immediately implies translation invariance of $\Phi_{i,v}(E)$ under $d$. Equivalently, every fiber of $\Phi_{i,v}$ is a coset of $\ker \Phi_{i,v}$ and therefore carries equal weight.

## Why Disjoint Coordinate Slices Decouple from Side Data

Let $A, T \subseteq \{0,\dots,n\}$ be disjoint index sets (`P.M23321`, lines 13–20, 88–95). To see why the slice $E_A$ is independent of $(E_T, Z)$, use a *supported translation*: for any $y \in (\mathbb{Z}/N\mathbb{Z})^{n+1}$, let $\tau_A(y)$ agree with $y$ on $A$ and vanish outside $A$. For every $x \in (\mathbb{Z}/N\mathbb{Z})^{n+1}$,
- $(x + \tau_A(y))_A = y_A + x_A$, and
- $(x + \tau_A(y))_T = x_T$, since $A \cap T = \varnothing$.

Because $E$ is uniform and independent of $Z$, the joint law of $(E, Z)$ is invariant under deterministic shifts $(E, Z) \mapsto (E + d, Z)$. Introducing an independent copy $E'$ of $E$ and applying this joint shift invariance with $d = \tau_A(E')$ gives, for any test function $F$,
$$\mathbb{E}\big[F(E_A, E_T, Z)\big] = \mathbb{E}\big[F(E'_A + E_A, E_T, Z)\big].$$
Conditioning on $(E, Z)$ and applying translation invariance of the independent copy $E'$ under the shift $E$ removes $E_A$ from the first slot:
$$\mathbb{E}\big[F(E_A, E_T, Z)\big] = \mathbb{E}\big[F(E'_A, E_T, Z)\big],$$
which establishes $E_A \perp\!\!\!\perp (E_T, Z)$. Taking $A = \{b\}$ with $b \notin T$ yields single-coordinate restriction independence (`P.M23321`, lines 16–20), and restricting to images of the canonical inclusion $\iota : \{0,\dots,n-1\} \hookrightarrow \{0,\dots,n\}$ provides the inductive independence step for peeling off one coordinate at a time (`P.M23321`, lines 59–64).

## Isolating the Adjacent Pair for the Splitting Argument

For a fixed shear index $i \in \{0,\dots,n-1\}$, define the set of unaffected indices (`P.M23321`, lines 79–80):
$$O_i = \{\, a \in \{0,\dots,n-1\} \mid a \neq i \text{ and } a \neq i + 1 \,\}.$$
Under the inclusion $\iota : \{0,\dots,n-1\} \hookrightarrow \{0,\dots,n\}$, the index $i + 1$ cannot belong to $\iota(O_i)$ because every $a \in O_i$ satisfies $a \neq i + 1$ (`P.M23321`, lines 81–84). Likewise, $i \notin \{i+1\} \cup \iota(O_i)$ because $i < i + 1$ and $\iota$ is injective (`P.M23321`, lines 85–87).

Applying the supported-translation principle first to $A = \{i\}$ against $\{i+1\} \cup \iota(O_i)$ and then to $A = \{i, i+1\}$ against $\iota(O_i)$ yields (`P.M23321`, lines 88–95):
$$E_i \perp\!\!\!\perp \big(E_{i+1},\, E_{\iota(O_i)},\, Z\big) \qquad\text{and}\qquad (E_i, E_{i+1}) \perp\!\!\!\perp \big(E_{\iota(O_i)},\, Z\big).$$
In the downstream splitting theorem (`P.M23321`, lines 96–135), the shear $\Phi_{i,v}(E)$ modifies only coordinate $i$ (via $E_i + v E_{i+1}$) while leaving every coordinate indexed by $O_i$ unchanged. This decoupling ensures that the $v$-dependent contribution generated by $(E_i, E_{i+1})$ separates cleanly from the $v$-independent background sum over $O_i$ and the auxiliary variable $Z$.
