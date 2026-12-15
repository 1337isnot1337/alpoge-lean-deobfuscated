# Transfer of Model Error via Independent Coupling

The proof in `P.M89353` (lines 9–59) moves an error estimate
from $y$ to $x$ using four changes of variables. The [teaching proof](TransferModelError.lean)
works in a metric cone $F$ with a Hadamard space structure and a
commutative pairing $\boxplus_2$. It takes the support, independence,
change of variables and attachment rules as fields of `Model`.
Constructing the model from the prime and the dense witness in the
archive is a separate step.

Let $\Gamma$ be a finite abelian group and $\Delta$ an auxiliary state space.
Over the base sample space $\Omega$ (`w131897`, `P.M89353:10`), let $x, y : (\Omega \to \Gamma) \to F$
be maps such that $x$ is equivariant (`Eqv`, `P.M89353:10`) and $y$ is regular (`w762319`, `P.M89353:10`).
Fix an auxiliary random variable $Z : \Omega \to \Delta$, a model $f : \Delta \to \Gamma$,
and an element $z \in F$ supported on $Z$ (`v050344`, `P.M89353:11`).

## Hypotheses and Main Estimate

Assume two quantitative distance bounds for real constants $a, b \in \mathbb{R}$:
- **Independent shift bound (`w838105`, `P.M89353:22`):** for every pair
  $A, D : \Omega \to \Gamma$ satisfying `M.pairIndependent A D` (there is no
  separate uniformity hypothesis in `ShiftError`), $d(x(A + D) \boxplus_2 y(D),\, x(A) \boxplus_2 y(D)) \le a$.
- **Model shift bound on $y$ (`w074979`, `P.M89353:29`):** for every uniform $D : \Omega \to \Gamma$
  independent of $Z$, $d(y(D + f \circ Z) \boxplus_2 z,\, y(D) \boxplus_2 z) \le b$.

The teaching theorem `transfer_model_error` (`P.M89353:34–59`) transfers the model-shift error bound from $y$ to $x$.
It gives the following estimate for every uniform $E : \Omega \to \Gamma$ independent of $Z$,
$$d\bigl(x(E + f \circ Z) \boxplus_2 z,\; x(E) \boxplus_2 z\bigr) \le 2a + 2b.$$

## Reassociation and One-Step Shift Estimates

1. **Two-way reassociation (`w007543`, `P.M89353:9-18`).** For any admissible triple $(A, D, Z)$
   (`v810589`, `P.M89353:11`), the elements $x(A)$ and $z$ are jointly supported on $(A, Z)$ by
   `supportFirst` and `supportSecond`. The model assumes that $y$ is
   regular. For an admissible triple, the attachment law (`w408906`) and commutativity (`w661912`) give
   $$y(D) \boxplus_2 (x(A) \boxplus_2 z) = (x(A) \boxplus_2 y(D)) \boxplus_2 z = (y(D) \boxplus_2 z) \boxplus_2 x(A).$$
2. **Shifting $x$ by $D$ (`w838914`, `P.M89353:20-25`).** Applying the first identity of `w007543` to
   the left-sheared triple $(A + D, D, Z)$ (`P.M89353:24`) and to $(A, D, Z)$ isolates $z$ on the right.
   Contraction of $\boxplus_2$ (`w478103`) drops $z$, and pairwise independence (`w405995`) with `w838105` gives
   $d(y(D) \boxplus_2 (x(A + D) \boxplus_2 z),\, y(D) \boxplus_2 (x(A) \boxplus_2 z)) \le a$.
3. **Shifting $y$ by $f \circ Z$ (`w024130`, `P.M89353:27-32`).** Applying the second identity of `w007543`
   to the right-sheared triple $(A, D + f \circ Z, Z)$ (`P.M89353:31`) and to $(A, D, Z)$ isolates $x(A)$ on
   the right. Contraction (`w478103`) drops $x(A)$, and uniformity plus independence of $D$ from $Z$
   (`w947007`, `w160686`) with `w074979` yields
   $d(y(D + f \circ Z) \boxplus_2 (x(A) \boxplus_2 z),\, y(D) \boxplus_2 (x(A) \boxplus_2 z)) \le b$.

## Four-Step Coupling Proof (`w659575`, `P.M89353:34-59`)

Draw a fresh variable $D : \Omega \to \Gamma$ completing $(E, Z)$ to an admissible triple $(E, D, Z)$
(`w445927`, `P.M89353:36`). Both $x(E + f \circ Z) \boxplus_2 z$ and $x(E) \boxplus_2 z$ are jointly
supported on $(E, Z)$ by shift stability (`w733382`) and closure of support under $\boxplus_2$ (`w140289`,
`P.M89353:38-42`). Hence left-attaching the independent factor $y(D)$ is an isometry (`w408906`, `P.M89353:41-42`).
Setting $S = (E + f \circ Z) + D = E + (D + f \circ Z)$ (`w154686`, `P.M89353:37`), form the five-point chain:
- $P_0 = y(D) \boxplus_2 (x(E + f \circ Z) \boxplus_2 z)$ and $P_1 = y(D) \boxplus_2 (x(S) \boxplus_2 z)$,
- $P_2 = y(D + f \circ Z) \boxplus_2 (x(S) \boxplus_2 z)$ and $P_3 = y(D + f \circ Z) \boxplus_2 (x(E) \boxplus_2 z)$,
- $P_4 = y(D) \boxplus_2 (x(E) \boxplus_2 z)$.

Applying `w838914` and `w024130` to the left-sheared, double left-sheared, right-sheared, and base
triples (`P.M89353:43-51`) together with metric symmetry (`P.M89353:52-53`) produces $d(P_0, P_1) \le a$,
$d(P_1, P_2) \le b$, $d(P_2, P_3) \le a$, and $d(P_3, P_4) \le b$. Applying the triangle inequality across
$P_0, P_1, P_2, P_3, P_4$ (`P.M89353:54-59`) gives $d(P_0, P_4) \le 2a + 2b$, establishing the transfer bound.
