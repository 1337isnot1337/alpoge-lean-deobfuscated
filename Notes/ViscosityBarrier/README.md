# Why add a small bowl to prove a maximum principle?

On $[-1,1]$ compare $w(x)=|x|$ with the constant $h=1$. They agree at
both ends, and we want $w\le h$ in between. The second derivative of
$w$ is zero away from the corner, so at an interior maximum of $w-h$
second derivatives would only give $0\le 0$. Nothing is contradicted.

Now add the bowl $\varepsilon x^2$ with $\varepsilon>0$. At an interior
maximum of $|x|-1+\varepsilon x^2$, the function $\psi=1-\varepsilon x^2$
would touch $|x|$ from above, up to a constant. But
$\psi''=-2\varepsilon$ is negative. The maximum therefore sits at
$x=\pm1$, where the value is $\varepsilon$. This gives
$|x|\le 1+\varepsilon(1-x^2)$, and we let $\varepsilon\to0$.

## The test replaces second derivatives of w

The source never differentiates $w$. It says $\Delta w\ge0$ through
smooth functions $\psi$: whenever $w-\psi$ has a local maximum at an
interior point $y$, we must have $\Delta\psi(y)\ge0$. A corner such as
the one of $|x|$ is harmless, since no smooth function touches it from
above. [Lean checks](Check.lean#L22) that $|x|$ passes the test.
For a smooth $w$ the test says exactly that $\Delta w\ge0$ at every
interior point. [The proof](Proof.lean#L128) tests $w$ against itself in
one direction and uses the second derivative at a maximum in the other.

## How much does a negative Laplacian cost?

Weaken the requirement to $\Delta\psi(y)\ge-M$. In dimension $d$ the
bowl $\varepsilon\lVert x\rVert^2$ has Laplacian $2d\varepsilon$. Let $h$
be smooth with $\Delta h\le0$ in the ball of radius $r$, and suppose
$w\le h$ on the sphere. If $2d\varepsilon>M$, then
$\psi=h-\varepsilon\lVert x\rVert^2$ has Laplacian below $-M$, so it
cannot touch $w$ from above inside. [The maximum of](Proof.lean#L51)
$w-h+\varepsilon\lVert x\rVert^2$ is on the sphere, and its value there is at
most $\varepsilon r^2$. Letting $\varepsilon$ decrease to $M/(2d)$
gives [the comparison](Proof.lean#L67)

$$
w(x)\le h(x)+\frac{M}{2d}\bigl(r^2-\lVert x\rVert^2\bigr).
$$

For $d=3$, $M=6$ and $r=1$ the extra term is $1-\lVert x\rVert^2$.
The constant cannot be improved. With $h=0$,
[equality holds](Check.lean#L51) for
$w=\frac{M}{2d}(r^2-\lVert x\rVert^2)$, whose Laplacian is $-M$. The
source is the case $M=0$, where the extra term disappears.

Applying the case $M=0$ to $F-H$ and $H-F$ shows that two smooth functions with
equal Laplacians in the ball and equal values on the sphere
[agree throughout the ball](Proof.lean#L141).

## Where is each hypothesis used?

- **Upper semicontinuity** makes the maximum exist on the closed ball.
  Take $w=x^2$ on $(-1,1)$ and $w(\pm1)=0$. The test holds inside and
  $w\le0$ at the ends, yet $w(1/2)=1/4$. The supremum 1 is
  approached at the ends and never attained. [Lean checks the failure](Check.lean#L67).
- **Positive dimension** gives the bowl a nonzero Laplacian. For
  $d=0$ the ball is one point and its sphere is empty, so the boundary
  condition [says nothing](Check.lean#L82).
- **The sign of Δh** is needed only inside the ball. The source
  assumes $\Delta h=0$ on the whole space. Both versions ask $h$ to be
  smooth on the whole space, because the test functions are.

## Source and replay

Adapted from project 01 of Alpöge, Anonymous and Claude, P.M20048.
The original line numbers below link to the reading edition.

| Passage | Coded name | Teaching proof |
| --- | --- | --- |
| [10–36](../../Edition/P/Hyperbolicity/V/ViscosityMaximumPrinciple.lean#L16-L42) | private lemmas | Laplacians of [a difference](Proof.lean#L26) and of [the bowl](Proof.lean#L37). |
| [38–82](../../Edition/P/Hyperbolicity/V/ViscosityMaximumPrinciple.lean#L44-L88) | private `w357254` | [A second derivative at a maximum](Proof.lean#L95) is at most zero, since otherwise the point is also a local minimum. The source uses the mean value theorem. |
| [84–135](../../Edition/P/Hyperbolicity/V/ViscosityMaximumPrinciple.lean#L90-L141) | `w499578` | [`comparison`](Proof.lean#L67) allows any $M$ and a superharmonic $h$. |
| [138–173](../../Edition/P/Hyperbolicity/V/ViscosityMaximumPrinciple.lean#L144-L179) | `w091199` | [`unique_solution`](Proof.lean#L141) compares two functions with the same Laplacian. |

The source applies the comparison on balls of radius $t<1$ to prove a
[mean value inequality](../../Edition/P/Hyperbolicity/S/SubMeanValueFromTestFunctions.lean#L23)
for functions satisfying the test. That later step, which also needs
harmonic functions with prescribed values on spheres, is outside this note.

[Check.lean](Check.lean) derives both source statements from the new
proofs, checks the examples above, and audits axioms and direct
dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/ViscosityBarrier
```
