# Two-point identities and normalized test families

[TwoPointIdentities.lean](TwoPointIdentities.lean) translates two calculations
from project 11 of Alpöge–Anonymous–Claude. The first uses only the geometry
of a Hadamard metric cone. Its application to the tower starts **after** a
decomposition into two components. The second normalizes a proposed test
family **assuming** the interpolation estimates. The construction of that
family in the archive requires further inputs.

## Why the endpoint inequality is an equality

Write $B = x \boxplus_2 y$ for the [doubled geodesic midpoint](MetricCone.lean#L283).
The polar pairing is $\langle x,y\rangle=(\|x\|^2+\|y\|^2-d(x,y)^2)/2$.
The proof of [coneInner_left_box](TwoPointIdentities.lean#L68) uses the
[polar inequality](ConeAlgebra.lean#L107) three times. At $z=x$ and $z=y$ it gives

$$
\begin{aligned}
\langle x,B\rangle &\ge \|x\|^2 + \langle x,y\rangle,\\
\langle y,B\rangle &\ge \|y\|^2 + \langle x,y\rangle.
\end{aligned}
$$

The right sides sum to $\|B\|^2$ by [coneNorm_box_sq](ConeAlgebra.lean#L117).
At $z=B$ the same inequality and symmetry give the reverse bound
$\langle x,B\rangle + \langle y,B\rangle \le \langle B,B\rangle = \|B\|^2$.
The two nonnegative differences therefore both vanish.

Expanding the squared distance now gives [the second identity](TwoPointIdentities.lean#L81),

$$
d(B,2x)^2 = \|B\|^2 + 4\|x\|^2 - 4\langle x,B\rangle = d(x,y)^2.
$$

The archive arrives at the first identity using the endpoint distance
(`P.M93263:14–15`). This reading derives it from the three inequalities.
Both proofs use the polar expansion for the second identity (`P.M93263:17–19`).

## What remains after splitting the tower

[Two-point component identities](TwoPointIdentities.lean#L112) takes four
points $a,b,c,d$, an integer $j\ge 0$, and $w,r\ge 0$. The six hypotheses
on their norms and distances are

$$
\|a\|^2=\|d\|^2=(j+1)w,\qquad
\|b\|^2=\|c\|^2=jw,\qquad
d(a,b)^2=d(c,d)^2=w.
$$

Polarization gives $\langle a,b\rangle=\langle c,d\rangle=jw$.
The first component starts at the higher level, the second at the lower.
Thus their endpoint pairings before scaling are $(2j+1)w$ and $2jw$.
With $q_j=r\sqrt{(2j+1)w}$ the theorem proves exactly the two sums

$$
\begin{aligned}
\langle ra,r(a\boxplus_2 b)\rangle + \langle rc,r(c\boxplus_2 d)\rangle
 &= r^2(4j+1)w = 2q_j^2-r^2w,\\
d(r(a\boxplus_2 b),2ra)^2 + d(r(c\boxplus_2 d),2rc)^2 &= 2r^2 w.
\end{aligned}
$$

In the archive these points come from consecutive levels evaluated at
$E_1+\sigma E_2$ and $E_2$ (`P.M12603:27`). Turning a pairing with $f(0)\boxplus_2 f(-1)$
into the first sum needs the tower shift (`P.M93263:61–110`) and the
orthogonal splitting of distance and pairing (`P.M93263:25–36`).
The archive uses them at lines 119 and 133–147. This Lean file proves
the component calculation only. It does not establish either reduction.

## From a quadratic deficit to a normalized bound

[choose_test_family](TwoPointIdentities.lean#L284) takes $q,g:\mathbb Z\to X$,
an index map for $h+2$ test points, a test operator and an eligibility
predicate. It assumes $k\ge3$, $t>0$, $3/t\le2$, $l\le k$ and $\nu>1$.
Only positivity of $k$ is used here. The hypotheses give constant norms
$\|q(\sigma)\|=\nu$ and $\|g(\sigma)\|=G$, together with

$$
G \le \sum_{i=1}^k \|q(i)\|=k\nu,\qquad
(k\nu)^2-G^2\le 2kE,\qquad d(g(\sigma),kq(\sigma))\le 3l/t.
$$

Set $f(\sigma)=k^{-1}g(\sigma)$ and $N=G/k$. Radial scaling bounds
$d(f(\sigma),q(\sigma))$ by $3l/(kt)\le3/t$. The triangle inequality at
the cone tip gives $G\ge k(\nu-2)$, so $k\nu+G\ge2k(\nu-1)>0$.
Since $k\nu-G\ge0$, [factoring the difference of squares](TwoPointIdentities.lean#L201) gives

$$
2k(\nu-1)(k\nu-G) \le (k\nu)^2-G^2 \le 2kE,
\qquad k\nu-G \le E/(\nu-1).
$$

For an eligible tuple $a$, put $D_v=d(a_v,f(\mathrm{index}(v)))$.
The last hypothesis, `hraw`, supplies the pairing bound

$$
G\left(\sum_v(N-D_v)-(k\nu-G)\right)
\le \langle \mathrm{test}(a,\sigma),g(\sigma)\rangle.
$$

Substitute the deficit bound and divide by $k$. The
[normalized pairing](TwoPointIdentities.lean#L250) follows even when $G=0$,

$$
N\left(\sum_v(N-D_v)-\frac{E}{\nu-1}\right)
\le \langle \mathrm{test}(a,\sigma),f(\sigma)\rangle.
$$

The theorem lets the caller choose $g$ and the tests subject to these
hypotheses. In `P.M46390:90–107` the source uses $h+1+k<p$ for the index
conditions and constructs $g$ from the samples. It uses a separate norm
bound at line 122 and disjointness and a pairing estimate at lines
136–153. Those steps explain the assumptions in this normalization lemma.
