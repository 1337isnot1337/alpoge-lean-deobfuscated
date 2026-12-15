# Closest points in a Hadamard space

A point $z$ outside a closed convex set $K$ has a unique closest point in
$K$, provided $K$ is nonempty. Write $Pz$ for this point. The proof works
even when closed balls are noncompact. It uses completeness and the
inequality for squared distance along a geodesic, often called CN.

The [Lean development](Projection.lean) starts from
[`ClosedConvex`](ConvexBalls.lean) and the [Hadamard space axioms](MetricCone.lean).
The construction has three steps.

## Why a minimum exists

Let $r$ be the infimum of the squared distances from $z$ to points in $K$.
If $a,b$ both have squared distance at most $r+ε$, their midpoint belongs
to $K$ and satisfies

$$r \le d(z,\operatorname{mid}(a,b))^2
  \le r+ε-\tfrac14 d(a,b)^2.$$

Thus $d(a,b)^2\le4ε$. A minimizing sequence is Cauchy. Completeness gives
its limit, closedness keeps that limit in $K$, and continuity gives the
minimum. See [`exists_closestPoint`](Projection.lean#L280).

## The projection inequality

Take a short step of length fraction $t>0$ from $Pz$ toward any $u\in K$.
Minimality and CN give

$$d(z,Pz)^2+(1-t)d(Pz,u)^2\le d(z,u)^2.$$

Let $t$ decrease to zero. This gives
[`pythagorean_of_minimal`](Projection.lean#L331).
Putting another minimizer in place of $u$ forces the two minimizers
to coincide. The implementation defines `proj K z` for every set, with
fallback value $z$ when the hypotheses fail. Only its behavior on
nonempty closed convex sets matters here.

## Why projection cannot increase distance

Write $a=d(x,x')$, $b=d(y,y')$ and
$Q=d(x,y')^2+d(x',y)^2-d(x,y)^2-d(x',y')^2$.
The quadrilateral inequality gives $Q\le a^2+b^2$.
This bound is already $2ab$ when $a=b$. In general, splitting either
segment adds the two new values of $Q$ exactly. The proof bisects the
longer segment or cuts off a piece whose length matches the shorter
one. Each round reduces the error bound by a factor of $4/5$.
Taking the limit gives the sharp [four-point estimate](Projection.lean#L212)
$Q\le2ab$.

Use the projection inequality twice, once at $x$ with $u=Py$ and once
at $y$ with $u=Px$. The four-point estimate gives
$2d(Px,Py)^2\le 2d(x,y)d(Px,Py)$, hence
[`dist_proj_proj_le`](Projection.lean#L467).
The same four-point estimate supplies the geometric input to
[`single_exchange_of_hadamard`](../SingleExchange.lean#L494).

The separate [mixed estimate](Projection.lean#L501) uses the quadrilateral
inequality on $u,Pu,Py,y$ and the projection inequality at $y$ to get
$d(u,Py)^2\le d(u,Pu)^2+d(u,y)^2$.

## Project 11 source map

| Reading | Source and scope |
| --- | --- |
| Convexity and completeness of the subtype | P.M08252 lines 25–31 and P.M08623 lines 27–32 |
| Four-point estimates | P.M03765 lines 21–23 and 43–45 state the results. P.M77540 lines 104–123 prove them with a weighted split. The reading gives a subdivision proof. |
| Minimization and projection | P.M17783 lines 13–78 treat strongly convex functions and specialize to squared distance. P.M53316 lines 17–19 introduce the projection. |
| Minimality, uniqueness and the Lipschitz estimate | P.M89110 lines 13–34 and 53–68 |
| Mixed estimate | P.M29940 lines 19–24 prove it, lines 33–36 apply it to intersections, and lines 38–39 expose the result. |
