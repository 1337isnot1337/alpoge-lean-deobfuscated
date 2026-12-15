# Convex Balls and Isometric Preimages in Hadamard Spaces

> **Companion to:** `RationalAbc/Lifts/ConvexBalls.lean`
> **MIT Project 11 Sources:** `P.M08252` (ll. 26–32), `P.M03765` (ll. 18–20, 24–26, 51–53), `P.M44186` (ll. 13–28)

## Role in the Proof

To establish `preserve_distance_under_projection` (`P.M44186`, ll. 32–39, assembled in `Integration/Lifts.lean`), we must project onto a closed, geodesically convex subset of a Hadamard space $X$ consisting of points whose isometric images stay within distance $e$ of a target $r \in Y$. This module supplies the geometric core: for any isometry $f : X \to Y$, the pulled-back closed ball $\{v \in X \mid d(r, f(v)) \le e\}$ is `ClosedConvex` as soon as it contains a single witness $y$.

## Why the Construction Works

Every estimate flows from one inequality—the Bruhat–Tits **CN (CAT(0)) inequality**: for any constant-speed geodesic $\gamma_{ab}$ and any point $p$,

$$d(p, \gamma_{ab}(t))^2 \le (1 - t)\,d(p, a)^2 + t\,d(p, b)^2 - t(1 - t)\,d(a, b)^2 \qquad (t \in [0, 1]).$$

In Euclidean space this is an equality (Stewart's theorem); in a Hadamard space the inequality says geodesic triangles are at least as thin as Euclidean ones, and the negative correction $-t(1 - t)\,d(a, b)^2$ drives both rigidity and convexity.

### 1. Convexity of Distance via Double CN Cancellation (`dist_geodesic_le`)

For two geodesics sharing an initial point $x$, applying CN to $(x, z)$ from $p = \gamma_{xy}(t)$ introduces $t\,d(z, \gamma_{xy}(t))^2$, and applying CN a second time to $(x, y)$ from $z$ eliminates it. The $d(x, z)^2$ and $d(x, y)^2$ cross terms cancel identically, leaving the linear spread bound $d(\gamma_{xy}(t), \gamma_{xz}(t)) \le t\,d(y, z)$. Symmetrically, geodesics sharing a right endpoint satisfy $d(\gamma_{xz}(t), \gamma_{yz}(t)) \le (1 - t)\,d(x, y)$. Inserting the diagonal point $\gamma_{x'y}(t)$ and applying the triangle inequality gives joint convexity of distance:

$$d(\gamma_{xy}(t), \gamma_{x'y'}(t)) \le (1 - t)\,d(x, x') + t\,d(y, y').$$

### 2. Endpoint Rigidity of 1-Lipschitz Maps (`isometry_map_geodesic`)

In a CAT(0) space, $\gamma_{ab}(t)$ is uniquely pinned down by the two bounds $d(a, p) \le t\,d(a, b)$ and $d(p, b) \le (1 - t)\,d(a, b)$: substituting both into CN forces $d(p, \gamma_{ab}(t))^2 \le 0$. Hence any 1-Lipschitz map $f : X \to Y$ that preserves just the endpoint distance $d(f(x), f(y)) = d(x, y)$ satisfies both comparison bounds at $p = f(\gamma_{xy}(t))$ and must map the entire geodesic rigidly (`lipschitz_map_geodesic`). Every `Isometry` is 1-Lipschitz and preserves all pairwise distances, so it preserves all geodesics without needing surjectivity.

### 3. Isometric Preimages of Closed Balls (`closedConvex_preimage_ball`)

Let $K = \{v \in X \mid d(r, f(v)) \le e\}$ with witness $y \in K$. Crucially, the center $r \in Y$ need not belong to $f(X)$:

- **Closedness:** $v \mapsto d(r, f(v))$ is continuous since $f$ is an isometry, so its sublevel set $\le e$ is closed.
- **Nonemptiness (and $e \ge 0$):** The witness $d(r, f(y)) \le e$ simultaneously supplies `K.Nonempty` and forces $0 \le e$.
- **Geodesic convexity:** For $a, b \in K$, `isometry_map_geodesic` transports $f(\gamma_{ab}(t))$ to $\gamma_{f(a)f(b)}(t)$ in $Y$. Applying CN in $Y$ and dropping the nonpositive correction $-t(1 - t)\,d(f(a), f(b))^2$ yields
  $$d(r, f(\gamma_{ab}(t)))^2 \le (1 - t)\,e^2 + t\,e^2 = e^2,$$
  and $0 \le e$ recovers $d(r, f(\gamma_{ab}(t))) \le e$.

## Exact MIT Project 11 Provenance

| Declaration in `ConvexBalls.lean` | MIT Project 11 Source | Role / Abstraction |
|---|---|---|
| `HadamardSpace.GeodesicallyConvex` | `P.M08252` (ll. 26–27) | Closed-interval geodesic segment closure |
| `HadamardSpace.ClosedConvex` | `P.M08252` (ll. 29–32) | Bundles closedness, convexity, and nonemptiness |
| `HadamardSpace.dist_geodesic_le` | `P.M03765` (ll. 18–20) | Joint convexity of distance along geodesics |
| `HadamardSpace.lipschitz_map_geodesic` | `P.M03765` (ll. 24–26) | Local geodesic rigidity for 1-Lipschitz maps |
| `HadamardSpace.isometry_map_geodesic` | `P.M03765` (ll. 51–53) | Global geodesic preservation for isometries |
| `closedConvex_preimage_ball` | `P.M44186` (ll. 13–28, `w263715`) | Abstracted from `S.v133105` to any `Isometry f` |

*Deferred:* Lines 32–39 of `P.M44186` (`w368183`) feed `closedConvex_preimage_ball` into the equivariant projection lemma to prove `preserve_distance_under_projection` in `Integration/Lifts.lean`.
