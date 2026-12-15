# Uniform torsion and the role of complex conjugation

The proof bounds more than the $K$-rational torsion. It first bounds a set of geometric torsion points fixed by a specified subgroup of the Galois group, then injects the rational torsion into that set. The key counting trick is to use a factorial to put all the points at one level **without** paying for all the torsion at that level.

The [entry point](../EntryPoints/project-01/TorsionConjecture.lean#L67-L85) is in project 01. This guide follows the Alpöge–Anonymous–Claude source and records a reading of the proof without a fresh Lean build or independent verification.

## Which points are counted?

Let $\Omega=\overline{\mathbb Q}$. The source takes $K$ to be a number field inside $\Omega$, and $A/K$ a group object over $\operatorname{Spec}K$ whose structure map is proper and geometrically integral. Its dimension $a$ is read from the topological Krull dimension (`Statements.TorsionConjecture 13–19` and `Statements.TorsionConjecture 27–31`).

Choose **upper bounds** $a\le g$ and $[K:\mathbb Q]\le d$. Set

$$
C_g=\operatorname{ack}(6,g+9),\qquad B(g,d)=(C_g d)^{C_g}.
$$

For fixed $g$ this is polynomial in $d$. The exponent and the factor in the base are the same integer (`Statements.TorsionConjecture 43`). For $d=0$ the field-degree hypothesis is impossible. The public statement imposes no positivity hypothesis on $a$.

Define a set of algebraic numbers
$$
U=\{x\in\Omega:\ \exists y\in\Omega,\ \forall e:\Omega\hookrightarrow\mathbb C,\ e(y)=\overline{e(x)}\}.
$$

The **same** $y$ must work for every embedding. Write $H_K$ for the automorphisms of $\Omega$ over $K$ fixing every element of $U$. The two inequalities in `TorsionCM` are

$$
\#\{P\in A(\Omega)_{\rm tors}:\ \forall s\in H_K,\ sP=P\}\le B(g,d),
\qquad
\# A(K)_{\rm tors}\le B(g,d).
$$

The source uses `Set.encard`, so a finite upper bound includes finiteness. These are cardinality bounds on the whole sets, uniform in the variety. The predicate `IsCM` in this statement applies to an algebraic **number**. There is no complex multiplication hypothesis on $A$ (`Statements.TorsionConjecture 59–72` and `Statements.TorsionConjecture 81–86`).

The separate `CMFieldProperties` conjunct supplies three kinds of witnesses (`Statements.TorsionConjecture 74–75` and `P.M49195 7–26`).

* A root of unity $\zeta$ has $y=\zeta^{-1}$ because every complex image has norm one.
* An element of a totally real number field has $y=x$.
* For a CM field one takes the field's complex conjugation applied to $x$ and uses its compatibility with each embedding.

These are inclusions in $U$. No converse characterization of $U$ is needed.

## Turning fixed points into matrix equations

Write $I=\operatorname{Fin}(a)\sqcup\operatorname{Fin}(a)$, with $2a$ indices (`P.M64548 8`). For each positive $n$ the source uses an injective homomorphism
$$
t_n:(\mathbb Z/n)^I\longrightarrow A(\Omega)
$$
whose image is exactly the points killed by $n$. The Galois action is represented by matrices $\rho_n$ in these coordinates (`P.M97374 14–17` and `P.M97374 32–36`). Lean writes the group law on points multiplicatively, so `P ^ n = 1` is $nP=0$ here.

Fix an embedding $e:\Omega\hookrightarrow\mathbb C$. The proof works with a group of automorphisms $s$ of $\mathbb C$ fixing an auxiliary field, a restriction $r$ satisfying $e(r(s)x)=s(e(x))$, and the operation $c(s)=\mathrm{conj}\circ s\circ\mathrm{conj}$ (`P.M74371 88`, `P.M74371 100` and `P.M97374 41`). If $x\in U$ has witness $y$, then
$$
e(r(c(s))x)=\overline{s(e(y))}
=\overline{e(r(s)y)}=e(r(s)x).
$$

The last equality uses the same witness at $e\circ r(s)$. Thus $r(s)^{-1}r(c(s))\in H_K$. If $P=t_n(p)$ is fixed by $H_K$, the two matrices have the same effect on $p$,
$$
\rho_n(r(c(s)))p=\rho_n(r(s))p\qquad\text{for every }s.
$$
See `P.M76827 16–38`. This implication is enough for the upper bound.

## How a trace kills the vectors

The matrix assertion `P.M74371 85–86` says that for **each** $n>0$ there is **one** $N_n$ with $0<N_n\le X$ killing **every** vector satisfying that equality. Here $X$ is independent of $n$. The proof of this implication in `P.M58824` is worth reading separately.

See the line-anchored passage translation below for `P.M58824` read in full.

Suppress $r$ in the notation. Double the representation, using $\rho$ on the first copy and $\rho\circ c$ on the second. Their real complex structures are $J$ and $-J$ with $J^2=-1$ (`P.M74371 38–48` and `P.M74371 57–59`). Let $H$ be the subgroup of pairs $(p,p)$ satisfying the equality. It is stable under the doubled action. For stability of the equality after applying $s$, apply the original equality at both $s$ and $ts$ (`P.M58824 13–15` and `P.M58824 35–51`).

Let $\Lambda$ be the inverse image of $H$ in the doubled integer lattice. The substantial input is a bounded projection for the trace pairing (`P.M74371 66–70` and `P.M90018 27–32`). It gives $0<N_n\le X$ such that whenever $x\Lambda\subseteq n\Lambda$ there is an integral matrix $y$ commuting with $\operatorname{diag}(J,-J)$, with $y\Lambda\subseteq n\Lambda$, and
$$
\operatorname{tr}((N_nx-y)z)=0
$$
for every integral $z$ commuting with that complex structure. Here the subgroup parameter in `Hom` is trivial. In `P.M98369 31–65` the lattice is presented by a matrix $T$ with a companion $T'$ satisfying $TT'=T'T=nI$. The proof writes $x=Tx_1T'$, projects $x_1$ and transports the output back as $Ty_1T'$. The bound for this projection on the doubled representation enters at `P.M35410 118–123`.

Now lift $p$ to an integral vector $q$ and fix an index $k$. Define
$$
x(u,v)=(u_k-v_k)(q,q).
$$

For $(u,v)\in\Lambda$, the difference $u_k-v_k$ is divisible by $n$ and $(q,q)\in\Lambda$. Thus $x$ qualifies for the projection (`P.M58824 53–59` and `P.M58824 96–120`). Write $y$ in blocks with upper left $A_0$ and lower left $C$.

1. Taking $z$ to be projection onto the first copy yields $\operatorname{tr} A_0=N_nq_k$ (`P.M58824 61–73` and `P.M58824 121–130`).
2. Applying $y$ to $n$ times each first-copy basis vector and dividing by $n$ gives a vector of $\Lambda$. Thus the corresponding entries in the two halves agree modulo $n$, so $\operatorname{tr}A_0\equiv\operatorname{tr}C\pmod n$ (`P.M58824 131–145`).
3. Commutation with the complex structure gives $CJ=-JC$. Therefore $JCJ=C$, whereas cyclicity gives $\operatorname{tr}(JCJ)=\operatorname{tr}(CJ^2)=-\operatorname{tr}C$. Hence $\operatorname{tr}C=0$ (`P.M58824 75–91`).

This proves $N_np_k=0$ for every $k$ (`P.M58824 146–150`).

### Line-anchored passage translation: the matrix assertion (`P.M58824`)

<!-- passage-translation:start -->
`P.M58824` (project-01, 150 lines) proves the implication the guide uses: if a
bounded-projection hypothesis `hA` holds for the doubled representation, then
the common multiplier `N` kills every vector satisfying the equality. The
bounded projection itself is a hypothesis here. Its proof (through
`P.M98369` and `P.M35410`) is claimed separately in issue #162 and is a black
box in this passage. Every citation `P.Mxxxxx:a–b` refers to lines `a–b` of
the original obfuscated module in project-01, recoverable byte-for-byte
(SHA-256 checked against the source inventory) with
`python3 scripts/edition.py --restore project-01 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

#### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w305434` | `P.M58824:10–11` | `theorem w305434 (n : ℕ+) (a b) : w293067 n (a * b) = w293067 n a * w293067 n b` | reduction mod `n` is a ring hom on matrices: reading name `reduce_matrix_mul` |
| `w357067` | `P.M58824:13–29` | `def w357067 (L) (c) (n) : AddSubgroup (ι ⊕ ι → ZMod n)` with carrier `{v \| (∀ i, v (inl i) = v (inr i)) ∧ ∀ s, ρₙ (c s) *ᵥ (v ∘ inl) = ρₙ (s) *ᵥ (v ∘ inl)}` | the equalizer subgroup `H`: reading name `diagonalEqualizer` |
| `w545224` | `P.M58824:31–33` | `theorem w545224 : v ∈ w357067 L c n ↔ (∀ i, ...) ∧ ∀ s, ... := Iff.rfl` | membership, definitionally |
| `w006465` | `P.M58824:35–51` | `theorem w006465 (L) (c) (n) : Stab (L.v078602 (L.w199037 c)) n (w357067 L c n)` | stability under the doubled action |
| `w647514` | `P.M58824:53–59` | `theorem w647514 (q) (k) : ∃ x, (∀ m, x *ᵥ m = (m (inl k) - m (inr k)) • elim q q) ∧ ∑ i, x (inl i) (inl i) = q k` | the test matrix `x(u,v) = (u_k − v_k)(q,q)`: reading name `exists_difference_matrix_with_trace` |
| `w073096` | `P.M58824:61–63` | `theorem w073096 (A) : (A * fromBlocks 1 0 0 0).trace = ∑ i, A (inl i) (inl i)` | trace against the first-copy projection picks the upper-left block trace |
| `w049706` | `P.M58824:65–73` | `theorem w049706 (L) (c) : fromBlocks 1 0 0 0 ∈ Hom (doubled) (doubled) ⊥` | the first-copy projection lies in the commuting class |
| `v034485` | `P.M58824:75–91` | `theorem v034485 (hj : J * J = -1) (y) (commutes) : ∑ i, y (inr i) (inl i) = 0` (lower-left block trace) | `tr C = 0` from `CJ = −JC`: reading name `lower_left_trace_eq_zero` |
| `w872523.P.tor` | `P.M58824:96–150` | `theorem ... : w872523.w804198` (the matrix assertion conclusion) | the common multiplier kills every equalizer vector |

#### The equalizer and its stability (`P.M58824:13–51`)

Fix a representation datum `L` with group `Γ`, index type `ι`, and an
automorphism `c` of `Γ` (conjugation). At level `n`, the subgroup
`w357067 L c n` of `(ι ⊕ ι → ZMod n)` consists of vectors whose two halves
agree coordinatewise and whose first half is fixed by the equality
`ρₙ (c s) *ᵥ v = ρₙ (s) *ᵥ v` for every `s` (lines 14–15). This is the guide's
`H`. Membership is `Iff.rfl` (`w545224`). Stability under the doubled action
`L.v078602 (L.w199037 c)` is `w006465`: the block form of the doubled
representation is `fromBlocks ρₙ(s) 0 0 ρₙ(c s)` (line 43), so stability at
`s` uses the equalizer property at `s` for the first half and, for the second
half, applies it at `t * s` and at `t` and cancels with `w305434` (lines
47–51). This is the formal content of the guide's instruction to apply the
original equality at both `s` and `ts`.

#### The test matrix and the trace steps (`P.M58824:53–91`)

`w647514` builds, for a lift `q` of the vector `p` and a fixed index `k`, the
matrix `x` with `x *ᵥ m = (m (inl k) − m (inr k)) • Sum.elim q q`: exactly the
guide's `x(u,v) = (u_k − v_k)(q,q)`. Its upper-left diagonal sums to `q k`
(second component). The projection hypothesis is applied with two test
matrices. `w049706` puts the projection onto the first copy in the commuting
class, and `w073096` extracts from the trace orthogonality
`tr((N•x − y) z) = 0` the identity `∑ i, y (inl i) (inl i) = N * q k` (the
guide's `tr A₀ = N_n q_k`, lines 61–73). Separately, `v034485` proves that the
lower-left block `C` of any commuting `y` has trace zero: commutation with
`diag(J, −J)` gives `C * J = − J * C` in block form, hence `J * C * J = C`,
and cyclicity gives `tr C = tr (J C J) = tr (C J²) = −tr C` since `J² = −1`
(lines 75–91, hypothesis `hj`).

#### The main assembly (`P.M58824:96–150`)

The theorem `w872523.P.tor` intros the bounded-projection hypothesis `hA` and
obtains, at level `n` for the equalizer with its stability `w006465`, the
multiplier `N` with `0 < N ≤ X` and the projection property `hN` (lines
98–103). For a vector `p` in the equalizer it lifts `p` to an integral vector
`q` (`ZMod.intCast_surjective`, lines 104–107), takes the test matrix `x` from
`w647514`, and checks `w646443 n (w357067 L c n) x`: for `m` in the equalizer,
`m (inl k) − m (inr k)` vanishes mod `n` since the halves agree, so it is
divisible by `n`, say by `t`; then `x *ᵥ m = t • Sum.elim q q`, which lies in
the equalizer because the cast of `t • Sum.elim q q` reduces to `t • (p,p)`
and `p` satisfies the equality (`hp s`, lines 110–120). Applying `hN` gives
`y` commuting with the complex structure, with `y` preserving the lattice
condition and `tr((N•x − y) z) = 0` for all commuting `z`. Two conclusions are
extracted. First (`h3`, lines 121–130): testing against the first-copy
projection (`w049706`, via `w073096`) gives `(N : ℤ) * q k = ∑ i, y (inl i)
(inl i)`, the trace of the upper-left block `A₀` from the guide. Second
(`h1`, lines 131–145): applying the lattice condition for `y` to `n` times
each first-copy basis vector shows the `(inl i, inl i)` and `(inr i, inl i)`
entries of `y` agree mod `n` (the vector `n • e_{inl i}` casts to `0` mod `n`,
so `y *ᵥ (n • e)` is `n` times the `inl i` column and lies in the lattice
inverse image). Summing, `tr A₀ = tr C (mod n)` as integers cast to `ZMod n`.
Since `tr C = 0` by `v034485`, the cast of `N * q k` to `ZMod n` is `0`, i.e.
`N • p k = 0` (lines 146–150). Every coordinate vanishes, so `N • p = 0`. This
is the guide's three-step summary, verified line by line.

#### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The bounded-projection hypothesis `hA` at `P.M58824:98–103`. Its proof
  through the trace pairing (`P.M74371`, `P.M90018`, `P.M98369`, `P.M35410`)
  is outside this passage and is claimed separately (#162).
- The representation datum types `w911996`, `w603599`, `w293067`, and the
  doubled-action construction `L.v078602 (L.w199037 c)`. Used at their types
  only.
- The statements `w872523.w804198` (the conclusion) and `w646443` (the
  lattice-qualification predicate at `P.M58824:110`). Used at their types
  only.
<!-- passage-translation:end -->

## Why the factorial disappears

At first the multiplier can depend on the order of the point. Apply the matrix assertion at $n=\operatorname{ord}(P)$. Then $N_nP=0$, so $P$ is killed by $m=X!$. Apply the assertion **again**, now at the single level $m$. The multiplier $N_m\le X$ is common to the whole set (`P.M76827 66–90`).

In $\mathbb Z/m$ there are at most $N_m$ elements killed by $N_m$. Coordinatewise counting gives at most $N_m^{2a}\le X^{2a}$ possibilities, even though the ambient group has $m^{2a}$ elements (`P.M76827 91–100`). The map on $K$-points given by base extension is injective, preserves finite order and lands in the points fixed by all of $\operatorname{Gal}(\Omega/K)$. This proves the second bound from the first (`P.M76827 40–61` and `P.M76827 101–107`).

## Where the explicit exponent enters

The matrix machinery uses $W_j(R,t)=(t+2)^{E(j,R)}$, with the recursive exponent in `P.M64480 16–19` and `P.M74371 18`. The auxiliary field and restriction constructed in `P.M84879 47–61` give $X=W_{61}(R,d)$. The estimates in `P.M90018 60–63` and `P.M84879 63–65` allow
$$
X^{2a}\le W_1(R,X)\le W_{99}(R,d)\le B(g,d).
$$

For the final inequality take $h=32(g+1)^2$ and $R=\operatorname{ack}(5,(\operatorname{ack}(5,h+99))!+999)$. The source bounds $E(99,R)$ by $C_g$ and $d+2$ by $C_gd$ for $d>0$ (`P.M63965 87–102` and `P.M63965 109–125`).

Finally `P.M84879 111–130` applies the matrix argument inside a stronger two-variety theorem. The public proof takes the second variety equal to the first and projects the fifth of six conjuncts (`P.M21270 73–78`, `P.M29306 99–116` and `Statements.TorsionConjectureProved 32–45`). The separate assertion about CM numbers is paired with that projection.

For the common-level argument, use [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 2 and the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-01 P.M76827
python3 scripts/inventory.py --read . project-01 P.M76827 | cat -n | sed -n '66,107p'
```
