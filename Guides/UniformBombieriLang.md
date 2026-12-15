# Uniform Bombieri–Lang, one cover and three consequences

The key object is a cover of the points by irreducible sets that admit no nontrivial general-type quotient in the sense below. Once you know this cover, you can multiply equations to prove non-density or show that each piece contains at most one point. The two deductions need different hypotheses.

The [project-04 reading edition](../EntryPoints/project-04/UniformBombieriLang.lean#L37-L59) follows `Statements.UniformBombieriLangProved 4–22`. Eleven definition comparisons are reflexive. The final `w823025.w765667` uses a second reflexive equality with a conjunction of three theorem types. In `P.M99965 4–6` the three proofs are projections of `v566686` in `P.M84170 6–7`. This is a source walkthrough of the Alpöge–Anonymous–Claude release. The checks here concern file hashes and locations. They do not independently verify the mathematical inputs or rebuild Lean.

## What is uniform?

Read `Statements.UniformBombieriLang 66–74, 86–100`. Fix an algebraically closed field $k$ of characteristic zero and $N\le\sigma$. Choose a set $t\subseteq k$ algebraically independent over $\mathbb Q$ and put $\Omega=\mathbb Q(t)$. Take an intermediate field $K$ between $\Omega$ and $k$ with module rank at most $\sigma$ over $\Omega$. There is no finite size requirement on $t$.

The affine set $X\subseteq k^N$ is the common zero set of a family of polynomials over $k$ of total degrees at most $\sigma$. The family need not be finite. No coefficient height or field discriminant occurs in the final bound. Write $X(K)$ for the points of $X$ with every coordinate in $K$, even if the chosen equations have coefficients outside $K$. Every clause uses the same bound

$$
B=\operatorname{ack}(23,\sigma+1).
$$

- **Uniform.** If `Dominates e X` holds for some $e$, there is a polynomial over $k$ of degree at most $B$ vanishing on $X(K)$ and nonzero at some point of $X$. The witness $e$ may be arbitrarily large.
- **Lang.** Without the dominance assumption, $X(K)$ is covered by at most $B$ irreducible closed subsets $Z$ of $X$. Each is cut out in the ambient space in degree at most $B$, and none satisfies `Dominates e Z` for any $e$. The cover need only contain $X(K)$.
- **Count.** Suppose for every extension $L/k$ and every $\xi\in L^N$ satisfying every polynomial equation over $k$ that holds throughout $X$, the field $k(\xi)$ is of general type over $k$. Then $|X(K)|\le B$.

There is a crucial difference between the generic points in the first clause and the tuples in the third. For `Dominates e X`, the polynomials vanishing at $\xi$ must be **exactly** those vanishing on $X$. There must be $e$ numerators $a_i$ and one denominator $b$, all of degrees at most $e$, for which $W=k(a_i(\xi)/b(\xi):i<e)$ is of general type and strictly larger than the bottom intermediate field. This last test also rules out $b(\xi)=0$, since Lean's division by zero would give only zeros. For `Count` the implication goes one way. It applies to the generic point of every irreducible piece contained in $X$.

The definitions in `Statements.UniformBombieriLang 19–23, 42–48` explain the geometric language. Irreducibility requires relative closedness, nonemptiness and the test that a product vanishing everywhere forces one factor to vanish everywhere. General type requires a finitely generated field extension with a transcendence basis $z_i$, derivations $D_i$ satisfying $D_i(z_j)=\delta_{ij}$, an integer $m>0$ and $g\ne0$. Each of $g,gz_i$ must be regular in the following sense. In every discrete valuation ring $O$ of the field containing the base, the element must be expressible as $a\det(D_i(u_j))^m$ for $a,u_j\in O$.

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $g$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

## The short deductions worth reading first

For **Uniform**, choose a generic tuple for $X$. Every covering piece has a defining equation nonzero at that tuple, since otherwise it would equal $X$ and inherit the forbidden dominance witness. Multiply these equations. The product still evaluates nontrivially at the generic tuple, vanishes on the cover and has degree at most $ab$. See `P.M93769 72–84`.

For **Count**, choose a generic tuple for each piece $Z$. If its coordinate field were larger than $k$, the coordinate polynomials and denominator $1$ would witness `Dominates N Z` by the count hypothesis. Thus each generic coordinate equals some scalar $c_i\in k$. Each equation $X_i-c_i=0$ holds on all of $Z$. This forces any two of its points to coincide, giving the bound $a$ in `P.M93769 85–110`.

See the line-anchored passage translation below for both deductions read in full.

Use parts 5 and 6 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to follow the two deductions and the recursion.

```sh
python3 scripts/inventory.py --read . project-04 P.M93769 | cat -n | sed -n '72,120p'
python3 scripts/inventory.py --read . project-04 P.M24442 | cat -n | sed -n '43,101p'
```

## Line-anchored passage translation: the two short deductions

<!-- passage-translation:start -->
Both deductions are single theorems in `P.M93769` (project-04). The first
(`v879284`, lines 72–84) multiplies one polynomial per cover piece. The second
(`v655071`, lines 85–110) shows each piece is a single point. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-04, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-04 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `v879284` | `P.M93769:72–84` | `theorem v879284 (h : w775528 c d P X) (g : ∃ e, w685947 e X) : ∃ A, A.totalDegree ≤ c * d ∧ (∃ x ∈ X, eval x A ≠ 0) ∧ ∀ x ∈ P, eval x A = 0` | the product polynomial for **Uniform**: reading name `exists_vanishing_polynomial2` |
| `v655071` | `P.M93769:86–110` | `theorem v655071 (h : w775528 c d P X) (hg : ∀ L ξ, (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → w909576 k (adjoin k (range ξ))) : P.encard ≤ c` | the count for **Count**: reading name `count2` |
| `w775528` | `P.M93769:72, 86` | hypothesis `(h : w775528 c d P X)` | the finite cover package: at most `c` pieces, degree bound `d`: reading name `ApproximableFamily` |

### The product polynomial (`P.M93769:72–84`)

The cover package `h` gives a finite family `𝒵` of at most `c` pieces
covering `P`, each piece `Z` irreducible in `X`, cut out in weight `d`, and
with no dominance witness. For each piece, the proof chooses a polynomial
`A Z` of total degree at most `d` vanishing on `Z` but with
`aeval ξ A ≠ 0` at the generic point `ξ` of `Z`. Existence is by contradiction:
if every weight-`d` polynomial vanishing on `Z` also vanished at `ξ`, then
`Z = X` (the piece's defining data `b` would transfer the vanishing to all of
`X`), and the dominance witness from `g` would transport to `Z`,
contradicting the hypothesis on pieces (lines 76–79). The product
`A := ∏ Z ∈ 𝒵, A Z` then has total degree at most `c * d` (sum of `c` terms
each at most `d`, lines 80–82), vanishes on every piece hence on `P`
(`Finset.prod_eq_zero`, line 84), and is nonzero at some point of `X`: if
`A` vanished on all of `X`, then in particular the generic point of `X` would
satisfy `eval`, forcing one factor `A Z` to vanish at that generic point,
hence at `ξ` by the piece characterization, contradicting the choice
(lines 81–83). This is the guide's product argument, with the degree bound
`c * d` (the guide's `ab` in the uniform count) coming from
`totalDegree_finsetProd` and `Finset.sum_le_card_nsmul`.

### The count (`P.M93769:86–110`)

`v655071` assumes the count hypothesis in the form: for every field extension
`L` and tuple `ξ : Fin N → L` which is generic for `X` (every polynomial
vanishing on `X` vanishes at `ξ`), the adjoint field `adjoin k (range ξ)` has
no transcendental element over `k` (`w909576`). Fix a piece `Z` with generic
point `ξ`, obtained from `w803620.w254386.gen`. The piece data include `hd`:
no dominance witness for `Z` at any parameter. The claim is
`adjoin k (range ξ) = ⊥` (line 96: the coordinate field is `k` itself, here
`⊥` is the bottom intermediate field). Otherwise `hd` applies with the tuple
`ξ`, the coordinate polynomials `X i` (total degree `1`), denominator `1`,
and transcendence from `hb : adjoin ≠ ⊥`, producing a dominance witness for
`Z`. The hypothesis `hg` is fed through the inclusion `Z ⊆ X`, so `ξ` is
generic for `X` as well, and `w909576` says the adjoint field has no
transcendental element, contradicting dominance (lines 97–104). Hence every
`ξ i` lies in `⊥`, i.e. `ξ i = c_i` for a scalar `c_i ∈ k`
(`IntermediateField.mem_bot`, line 106). The polynomial `X i − C c_i` vanishes
at `ξ`, hence on all of `Z` by genericity (lines 107–109). So for any two
points `x, y ∈ Z` and every coordinate `i`, `x i = c_i = y i`: the piece is a
singleton. Summing over at most `c` pieces (`w803620.w254386.w361913`)
gives `P.encard ≤ c`, the guide's bound `a`. In the guide's wording: each
equation `X_i − c_i = 0` holds on all of `Z`, forcing any two points to
coincide.

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The cover package `w775528` and its piece characterization (`h Z m` at
  `P.M93769:77–79`), including irreducibility and the no-dominance field.
- The generic-point construction `w803620.w254386.gen` and the counting
  assembly `w803620.w254386.w361913` (`P.M93769:91–93`).
- The dominance predicate `w685947` and its transport lemma inside the
  contradiction at `P.M93769:76–79`.
- The definitions `w909576` (no transcendental element) and the piece data
  destructured at `P.M93769:93–95`. Used at their types only.
<!-- passage-translation:end -->
