# Effective Roth through a lower bound for binary forms

Why does the proof need three integer coordinates to study one rational approximation? The third coordinate records the **value** of a binary form. A hypothetical small value makes the three coordinates satisfy size restrictions. Those restrictions force a polynomial to vanish at a point where a separate construction gives it nonzero value.

The [Roth entry point](../EntryPoints/project-11/EffectiveRoth.lean#L12-L25) compares the threshold and theorem type by `rfl`. The argument below follows the original Alpöge–Anonymous–Claude project 11 sources. This is a reading of the proof text, without a fresh Lean build.

## What the threshold measures

Write $d=\deg f\ge 2$, $L=\sum_i |f_i|$, $T=n+1$ and $\ell(a)=\lfloor\log_2 a\rfloor$ for positive integers $a$. Assume $f\in\mathbb Z[X]$ is irreducible over $\mathbb Q$ and $f(\alpha)=0$ with $\alpha$ real. For integers $x,y$ with $y>0$, `Statements.EffectiveRoth 12–25` gives

$$
\log y\ \ge\ 2^{2^{64}T^6(\ell(dT)+2)^5}(1+\log L)
\quad\Longrightarrow\quad
|\alpha-x/y|>y^{-2-1/T}.
$$

The unmarked logarithms are natural. The large multiplier applies to **logarithmic** denominator size. The hypothesis allows equality and the conclusion is strict. For $n=0$ and $d=2$ the multiplier is already $2^{243\cdot 2^{64}}$. No coprimality assumption appears here.

`Statements.EffectiveRothProved 4–13` points to `P.M45653 6–15`. Its last application substitutes the actual degree of $f$ into `w978737` in `P.M00090 98–142`. In that proof $t$ denotes the public $n$.

## Where the lower bound comes from

Homogenize $f$ to $F(X,Y)=\sum_i f_i X^iY^{d-i}$ (`P.M40701 10–11`). Write $M=\max(|x|,|y|)$ and $L(F)$ for the sum of absolute coefficients. The intermediate result concerns *all* homogeneous binary forms of degree $d$ squarefree over $\mathbb Q$ (`P.M21204 14–21` and `P.M10391 75–77`). For coprime $x,y$ with $F(x,y)\ne0$, and $\log M$ sufficiently large relative to $1+\log L(F)$, it gives

$$
(d-\kappa-\beta)\log M < \log|F(x,y)|.
$$

The proof first treats positive inputs within a factor $d+2$ of each other, with $F(1,0)\ne0$. In this version the size is the **minimum** of the inputs (`P.M10391 79–87`).

1. **Encode the value.** Put $z=(x,y,F(x,y))$, so $X_2-F(X_0,X_1)$ vanishes at $z$ (`P.M05058 23–28`). Under the negation of the desired bound, set $H=\min(x,y)$ and $J=4(d+2)\log H$. `P.M07083 11–30, 51–52` and `P.M07083 131–144` use coordinate log sizes divided by $J$ as weights. The two pairs of polynomials used in the argument evaluate to $(y,1)$ and $(x,y)$ (`P.M10391 36–42`). Coprimality is needed within each pair.
2. **Select a prime.** The auxiliary construction supplies a nonzero integer $D$ depending on the form. `P.M07083 168–182` applies the selection rule with excluded integer $xyD$. The rule in `P.M56484 90–101` gives a prime $p>k$ avoiding that integer. Every polynomial in the specified `null` space evaluates to zero at the Witt-coordinate point obtained from $z$. The quantifier over polynomials comes **after** the choice of $p$.
3. **Contradict vanishing.** The other input, `w428036` in `P.M10391 48–62`, supplies a polynomial in that very space with nonzero evaluation for any such prime once its weight inequalities hold. `P.M07083 232–247` verifies the remaining coordinate bounds and applies the universal vanishing result to this witness. `P.M02176 37–46` assembles the parameter, positive-input and change-of-variables lemmas. The construction of the nonvanishing witness is a substantial input here.

See the line-anchored passage translation below for the definitions, the quantifier order, and the weight bounds.

### Why the minimum becomes a maximum

Sign changes and a possible interchange of coordinates give a form $G$ and $0\le u\le v=M$ with $G(u,v)=F(x,y)$ (`P.M11173 34–60`). Choose $1\le j\le d+1$ with $G(-j,1)\ne0$. For the new form and point,

$$
G'(A,B)=G(B-jA,A),\qquad (A,B)=(v,u+jv),
$$

we have $G'(1,0)\ne0$, $G'(A,B)=F(x,y)$ and $v\le u+jv\le(d+2)v$. The minimum of these two positive inputs is exactly the original maximum. The determinant is $-1$, and $L(G')\le(d+2)^d L(F)$. `P.M11173 85–149` absorbs this cost by replacing a threshold coefficient $C$ with $(C+1)(d+2)^2$.

## Line-anchored passage translation: the nonvanishing witness package

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-11, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-11 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

Step 3 above says that `w428036` supplies a polynomial in the null space with
nonzero evaluation once the weight inequalities hold. The citation
`P.M10391 48–62` spans definitions, not a proof. `w307991` is the nonvanishing
property itself, and `w428036` is a hypothesis package stating that the property
holds for all forms, points, primes and weights in range, after one excluded
integer `D` has been fixed. This passage unpacks those definitions and the
quantifier order. The proof that the package holds for suitable parameters is a
separate input, packaged with the parameter conditions in `w690265`
(`P.M10391:68–71`). It is not traced here.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w428036` | `P.M10391:55–62` | `def w428036 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop := ∀ F, w000119 d F → w206100 F 1 0 ≠ 0 → ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ k * (1 + Real.log (w859874 F)) ∧ ∀ x y, ... → ∀ p, ... → ∀ lam s τ, ... → w307991 p n k K h F x y τ (lam * ((1 + s) * (K + e) − κ * ((t₀ : ℝ) − 1))) (lam * (4 * h * (1 + s)))` | for each form, one excluded integer D, then the nonvanishing property for all points, primes and weights in range: reading name `RothNonvanishingHypothesis` |
| `w307991` | `P.M10391:48–53` | `∃ P ∈ null p (w080701.w702044 p) n k (fun j => aeval (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p)) (w192940 F j)) τ (w209927 γ₀ γ₁) (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466 K (3 * h) j f) 2, ev (w080701.w702044 p) (fun _ : Fin 3 => n) (w664217 p (w080701.w702044 p) (w041377 F x y)) P ≠ 0` | some polynomial in the null space, at weights τ and thresholds γ, has nonzero evaluation at the Witt graph point: reading name `RothAuxiliaryNonvanishingAtGraphPoint` |
| `w793855` | `P.M10391:36–38` | `def w793855 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ \| 0 => ![X 1, 1] \| _ + 1 => ![X 0, X 1]` | the two coordinate pairs: (Y, 1) at index 0, and (X, Y) afterwards |
| `w540466` | `P.M10391:40–42` | `def w540466 (K g : ℕ) : ℕ → Fin 2 → ℕ \| 0 => ![K, 0] \| _ + 1 => ![g, g]` | their exponents: (K, 0) at index 0, and (g, g) afterwards, called with g = 3h |
| `w209927` | `P.M10391:44–46` | `def w209927 (γ₀ γ₁ : ℝ) : ℕ → ℝ \| 0 => γ₀ \| _ + 1 => γ₁` | the vanishing threshold selector: γ₀ at index 0, γ₁ at every successor index |
| `w000119` | `P.M21204:16–17` | `def w000119 (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop := F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)` | F is a squarefree homogeneous binary form of degree d over ℚ |
| `w206100` | `Edition/P/Roth/W/WeightedHomogeneousValueBounds.lean:17` | `def evalBinaryPoly (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ` | evaluation of the binary form at (x, y) |
| `w192940` | `P.M05058:23–24` | `def w192940 (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ := fun _ => X 2 − rename (Fin.castSucc : Fin 2 → Fin 3) Φ` | the graph relation X₂ − F(X, Y): the third coordinate records the value |
| `w041377` | `P.M05058:28` | `def w041377 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, w206100 Φ x y]` | the graph point (x, y, F(x, y)) |
| `w859874` | `Edition/P/Roth/W/WeightedHomogeneousValueBounds.lean:19` | `def binaryPolyCoeffL1Norm (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, \|(Φ.coeff m : ℝ)\|` | the coefficient size L(F) of the form |
| `v023688` | `Edition/P/Roth/R/RothParameterStatements.lean:63` | `integerLogHeight D ≤ k * (1 + Real.log (binaryPolyCoeffL1Norm F))` | logarithmic size bound on the excluded integer D |
| `w053542` | `P.M10391:64–66` | `1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧ κ * ((t₀ : ℝ) − 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) − 1)` | the parameter conditions under which the package is proved to exist |

### The nonvanishing property (`P.M10391:48–53`)

Read `w307991` from the inside out. The relations fed to the null space are the
graph relation `w192940 F` (`P.M05058:23–24`), transported by `aeval` along the
Witt variables `w317477` at depth `n` over the ring `w080701.w702044 p`. The
weights are `τ : Fin 3 → ℝ`, one for each of the three coordinates of the graph
point. The thresholds are selected by `w209927 γ₀ γ₁`: the exceptional threshold
γ₀ governs index `0`, and γ₁ governs every successor index
(`P.M10391:44–46`).

The final `2` in [the witness condition](../Edition/P/Roth/R/RothParameterStatements.lean#L42-L59)
counts the steps in [the recursion defining `null`](../Edition/P/Arithmetic/A/ArithmeticConstraintAndVanishingData.lean#L91-L96)
(`P.M56484:82–86`). Starting with the zero subspace, the proof uses
`j = 0` with threshold γ₀ and then `j = 1` with threshold γ₁.
Each step adds a subspace defined by weight bounds and an intersection
`⨅ f` over the two entries of a pair. This tests the entries separately.
The first pair is `(X 1, 1)` with exponents `(K, 0)`. The second is
`(X 0, X 1)` with exponents `(3h, 3h)`.
In each case `wittFrobeniusSubstitution` (`w199037`) applies Witt Frobenius to
each entry before raising it to its specified power.

The conclusion asks for a polynomial `P` in this null space with
nonzero evaluation at the Witt-coordinate point over the graph point
`w041377 F x y = (x, y, F(x, y))` (`P.M05058:28`), via `w664217`.

Two features matter for step 3 above. First, the pairs evaluate to `(y, 1)` and
`(x, y)` at the graph point, which is the claim made in step 1 of the guide
from `P.M10391:36–42`. The condition `p ∤ x * y * D` makes both `x` and `y` units locally at `p`.
Coprimality alone would permit `p` to divide one of them. Second, the index `0` threshold γ₀ is allowed to differ from γ₁. That
separation is the whole reason the selector `w209927` exists.

### The hypothesis package (`P.M10391:55–62`)

`w428036` fixes the order in which everything is chosen:

1. **The form.** `F` is any homogeneous binary form of degree `d` that is squarefree over `ℚ`
   (`w000119`, `P.M21204:16–17`) with `F(1, 0) ≠ 0`.
2. **The excluded integer.** Next comes `D ≠ 0` with logarithmic size at most
   `k * (1 + log L(F))`. Everything after this point may depend on `D`, and the
   prime is required not to divide `x * y * D`. In step 2 of the guide, `D` is
   the integer supplied by the auxiliary construction, and the selection rule
   `P.M56484 90–101` chooses `p > k` avoiding `x * y * D`.
3. **The point.** Any positive coprime `x, y` with `F(x, y) ≠ 0`.
4. **The prime.** Any prime `p > k` with `p ∤ x * y * D`. The quantifier over
   polynomials in `w307991` comes after the choice of `p`, as step 2 stresses.
5. **The weights.** For `lam ≥ 0` and `s ≥ 0`, the
   [three weight intervals](../Edition/P/Roth/R/RothParameterStatements.lean#L61-L68)
   are `0 ≤ τ 0 ≤ (1 + s) * lam`, `0 ≤ τ 1 ≤ (1 + s) * lam` and
   `0 ≤ τ 2 ≤ (d * (1 + s) − κ) * lam`. The third coordinate records the
   value `F(x, y)`. A hypothetical small value of the form lets the proof
   lower this weight ceiling by `κ * lam` from `d * (1 + s) * lam`.

The thresholds fed into `w307991` are
`γ₀ = lam * ((1 + s) * (K + e) − κ * (t₀ − 1))` at index `0` and
`γ₁ = lam * (4 * h * (1 + s))` at successor indices. So the exceptional pair
`(y, 1)` is controlled at the scale set by `K + e`, discounted by
`κ * (t₀ − 1)`, while the pair `(x, y)` is controlled at the scale set by `4h`.
The parameter conditions `w053542` (`P.M10391:64–66`) keep these scales in the
range where the later proof operates. In particular `3h ≤ k`, `K + e ≤ k`, and
`κ * (t₀ − 1)` lies between `(e : ℝ) + 1 + 4(d + 2)/k` and `K + e + 1`.

### The use site (`P.M07083:233–247`)

Each weight is the logarithmic height of a coordinate divided by the
positive scale `J`. This gives [all three lower bounds](../Edition/P/ExplicitBounds/P/PrimeSelectionToBalancedGrowth.lean#L151-L156)
in item 5 (`P.M07083:144–148`). The [final application](../Edition/P/ExplicitBounds/P/PrimeSelectionToBalancedGrowth.lean#L243-L258)
proves the upper bounds at `P.M07083:233–244` and passes each one
alongside its lower bound at lines 245–246. This gives
`⟨P, hP, hAuxEvaluationNe⟩`, a polynomial in the null space together with
a proof that its value at the graph point is nonzero. Earlier,
[`hAllNullEvaluationsZero`](../Edition/P/ExplicitBounds/P/PrimeSelectionToBalancedGrowth.lean#L185-L188)
established that every polynomial in the same space evaluates to zero there.
The last line applies the two facts to the **same** `P` and membership proof `hP`.

```lean
exact hAuxEvaluationNe (hAllNullEvaluationsZero P hP)
```

In the original file, `w307406` supplies vanishing at `P.M07083:177`.
The nonvanishing proof is `w407867` and the contradiction is at line 247.

### Upstream results used here

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The proof that `w428036` holds for suitable parameters. `w690265`
  (`P.M10391:68–71`) [takes an admissibility predicate](../Edition/P/Roth/R/RothParameterStatements.lean#L74-L79)
  `adm`. Given `2 ≤ n`, `3 ≤ d`, `adm n d κ` and `1 / (t + 1) ≤ d − κ`,
  suitable `K, h, e, t₀` exist.
  Both `w053542` and `w428036` then use the **increased** parameter
  `κ + 1 / (t + 1)` and `k = w581183 n d t`. The existence proof lies upstream.
- The Witt substitution machinery: `w317477`, `w199037`, `w664217` and the ring
  `w080701.w702044 p`, used at `P.M10391:50–53` at their types only.
- The universal vanishing component `w307406` at `P.M07083:177`, used at line
  247. Step 2 above already traces its prime selection. Its proof is not read
  here beyond the call site.
<!-- passage-translation:end -->

## Accounting for the exponent

For $d\ge3$ the key choices are

$$
N=12(\ell(d)+1)T^2+2,\qquad
\kappa=2+\frac{5}{6T},\qquad
\beta=\frac1{12T}.
$$

`P.M10391 24–28` uses the integer parameter $12n+11$ so that its successor is $12T$. The admissibility test in `P.M21204 33` requires $d[4(\kappa-1)]^N\le\kappa^{2N}$. To see why $N$ works, set $s=((\kappa-2)/\kappa)^2$. Then $4(\kappa-1)/\kappa^2=1-s$, and $12T^2s\ge1$. Each block of $12T^2$ powers costs at most $e^{-1}\le1/2$, so $\ell(d)+1$ blocks suffice (`P.M16800 246–316`).

For $|\alpha-x/y|\le1$, `P.M13979 9–14` bounds $|F(x,y)|$ from above by $y^d B|\alpha-x/y|$ with $B=dL(L+1)^d$. Combining with the lower bound and $M\ge y$ gives

$$
|\alpha-x/y|>\frac{y^{-2-11/(12T)}}{B}.
$$

Here $d-\kappa-\beta\ge0$ matters when replacing $M$ by $y$ (`P.M16800 160–187` and `P.M16800 201–243`). The remaining $1/(12T)$ in the public exponent absorbs $B$.

**Unreduced fractions require a separate check.** Reducing to $x'/y'$ can leave $y'$ below the required threshold. `P.M16800 100–130` applies the stronger bound when $d\ge3$ and $y'$ is large enough, using $\log B\le(\log y)/(12T)$. Otherwise the nonzero integer $F(x',y')$ has absolute value at least one, giving $|\alpha-x'/y'|\ge 1/(B(y')^d)$ (`P.M13979 44–72`). `P.M16800 131–158` handles small $y'$ and the entire quadratic case with this estimate.

Finally set $P=\ell(dT)+2$. `P.M00090 25–27` and `P.M00090 75–76` control the auxiliary parameter by $2^{45PN}$ and the selection bound by $2^{2^{51}P^2N^3}$. Since $N\le12PT^2$, we have $P^2N^3\le1728P^5T^6$. `P.M00090 110–142` includes the remaining factors in the stated multiplier. This accounts for the sixth and fifth powers without claiming they are optimal.

## A shared theorem to inspect

`P.M00090 101–107` and the [subspace argument](EffectiveSubspace.md) in `P.M21481 40–62` both invoke `w873140.w794403`. It appears in `P.M51623 32–33` beside the rational abc results. Its proof uses an auxiliary estimate and a family of lifts directly. The [reading edition of the uniform selection step](../Integration/UniformSelection.lean#L44-L51) spells out those inputs. This separates a shared mathematical dependency from the mere fact that several theorems occupy one module.

For the contradiction, use part 10 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-11 P.M07083 | cat -n | sed -n '168,247p'
```
