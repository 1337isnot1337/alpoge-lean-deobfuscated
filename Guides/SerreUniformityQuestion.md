# Serre uniformity in four projects

The four copies of `Statements.SerreUniformityQuestion` are byte-identical. The conjunction at `Statements.SerreUniformityQuestion 105–109` is split across four projects. Each section below follows the original line numbers in the project in its heading. This is a walkthrough of the Alpöge–Anonymous–Claude source without a fresh Lean build or independent verification.

Let $F$ be a number field of degree $d$, put $D=|\operatorname{disc}F|$, and write
$$
T(u)=2^{2^u},\qquad L(D)=2+\lfloor\log_2 D\rfloor.
$$

Each row concerns a **prime** $p$ strictly greater than the indicated threshold and a non-CM elliptic curve $W/F$. Write SL for containment of $\mathrm{SL}_2(\mathbb F_p)$ and GL for the full $\mathrm{GL}_2(\mathbb F_p)$ image on $W[p]$.

| Component | Threshold | Conclusion |
|---|---|---|
| [WA · Project 06](../EntryPoints/project-06/SerreUniformityQuestionWA.lean#L40-L50) | $T(2^{20})d^4$ | SL always, GL if $p\nmid D$ |
| [WB · Project 04](../EntryPoints/project-04/SerreUniformityQuestionWB.lean#L21-L28) | $T(2^{360d^2+13})$ | All matrices of determinant one, and every invertible matrix if $p\nmid D$, in one basis |
| [WC · Project 08](../EntryPoints/project-08/SerreUniformityQuestionWC.lean#L21-L29) | $T(252500\cdot 2^d+8)L(D)^{120}$ | Requires $p\nmid D$, gives GL |
| [WD · Project 07](../EntryPoints/project-07/SerreUniformityQuestionWD.lean#L19-L28) | $T(161)$ | GL over $\mathbb Q$ |

For example, substituting $d=D=1$ into WC gives $2^{120}T(505008)$. WD obtains its much smaller threshold by using a rational abc estimate directly. In WA the factor $d^4$ is outside the tower. In WC the exponent $120$ applies only to $L(D)$.

### What the image conditions say

The public definitions at `Statements.SerreUniformityQuestion 19–35` use the points of the base change to $\overline F$. The non-CM test runs over **every** embedding into $\mathbb C$ and every period pair with invariants $g_2=c_4/12$, $g_3=c_6/216$ for the embedded curve. Any complex scalar preserving its period lattice must be an integer.

One chooses an injective additive map $e:\mathbb F_p^2\to W(\overline F)$ whose range contains all points killed by $p$. Its image is automatically killed by $p$. For every required matrix $g$ there must exist a Galois automorphism $\sigma$ with $\sigma(e(v))=e(gv)$ for **every** $v$. The automorphism may depend on $g$. The prime restriction $p\nmid D$ refers to the **field** discriminant. The curve condition is $\Delta(W)\ne0$, expressed by `W.IsElliptic` in WA and written out in the other three parts.

In the calculations below $h(x)=\operatorname{logHeight}_1(x)/d$, and $R_F(x)$ is the sum of $\log Nv$ over finite primes where $x$ or $x-1$ fails to be a unit, divided by $d$. The abc estimates are for $x\ne0,1$. Unless a base is indicated, logarithms are natural.

## WA · Project 06 · Why the degree appears to the fourth power

`Statements.SerreUniformityQuestion 101–103` asks for the first of two implications in `P.M68925 44–49`. The proof first assumes the abc inequality at `P.M68925 11–15`. Dividing through by $d$ gives

$$
h(x)\le\frac{12}{11}R_F(x)+A\left(\frac{\log D}{d}+(1+\log d)^E\right).
$$

It sets $C=(A+E+10^{80})^{10^{10}(E+4)}$. The stronger conclusion also treats $p>Cd^2$. There one gets either SL or a point of order $p$ whose cyclic subgroup is Galois-stable. The proof also excludes a representation with a trace-zero invertible matrix commuting or anticommuting with each Galois matrix (`P.M68925 37–47`).

Here is the source of the two powers of $d$.

* For $p\ge37$, either failure of SL or the presence of the indicated invertible matrix gives auxiliary data over a field $K$ of degree at most $60d$. These include a period parameter and a nonzero trace-zero matrix $\phi$ whose line is preserved under the Galois action in period coordinates. If $\det\phi=0$ the data imply the stable cyclic subgroup alternative and exclude the invertible matrix condition (`P.M61427 134–140` and `P.M61427 184–187`).
* The scale used in the inequalities is $k=p^{1/4}$ when $\det\phi=0$ and $k=p^{1/2}$ otherwise (`P.M61427 171–183`). In `P.M44732 107–130` the required lower bound is $(A+E+10^{80})^3d\le k$. The quartic threshold works in both cases. The quadratic threshold forces a contradiction in the invertible case.
* For the singular case the proof compares two $j$-heights related by a matrix of determinant $p$. It applies the contradiction using the larger height, so the sum of the two heights is at most twice the chosen height. The invertible case already has a one-height estimate (`P.M44732 130–149`).

Inside the contradiction, further field changes give $j=u^3$ and $j-1728=v^2$ (`P.M44732 65–73` and `P.M44732 82–101`). Applying abc to $j/1728$ yields, over the resulting field $L$ of degree $m$,

$$
h(j)\le \frac{12}{11}\left(\log p+\frac78 h(j)+\varpi\right)
+A\left(\frac{\log|\operatorname{disc}L|}{m}+(1+\log m)^E\right)+10^4.
$$

Here $\varpi$ is the normalized weighted prime sum at poles of $j$ away from $6p$ (`P.M61427 102–108`). The coefficient of $h(j)$ on the right is $21/22$. This leaves a positive margin for the remaining estimates. `P.M57827 144–163` proves the displayed inequality, and `P.M44732 13–18` lists the simultaneous bounds on $\varpi$, the discriminant and $k$ that lead to contradiction.

Finally `P.M46991 7–9` and `P.M99069 26–28` supply abc at $t=10$, so $A=T(a)$ and $E=2^e$ with $a=2^{16}\cdot12=786432$ and $e=2^{13}\cdot12=98304$. By `P.M26075 8–10` and `P.M87355 14–38` the coefficient $C$ is at most $T(b)$ whenever $9\le e\le a$ and $a+e+36\le b$. Taking $b=2^{20}$ works. `P.M34273 24–27` and `P.M38520 7–11` assemble the strengthened result. `Statements.SerreUniformityQuestionProvedWA 16–22` keeps the quartic implication.

## WB · Project 04 · Eliminating the field discriminant

The single basis in `Statements.SerreUniformityQuestion 47–57` must realize each invertible $g$ satisfying $\det g=1$ **or** $p\nmid D$. This proof obtains a degree-only estimate in two stages.

**Cyclic subgroups.** For a non-CM curve over a field of degree at most $m$, a point whose Galois conjugates are all integer multiples of it has additive order at most

$$
B(m)=T(5000\cdot 2^{6m}+186).
$$

This is a bound on the order of a generator of a stable subgroup. The generator need not be rational. See `P.M39924 17–20` and `P.M95958 39`. The field-height input uses $T(5000\cdot2^u)$ for an auxiliary degree limit $u$ (`P.M69172 29–42`). The proof applies it with limit $6m$, feeding the order estimate at `P.M27780 55–66` into `P.M20755 44–55` and `P.M83833 9–17`.

**Remaining image obstruction.** Set $A(d)=T(17500\cdot 2^d)$. Above
$$
Q(d)=1000B(60d^2)+A(d)^{600},
$$
failure of SL leads to a curve $V$ over $K=\mathbb Q(j(V))$ with $[K:\mathbb Q]\le d$. The obstruction is a trace-zero matrix $J$ for which $z^2+\det J$ has no root modulo $p$. The Galois action intertwines $J$ up to sign (`P.M07643 11–16`, `P.M39924 22–29`, `P.M71246 20–22` and `P.M16904 10–29`).

To see why $D$ can disappear, write $j=j(V)$, $D_K=|\operatorname{disc}K|$ and $R_\infty$ for the normalized sum of $\log Nv$ at **finite** primes where $j$ has a pole (`P.M92196 29–31`). The estimates used at `P.M39924 34–51` and `P.M18681 46–68` include

$$
\begin{aligned}
R_\infty &\le 2h(j)/(p+1)+80,\\
\log\operatorname{rad}D_K &\le \log(6p)+dR_\infty+2d^2\log p+
10^{33}d^6\frac{h(j)+(\log p)^3}{p^{1/4}},\\
\log D_K &\le d\log\operatorname{rad}D_K+d^2\log d.
\end{aligned}
$$

The abc input has slope $7/6$. Its margin $1-5(7/6)/6=1/36$ explains the integer $288=8\cdot36$ chosen in `P.M18681 69–78`. The resulting inequalities at `P.M18681 91–108` are
$$
h(j)+1\le3600(1+A(d)(1+\log D_K))\log p,
\qquad p\le 10^{700}(d+h(j))^{120}.
$$

The proof combines these with the discriminant estimates to contradict the assumed prime size. `P.M08271 16–19` and `P.M71246 34–49` assemble SL and the unramified upgrade. `P.M20755 23–42` bounds $Q(d)+20$ by $T(2^{360d^2+13})$ and splits on $p\mid D$. Follow `P.M83833 31–33` to `Statements.SerreUniformityQuestionProvedWB 8–13`.

## WC · Project 08 · Keeping a logarithm of the discriminant

The hypothesis $p\nmid D$ is explicit in `Statements.SerreUniformityQuestion 67–77`. Here the main estimate for failure of SL, when $p\ge T(160)$ and $720d<p$, is the alternative

$$
h(j)\le(\log p)^{21}
\quad\text{or}\quad
R_F(j/1728)\le\frac{47}{48}h(j)+(\log p)^4
$$

(`P.M07643 22`, `P.M63409 21–24` and `P.M24807 136–142`). Put $A=T(252500\cdot2^d)$. The abc input uses $n=99$, giving slope $101/100$ and additive term $A(1+\log D)$ (`P.M71087 21–29` and `P.M31148 26–35`). The product $(101/100)(47/48)=4747/4800$ is strictly less than one. The proof handles $j/1728=0,1$ separately and obtains

$$
h(j)\le(\log p)^{21}+100A(1+\log D).
$$

Now use $p\le c(d+h(j))^\gamma$ with $c=10^{700}$ and $\gamma=120$ (`P.M22951 18–20` and `P.M10528 34–39`). The larger of $d+100A(1+\log D)$ and $(\log p)^{21}$ determines the next step. When the logarithm dominates, one must solve $p\le c2^\gamma(\log p)^{21\gamma}$. Otherwise the field term already bounds $p$ (`P.M90705 117–141`).

See the line-anchored passage translation below for how the sharpened alternative is assembled from the raw one.

The preliminary threshold, including the smaller primes, is

$$
T(2170)+120d+1+
\big(c\,2^{120}(42\cdot120)^{21\cdot120}\big)^2+
c\big(2(d+100A L(D))\big)^{120}.
$$

See `P.M22951 11`, `P.M35681 15–28` and `P.M90705 184–216`. Above that threshold SL suffices for GL when $p\nmid D$ (`P.M90705 218–232`). The numerical simplification at `P.M66409 9–27` and `P.M66409 36–58` bounds the threshold by $A^{256}L(D)^{120}$. The shift by eight comes from $T(u)^{256}=T(u+8)$. `P.M78024 4` and `Statements.SerreUniformityQuestionProvedWC 8–13` pass this to the public result.

### Line-anchored passage translation: assembling the WC estimate

<!-- passage-translation:start -->
The WC alternative quoted above is not proved in one place. It is assembled
from a raw alternative with a worse coefficient, proved in project-04, and a
chain of eight implications in project-08 that sharpens the coefficient from
`23/24 + 1/p` to `47/48` and the additive term from `50 log p` to `(log p)^4`.
This passage reads the three cited anchors in full. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in the
project named at each anchor, recoverable byte-for-byte (SHA-256 checked
against the source inventory) with
`python3 scripts/edition.py --restore <project> P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w336002` | project-04 `P.M07643:22` | `def w336002 : ℕ := 2 ^ 2 ^ 160` | the prime threshold `T(160)`: reading name `hugePrimeThreshold` |
| `w339591` | project-04 `P.M07643:24–28` | `def w339591 : Prop := ∀ (F) [NumberField F] (W) (p), W.Δ ≠ 0 → p.Prime → w336002 ≤ p → 2 * finrank ℚ F + 1 < p → w158996 W p → ht (w420111 W) ≤ log p ^ 21 ∨ w647290 (w420111 W / 1728) ≤ (23 / 24 + 1 / p) * ht (w420111 W) + 50 * log p` | the raw height-or-radical alternative: reading name `heightOrRadicalBound` |
| `w212785` | project-08 `P.M63409:21–24` | `def w212785 : Prop := ∀ (F) [NumberField F] (W) (p), W.Δ ≠ 0 → p.Prime → w336002 ≤ p → 720 * finrank ℚ F < p → ¬ w763110 W p → ht (w420111 W) ≤ log p ^ 21 ∨ w647290 (w420111 W / 1728) ≤ 47 / 48 * ht (w420111 W) + log p ^ 4` | the sharpened alternative used in WC: reading name `SmallJHeightOrRadicalOfSmallImage` |
| `w399979` | project-08 `P.M63409:26–31` | `def w399979 : Prop := w293809 → w912795 → w634010 → w033629 → w878901 → w308041 → w697638 → w339591 → (extra hypothesis) → w212785` | the eight-input implication chain: reading name `JHeightOrRadicalOfImageEstimates` |
| `w927069` | project-08 `P.M24807:136–142` | `theorem w927069 : w212785 := w593791 w580289 w526578 w712542 w984206 w786795 w973145 w661327 w933886.1 w083987` | the assembly proving the sharpened alternative |

### The raw alternative (`P.M07643:24–28`)

The threshold is `w336002 = 2 ^ 2 ^ 160` at `P.M07643:22`, the guide's
`T(160)`. For a nondegenerate Weierstrass curve `W` over a number field `F`
and a prime `p ≥ w336002` with `2 * finrank ℚ F + 1 < p`, assuming the
Cartan-normalizer image condition `w158996 W p` (existence of a basis in which
every Galois conjugate is scalar composed with one fixed trace-zero matrix
`J`, lines 14–16), the conclusion is the alternative: either the height is
already small, `ht (w420111 W) ≤ log p ^ 21`, or the logarithmic radical of
`j/1728` is at most `(23/24 + 1/p) * ht + 50 * log p`. Here `w420111 W` is the
`j`-invariant (`jInv2` in the reading edition) and `w647290` is the
logarithmic radical (`R_F`). The coefficient `23/24 + 1/p` is below `1` but
only just. No use is made of `p ∤ D` at this stage. The hypothesis is the
image condition, not its negation.

### The sharpened alternative and its chain (`P.M63409:21–31`)

`w212785` at `P.M63409:21–24` restates the conclusion under the WC hypotheses
directly: `720 * finrank ℚ F < p` (which absorbs `2d + 1 < p`) and the failure
of SL, `¬ w763110 W p` (reading name `GaloisImageContainsSL`). The coefficient
is now the constant `47/48`, and the additive term is `(log p)^4` in place of
`50 log p`. Since `p ≥ 2^(2^160)`, one has `47/48 ≤ 23/24 + 1/p` with room to
spare, and after the first alternative is excluded the two bounds differ
exactly in the coefficient gap that the WC slope product
`(101/100)(47/48) = 4747/4800 < 1` exploits.

The derivation is the definition `w399979` at `P.M63409:26–31`. It is an
implication whose hypotheses are eight named inputs in sequence, ending in
`w339591` itself, followed by one further explicit hypothesis: for primes
`p ≥ 3` with `¬ w763110 W p`, the denominator radical satisfies
`w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 80`. Reading the chain
from the output backwards: the sharpened alternative needs the raw
alternative (last named input), the prime bound for stable torsion lines
`w697638` (defined at `P.M63409:11–15`), and six earlier inputs
(`w293809`, `w912795`, `w634010`, `w033629`, `w878901`, `w308041`) that supply
the family, the classification, and the local height bounds feeding the
coefficient improvement. How the coefficient actually improves from
`23/24 + 1/p` to `47/48` happens inside the proof of the implication whose
statement is `w399979`. That proof is outside the cited lines and is a black
box here.

### The assembly (`P.M24807:136–142`)

The theorem `w927069 : w212785` at `P.M24807:136–142` applies `w593791` to
nine arguments: five components read off earlier records (`w580289`,
`w526578`, `w712542`, `w984206`, `w786795`), then `w973145`, the proof
`w661327` of the stable torsion prime bound `w697638` (given at
`P.M24807:127–134`, itself an assembly of eight components), the first
component `w933886.1` of a pair, and `w083987`.
So the sharpened alternative is not derived from the raw alternative by a
short calculation in these lines. It is certified by feeding the full
implication chain with previously assembled inputs. The guide's threshold
arithmetic after this point (the larger of the two bounds, the equation
`p ≤ c 2^γ (log p)^(21γ)`, and the bound `A^256 L(D)^120`) is already traced
above and is not repeated here.

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The proof of the raw alternative `w339591` (`P.M07643:24–28`), and of the
  prior statement `w519085` at `P.M07643:30–33` that derives from it the
  single-bound form with `50 * |A| * (1 + log |(discr F : ℝ)|)`.
- The proof of the implication `w399979` (`P.M63409:26–31`), including the six
  inputs before `w697638` and `w339591`, and the extra denominator-radical
  hypothesis at `P.M63409:29–30`.
- The nine arguments of `w593791` in `w927069` (`P.M24807:136–142`) beyond
  `w661327`, whose own statement and proof are at `P.M24807:127–134`.
- The definitions `w158996` (image condition, `P.M07643:14–16`), `w903213`
  (trace-zero matrix condition, `P.M07643:11–12`), `w763110` (SL containment),
  `w420111` (`j`-invariant), `w647290` (logarithmic radical), and `w280357`
  (denominator radical). Used at their types only.
<!-- passage-translation:end -->

## WD · Project 07 · A direct rational estimate

`Statements.SerreUniformityQuestion 87–96` defines the rational assertion at an arbitrary threshold. Start with the integer abc bound for positive coprime $a,b$ and $a+b=c$ in `P.M71087 10–13`. Taking parameter five gives

$$
c\le 2^{T(150)}\operatorname{rad}(abc)^{7/6},
\qquad 150=12\cdot5+90.
$$

For $x=u/v\ne0,1$ in lowest terms the proof uses $u+(v-u)=v$, with signs handled in the integer estimate. The logarithm of the radical of $|u(v-u)v|$ is bounded by $R_{\mathbb Q}(x)$. Taking logarithms and using $\log 2\le1$ gives $h(x)\le(7/6)R_{\mathbb Q}(x)+T(150)$ (`P.M53374 19–26`, `P.M53374 59–85` and `P.M53374 87–90`).

The general implication at `P.M01398 42–51` uses a slope $1\le\kappa<6/5$ and additive constant $c_0\ge0$. It gives SL above

$$
\left(10^{50}d^6\,2^d D
\left(\frac{1+c_0}{1-5\kappa/6}\right)^2\right)^{640d}.
$$

The mechanism is a contradiction. Failure of SL forces a bound on $p^{1/4}$ in terms of $h(j)$ (`P.M01398 58–64`). The height estimate gives $h(j)+1\le100(1+c_0)\log p/(1-5\kappa/6)$ (`P.M94702 79–85`). `P.M15040 19–22` and `P.M15040 149–162` show these cannot both hold above the threshold.

With $d=D=1$, $\kappa=7/6$, $c_0=T(150)$, the threshold is at most $T(150)^{1920}\le T(161)$ since $1920\le2^{11}$. Every prime is coprime to the discriminant of $\mathbb Q$, so the full-image implication applies (`P.M35681 26–28` and `P.M53374 92–120`). The same internal result has a second conclusion comparing two curves. `P.M10056 6–14` takes the first for this question, and `Statements.SerreUniformityQuestionProvedWD 8–13` transports it to the stated bound.

For a first pass through the four proofs, the following modules occur respectively in parts 7, 5, 9 and 8 of the [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). The [source inventory](../CONTRIBUTING.md#trace-the-mathematics) locates the original files.

```sh
python3 scripts/inventory.py --copies project-06 P.M44732
python3 scripts/inventory.py --copies project-04 P.M20755
python3 scripts/inventory.py --copies project-08 P.M66409
python3 scripts/inventory.py --copies project-07 P.M53374
```
