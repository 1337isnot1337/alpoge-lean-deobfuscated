# Szpiro’s conjecture over number fields and over the rationals

Both proofs use $c_4^3-c_6^2=1728\Delta$. Over a number field the source applies abc to $j/1728$ and accounts for common factors place by place. Over $\mathbb Q$ it first extracts fourth and sixth powers from integral invariants and then applies integer abc. In both proofs the cost of the two powers is $1/3+1/2=5/6$. The remaining sixth explains the limiting exponent.

The Alpöge–Anonymous–Claude release splits `Statements.SzpiroConjecture 175–191` across two projects. The statement files are byte-identical. Each project proves named parts in its own environment.

| Project and reading edition | Public parts | Original theorem |
| --- | --- | --- |
| [project-05, part A](../EntryPoints/project-05/SzpiroConjectureA.lean#L67-L82) | `OverField ∧ ConstantComputable` | `w307933.w765667` |
| [project-10, part B](../EntryPoints/project-10/SzpiroConjectureB.lean#L114-L126) | `OverRationals` | `w266767.w765667` |

These are original source references, checked against the inventory. This walkthrough does not independently verify the imported abc estimates, identify the formal conductor with other definitions in the literature, or report a new Lean build. The [sharp version](SzpiroConjectureSharp.md) has additional conclusions.

## Part A in project-05

### Which discriminant and which conductor?

`Statements.SzpiroConjecture 39–63, 79–87` takes a number field $F$ of degree $d$ and a Weierstrass curve $W/F$ with $\Delta\ne0$. At each finite place $v$ let $m_v$ be `minDiscOrd`. To compute its defining infimum, vary the model by changes of variables over $F$ and require all five coefficients to be integral at $v$. The test for an index $n$ is that the resulting discriminant fails to be divisible by the $(n+1)$st power of the prime. The source can therefore work with a different minimizing model at each place.

The tame exponent $f_v$ is zero if $m_v=0$. Otherwise it is one if a minimizing model has $c_4$ a unit, and two in the remaining case. Write

$$
D=\frac1d\sum_v m_v\log Nv,\qquad T=\frac1d\sum_v f_v\log Nv,\qquad
L=\frac{\log|\operatorname{disc} F|}{d},
$$

where $Nv$ is the absolute ideal norm. The first quantity concerns the curve and the third concerns its base field. For every $m\in\mathbb N$ the target is

$$
D\le \left(6+\frac1{m+1}\right)(T+L)+7C(d,36m+40)+72.
$$

Here $C(d,t)=\operatorname{tower}(100(d+1),d+t)$, with $\operatorname{tower}(0,x)=x$ and each subsequent step replacing the value by 2 raised to that value (lines 11–23).

### How the local terms lead to the exponent

`P.M52474 44–47` invokes `w664660` with the number-field abc estimate `w882926`. Its input is spelled out in `P.M24050 10–12` and `P.M71087 21–25`. For $x\ne0,1$, absolute logarithmic height $h$ and $\epsilon=1/(t+1)$, it gives

$$
h(x)\le (1+\epsilon)(R(x)+L)+C(d,t).
$$

Here $R(x)$ sums $\log Nv/d$ once at each place where $x$ or $x-1$ is a nonunit. `P.M15099 16–22` gets this estimate from `P.M84615 251–275`, which enlarges an earlier constant to the displayed tower. Follow `P.M18111 54–55` and `P.M05588 58–61` to see the local estimates supplied to the reduction.

Suppose $c_4c_6\ne0$. Set $j=c_4^3/\Delta$ and
$x=j/1728$. Then $x-1=c_6^2/(1728\Delta)$, so abc applies. Use additive orders and put

$$
s_v=(\operatorname{ord}_v\Delta-m_v)/12,\quad
a_v=\operatorname{ord}_v c_4-4s_v,\quad b_v=\operatorname{ord}_v c_6-6s_v,
$$

$$
g_v=\min(3a_v,2b_v,m_v+\operatorname{ord}_v1728).
$$

`P.M44073 172–197` defines these adjusted orders and states the local inequality. With $r_v$ the indicator for the radical $R(x)$ it reads

$$
g_v+r_v\le a_v+b_v+f_v+4\operatorname{ord}_v6.
$$

Why is there a correction at 2 and 3? `P.M75699 38–112` uses a uniformizer $\pi$ and a short Weierstrass model. If the minimal invariants are divisible to orders $4t$ and $6t$, rescaling by $\pi^t/6$ would contradict minimality whenever $t>\operatorname{ord}_v6$. `P.M31966 166–229` chooses a minimizing model with `Nat.sInf_mem` and uses this restriction in the three conductor cases. For example, at a prime away from 6 with $m_v>0$ and $a_v=0$, the common order $g_v$ vanishes and $f_v=1$ already covers $r_v$.

Write $A,B,G$ for the normalized sums of $a_v,b_v,g_v$ against $\log Nv$ and $H=h(x)+G$. The estimates in `P.M44073 201–214`, proved in `P.M28203 269–352` and `P.M37077 325–374`, separate two cases.

* When both invariants are nonzero, $D\le H$, $3A\le H$ and $2B\le H+\log 2$. Thus $A+B\le 5H/6+(\log 2)/2$.
* When either invariant vanishes, $D\le 5T+12\log 6$. Here $j$ is 0 or 1728. The proof handles this case before the call to abc at $x$.

`P.M14037 377–439, 482–538` combines the estimates. In the first case, summing the local inequality gives $G+R(x)\le A+B+T+4\log 6$. Since $G\ge0$, adding $G$ to the abc estimate and inserting the bound on $A+B$ yields

$$
\frac{1-5\epsilon}{6}H
\le(1+\epsilon)\left(T+L+4\log6+\frac{\log2}{2}\right)+C(d,t).
$$

The proof bounds the two logarithmic corrections together by 8. It treats the exceptional case using abc at $-1$ to control the constant term. The resulting estimate works for $\max(D,h(j)-\log1728)$.

### Why the input is shifted by 40

Set $t=36m+40$. Then $0<\epsilon=1/(36m+41)<1/5$ and

$$
\frac{6(1+\epsilon)}{1-5\epsilon}=6+\frac1{m+1}.
$$

`P.M20432 15–35, 37–45, 47–75` obtains additive cost $7C(d,t)+56$ for the maximum. The common public allowance $7C(d,t)+72$ also covers restoring $\log1728$ in the $j$ estimate. `Statements.SzpiroConjectureProvedA 9–42` transports **only the first projection** of `w336477`, the discriminant bound, along with a separate proof of `Computable₂`.

For computability, `P.M15099 24–30, 41–44` expresses the tower by primitive recursion. `P.M59046 13–28` composes a computable binary function with $m\mapsto36m+40$ and $u\mapsto7u+72$. `P.M25538 76–77` extracts precisely this component. It is the numerical constant function whose computability is asserted.

## Part B in project-10

### The conductor comes from Tate forms

`Statements.SzpiroConjecture 31–33, 95–160` requires a globally minimal integral equation, meaning that no integral model related by a rational variable change has smaller absolute discriminant. At $p$ consider integral $p$-adic models of the rational curve in the listed Tate forms. For a model $U$ and symbol $\kappa$ the candidate exponent satisfies

$$
f+\operatorname{componentCount}(\kappa)=v_p(\Delta_U)+1.
$$

`conductorExponent` takes the infimum of those natural numbers, and `conductor` forms $N=\prod_p p^{f_p}$. For a model of type $\mathrm I_n$, the discriminant valuation is $n$ and the component count is $\max(n,1)$. The candidate exponent $f=n+1-\max(n,1)$ is zero at $n=0$ and one at $n>0$ (`Statements.SzpiroConjecture 105–106, 136–137, 151–153`).

The proof first works with $T_W=Q(c_4,\Delta)$, where
$Q(x,z)=\prod_{p\mid z}p^{1+\mathbf1_{p\mid x}}$ ([`weightedRadical`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L17) and [`curveWeightedRadical`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L23), `w537826` and `w445573`, `P.M44073 11, 17`).

The [reduction `ConductorBoundsOfTateData`](../Edition/P/Consequences/T/TateDiscriminantAndConductorStatements.lean#L66-L67) (`w716296`, `P.M60503 61–62`) takes three inputs in this order. They are hypotheses of this step. Here $v$ is the valuation in $\mathbb Z_p$.

1. [`TateConductorComponentFormula`](../Edition/P/Consequences/C/ConductorCountingStatementsAndTateModels.lean#L69-L72) (`w630337`, `P.M38960 64–67`). Let $E$ be an equation over $\mathbb Q_p$ with $\Delta\ne0$, and $U$ a model of $E$ over $\mathbb Z_p$ in the Tate form of a symbol $\kappa$. Then the conductor exponent $f$ of $E$ satisfies $f+\operatorname{componentCount}(\kappa)=v(\Delta_U)+1$.
2. [`TateNormalFormExists`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L64-L66) (`w861041`, `P.M47790 58–60`). For an integral globally minimal $W$ with $\Delta\ne0$ and every prime $p$, some change of variables $C$ over $\mathbb Z_p$ with $u=1$ puts $W$ over $\mathbb Z_p$ in the Tate form of a symbol $\kappa$.
3. [`AdditiveDiscValuationBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L68-L71) (`w696498`, `P.M47790 62–65`). Let $U$ be any equation over $\mathbb Z_p$ with $\Delta_U\ne0$, in the Tate form of a symbol $\kappa$ different from every $\mathrm I_n$. Then $p\mid c_4(U)$ and $\operatorname{componentCount}(\kappa)+1\le v(\Delta_U)\le\operatorname{componentCount}(\kappa)+1+v_p(1728)$, where $v_p(1728)$ is the $p$-adic valuation of the integer 1728.

Why does the infimum in the definition give the value in the first formula? The [local conductor proof](../Edition/P/Consequences/L/LocalConductorViaModels.lean#L26-L37) (`P.M69419 20–31`) uses [two facts](../Edition/P/Consequences/T/TateReductionAndConductorSpecifications.lean#L106-L112). The component count is at most $v_p(\Delta_U)+1$, so subtracting it gives a natural number that satisfies the candidate equation. By [uniqueness of the Tate invariants](../Edition/P/Consequences/C/ConductorCountingStatementsAndTateModels.lean#L64-L67), every other model of $E$ in Tate form has the same symbol and discriminant valuation. Hence every candidate equals this one. Taking the infimum of that singleton gives $f_p$.

The conclusion is [`MinimalModelConductorExponentBounds`](../Edition/P/Consequences/T/TateDiscriminantAndConductorStatements.lean#L60-L64) (`w580777`, `P.M60503 55–59`). Take an integral globally minimal $W$ with $\Delta\ne0$, a prime $p$ and the conductor exponent $f_p$ of $W$ over $\mathbb Q_p$. Then $f_p=0$ if $p\nmid\Delta$, $f_p=1$ if $p\mid\Delta$ and $p\nmid c_4$, and $2\le f_p\le2+v_p(1728)$ if $p$ divides both. The source proves the three inputs as [`conductor_component_formula`](../Edition/P/Consequences/E/EffectiveConductorCountingAssembly.lean#L100-L101), [`divisibility_assembly_input`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L62) and [`joint_input_of_auxiliary_results`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L64-L71) (`w544101`, `w661081` and `w975168`, `P.M77214 94–95`, `P.M64755 56, 58–65`). [`paired_result_of_joint_inputs`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L73-L74) (`w774172`, `P.M64755 67–68`) applies the reduction to them.

**The local exponent.** [`conductor_bounds_of_tate_data`](../Edition/P/Consequences/C/ConductorBoundsFromTateModels.lean#L44-L76) (`w124191`, `P.M15595 39–71`) proves the reduction. Global minimality is used only to apply the second input, which gives $C$ with $u=1$ and $\kappa$. A change of variables multiplies $c_4$ by $u^{-4}$ and $\Delta$ by $u^{-12}$, so $C\cdot W$ has the same $c_4$ and $\Delta$ as $W$. By [`variable_change_is_padic_model`](../Edition/P/Consequences/C/ConductorBoundsFromTateModels.lean#L34-L42) (`w064785`, `P.M15595 29–37`), $C\cdot W$ is a model of $W$ over $\mathbb Q_p$. The first input needs $\Delta\ne0$ over $\mathbb Q_p$, which follows from $\Delta\ne0$ ([lines 51–52](../Edition/P/Consequences/C/ConductorBoundsFromTateModels.lean#L51-L52)). It then gives $f_p+\operatorname{componentCount}(\kappa)=v(\Delta)+1$. Divisibility of an integer by $p$ is the same in $\mathbb Z_p$ and in $\mathbb Z$ ([`padic_dvd_int_iff`](../Edition/P/Consequences/C/ConductorBoundsFromTateModels.lean#L17-L18), `w683449`, `P.M15595 12–13`).

* If $\kappa=\mathrm I_n$, the Tate form gives $p^n\mid\Delta$, $p^{n+1}\nmid\Delta$, and $n=0$ or $p\nmid c_4$. So $v(\Delta)=n$ ([`valuation_eq_of_pow_dvd_not_succ_dvd`](../Edition/P/Consequences/C/ConductorBoundsFromTateModels.lean#L20-L26), `w462187`, `P.M15595 15–21`). The [component count](../Edition/P/Consequences/L/LocalReductionTypesAndConductor.lean#L28-L36) of $\mathrm I_n$ is $\max(n,1)$ (`P.M72228 23–31`), so $f_p+\max(n,1)=n+1$. For $n=0$ this gives $f_p=0$, and $p^1\nmid\Delta$ says $p\nmid\Delta$. For $n>0$ it gives $f_p=1$, $p\mid p^n\mid\Delta$, and the last condition gives $p\nmid c_4$.
* Otherwise the third input, applied to $C\cdot W$ with $\Delta\ne0$ for $C\cdot W$ ([lines 71–73](../Edition/P/Consequences/C/ConductorBoundsFromTateModels.lean#L71-L73)), gives $p\mid c_4$ and the two bounds on $v(\Delta)$. Since $f_p=v(\Delta)+1-\operatorname{componentCount}(\kappa)$, they give $2\le f_p\le2+v_p(1728)$. The lower bound also gives $v(\Delta)\ge1$, so $p\mid\Delta$ by the same nonvanishing ([`dvd_of_one_le_valuation`](../Edition/P/Consequences/C/ConductorBoundsFromTateModels.lean#L28-L32), `w539978`, `P.M15595 23–27`).

In each case the proof shows the clause whose hypotheses hold. The hypotheses of the other two clauses contradict what it has found.

**The finite product.** The [entry proof](../EntryPoints/project-10/SzpiroConjectureB.lean#L63-L112) identifies the public and imported sets of candidate exponents, then their infima and the products over primes. The conductor is $N=\prod_p p^{f_p}$, written with `∏ᶠ` over all primes ([`importedConductor`](../Edition/P/Consequences/L/LocalReductionTypesAndConductor.lean#L80-L83), `v579723`, `P.M72228 75–78`). In Lean `∏ᶠ` is 1 when infinitely many factors differ from 1. [`integralConductorExponent` and `integral_conductor_exponent_at_prime`](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L16-L24) (`w916579` and `w543046`, `P.M93117 11–19`) give a function on all natural numbers, with value $f_n$ at a prime $n$ and 0 otherwise. [`conductor_eq_discr_prime_product`](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L36-L53) (`w387742`, `P.M93117 31–48`) rewrites each factor of `∏ᶠ` with this function ([lines 49–50](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L49-L50)); the product still ranges over primes. By the first clause, a factor differs from 1 only at a prime dividing $|\Delta|$. Since $\Delta\ne0$, such a prime lies in the prime factors of $|\Delta|$ as a natural number ([line 43](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L43)). So `∏ᶠ` becomes the ordinary product over this finite set, and $N=\prod_{p\mid\Delta}p^{f_p}$.

[`conductor_radical_bounds_of_local`](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L66-L94) (`w385480`, `P.M93117 61–89`) proves both parts of [`ConsequencesOfConductorBounds`](../Edition/P/Consequences/T/TateDiscriminantAndConductorStatements.lean#L69) (`w314753`, `P.M60503 64`). Both parts rewrite $N$ as this finite product and compare it with $T_W$ prime by prime, reading the clauses at each prime of $\Delta$ through [`conductor_exponent_bounds_at_bad_prime`](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L26-L34) (`w026316`, `P.M93117 21–29`).

* [`PositiveConductorAndWeightedRadicalDvd`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L22-L24) (`w146202`, `P.M47790 16–18`) states $1\le N$ and $T_W\mid N$. See [the common setup and first case, lines 66–76](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L66-L76) (together `P.M93117 61–71`). A product of powers of primes is nonzero, so $N\ge1$. The factor of $T_W$ at $p$ is $p^2$ if $p\mid c_4$ and $p$ otherwise. It divides $p^{f_p}$ because $f_p\ge2$, respectively $f_p=1$.
* [`ConductorDivides1728WeightedRadical`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L26-L28) (`w571087`, `P.M47790 20–22`) states $N\mid1728\,T_W$. See [the second case](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L77-L94) (`P.M93117 72–89`). Here $p^{f_p}$ divides the factor of $T_W$ times $p^{v_p(1728)}$, because $f_p\le2+v_p(1728)$, respectively $f_p=1$. The product of the $p^{v_p(1728)}$ divides 1728 ([`prod_prime_valuation_pow_dvd`](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L55-L64), `w112949`, `P.M93117 50–59`).

With $N\ge1$, $T_W\mid N$ gives $T_W\le N$. The bound $B$ of the next section is `sizeRoot` (`Statements.SzpiroConjecture 170–171`) with parameters $\epsilon,K$, evaluated at the conductor $N$; the proof works with its copy [`importedSizeRoot`](../Edition/P/Consequences/E/ExplicitModularAndEllipticHeightBounds.lean#L20-L21) (`w707298`, `P.M66928 14–15`), identified with it by [`SzpiroRationalProof.sizeRoot_eq_imported`](../EntryPoints/project-10/SzpiroConjectureB.lean#L54) (`rfl`). For $0<\epsilon<1/5$ and $1\le K$, as a function of its natural-number argument it is nondecreasing ([`size_root_mono`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L26-L35), `w980737`, `P.M75345 21–30`). The parameters of the next section, $\epsilon=1/(n+6)$ and $K=\operatorname{tower}(3,12(n+5)+90)$, satisfy these conditions; the source checks them at `P.M04824 21–25`. In `conductor_bound_of_abc_and_divisibility` (`w689739`) the source obtains $T_W\le N$ by `Nat.le_of_dvd` ([line 72](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L72)) and compares the two values with `size_root_mono` ([line 74](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L74)) (`P.M75345 67, 69`). The abc estimate bounds the invariants by the twelfth power of the value at $T_W$ ([lines 78–80](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L78-L80), `P.M75345 73–75`), and the comparison raised to the twelfth power gives the bound with $N$. Raising to the twelfth power uses that the value at $T_W$ is nonnegative (line 75, `P.M75345 70`), which follows from $T_W\ge1$ (line 73, `P.M75345 68`). This is the direction needed to replace $T_W$ by $N$.

The Szpiro estimate uses the first projection, $1\le N$ and $T_W\mid N$. [`szpiro_bounds_given_abc`](../Edition/P/Arithmetic/E/ExplicitWeierstrassConductorBounds.lean#L15-L16) (`w322033`, `P.M04824 9–10`) passes [`conductor_pos_and_weighted_radical_dvd`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L76-L77) (`w137817`, `P.M64755 70–71`) to [`szpiro_bounds_of_divisibility_and_tamagawa`](../Edition/P/Consequences/C/CombinedAndSecondaryBoundAssembly.lean#L15-L17) (`w190578`, `P.M56423 9–11`). This is the projection `.1` of the pair proved by `conductor_radical_bounds_of_local`. The second part, [`conductor_dvd_1728_mul_weighted_radical`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L79-L80) (`w040551`, `P.M64755 73–74`), is used only by [`conditional_modular_fiber_bound`](../Edition/P/Arithmetic/E/ExplicitWeierstrassConductorBounds.lean#L18-L19) (`w365301`, `P.M04824 12–13`), a bound outside this guide. The conclusion of the reduction, `paired_result_of_joint_inputs`, is used only at lines 77 and 80 of `DivisibilityAndJointCorollaries.lean`. The first part reads the first clause through the finite product ([line 48](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L48)) and, at each prime of $\Delta$, the value $f_p=1$ and the lower bound $f_p\ge2$ ([lines 75–76](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L75-L76)). The upper bound $f_p\le2+v_p(1728)$ is read only at [line 85](../Edition/P/Consequences/C/ConductorAndWeightedRadicalComparison.lean#L85), in the second part. In the additive case the first projection needs only $f_p\ge2$. The Lean proof obtains that projection from a theorem proving both divisibilities, so the upper bound still occurs in the proof of the pair.

**An example at 11.** For the equation $[0,-1,1,-10,-20]$ the source checks $\Delta=-161051$ and $c_4=496$ ([`conductor_eleven_curve_discr` and `conductor_eleven_curve_c_four`](../Edition/P/Consequences/C/ConductorElevenFromLocalFormula.lean#L18-L22), `w732369` and `w192178`, `P.M83478 13–17`). As arithmetic, $161051=11^5$; the source uses this factorisation at [line 74](../Edition/P/Consequences/C/ConductorElevenFromLocalFormula.lean#L74) (`P.M83478 69`). It is globally minimal in the sense of [`ImportedIsGloballyMinimal`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L19-L21) (`w588313`, `P.M44073 13–15`). The [sharp version](SzpiroConjectureSharp.md#why-a-divisor-count-gives-the-third-conclusion) gives a direct check for this example; it is the guide's own, not the source's. Write the scale of a rational change of variables as $u=a/b$ in lowest terms. The new discriminant is $-11^5 b^{12}/a^{12}$. Integrality forces $a^{12}\mid 11^5$, hence $|a|=1$, so its absolute value cannot decrease. Since $496=45\cdot11+1$, $11\nmid c_4$. Under the three inputs, the first clause gives $f_p=0$ for $p\ne11$ and the second gives $f_{11}=1$. So $N=11=T_W$.

The source states [this value](../Edition/P/Consequences/T/TateDiscriminantAndConductorStatements.lean#L71) (`w612590`, `P.M60503 66`) but proves it without the walkthrough above. [`elevenCurve_condExp_formula`](../Edition/P/Consequences/C/ConductorElevenFromLocalFormula.lean#L36-L58) (`w309618`, `P.M83478 31–53`) shows that the given equation is a model of itself by the change of variables 1 ([lines 51–54](../Edition/P/Consequences/C/ConductorElevenFromLocalFormula.lean#L51-L54)) and that it is in the Tate form of $\mathrm I_n$ ([lines 48–50](../Edition/P/Consequences/C/ConductorElevenFromLocalFormula.lean#L48-L50)) whenever $p^n\mid161051$, $p^{n+1}\nmid161051$ and ($n=0$ or $p\nmid496$), and applies the first input. [`elevenCurve_conductor_of_local_formula`](../Edition/P/Consequences/C/ConductorElevenFromLocalFormula.lean#L60-L79) (`w624069`, `P.M83478 55–74`) uses it with $\mathrm I_5$ at 11 and $\mathrm I_0$ at every other prime. Neither global minimality nor the second and third inputs appear. The unconditional value comes from [`paired_corollary_of_joint_results`](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L118-L120) (`w054341`, `P.M64755 112–114`), which supplies the first input.

**An example at 2 and 3.** Take $y^2=x^3+1$, with coefficients $[0,0,0,0,1]$. Then $b_2=b_4=0$ and $b_6=4$, so $c_4=b_2^2-24b_4=0$. In $\Delta=-b_2^2b_8-8b_4^3-27b_6^2+9b_2b_4b_6$ only $-27b_6^2$ remains, so $\Delta=-432=-2^4\cdot3^3$. Both primes divide $c_4$ as well, so each contributes exponent 2 to $T_W$. We can check global minimality as in the preceding example. The new discriminant is $-432\,b^{12}/a^{12}$. Integrality forces $a^{12}\mid2^4\cdot3^3$, hence $|a|=1$, so its absolute value cannot decrease. Here $T_W=2^2\cdot3^2=36$. Since $1728=2^6\cdot3^3$, $v_2(1728)=6$ and $v_3(1728)=3$. Under the three inputs, the first clause gives $N=2^{f_2}\cdot3^{f_3}$, and the third gives $2\le f_2\le8$ and $2\le f_3\le5$. As $2^2\cdot3^2=36$ and $2^8\cdot3^5=1728\cdot36$, this gives $36\mid N\mid1728\cdot36$.

### From integer abc to a bound for all three invariants

For $n\ge0$ set $\epsilon=1/(n+6)$ and $K=\operatorname{tower}(3,12(n+5)+90)$. The public definition at `Statements.SzpiroConjecture 170–171, 181–186` fixes

$$
B=6\big(K(36N)^{1+\epsilon}\big)^{1/(2(1-5\epsilon))}.
$$

`P.M04824 9–10, 15–25` supplies integer abc at index $n+5$ via `P.M15099 12–18` and `P.M51623 25–35`. The input in `P.M71087 10–13` bounds $c$ for positive coprime $a+b=c$ by $K\operatorname{rad}(abc)^{1+\epsilon}$. Follow `P.M56423 9–11` into `P.M75345 16–19, 63–76`.

1. Choose the largest positive $u$ with $c_4=u^4x$ and $c_6=u^6y$ for integers $x,y$. `P.M15763 10–19, 42–61` compares the integral short model with coefficients $-27x,-54y$ to the original. Its discriminant is $(6/u)^{12}\Delta$, so minimality forces $u\le6$. This explains the bounded search in `P.M63382 49–73`. No prime can divide $x$ to order at least 4 and $y$ to order at least 6 simultaneously.
2. Put $z=x^3-y^2\ne0$, $M=\max(|x|^3,y^2,|z|)$. For $xy\ne0$, divide the signed triple $x^3,-y^2,z$ by $g=\gcd(x^3,-y^2)$ before applying abc (`P.M86726 36–55`). The prime-by-prime divisibility at `P.M72165 64–109` gives $g\operatorname{rad}(|q|)\mid |xy|Q(x,z)$ for $q$ the product of the divided terms. Thus $M\le K(|xy|Q(x,z))^{1+\epsilon}$. Since $|xy|^6\le M^5$, this gives $M^{(1-5\epsilon)/6}\le K Q(x,z)^{1+\epsilon}$. `P.M72165 149–268` handles zero invariants separately and carries out the estimate.
3. Since $u^{12}z=1728\Delta$, the extra primes 2 and 3 contribute at most $2^2 3^2=36$ to $Q(x,z)$ beyond $T_W$. `P.M63382 75–108` restores the factor $u^{12}$ and `P.M75345 21–30, 40–49, 63–76` uses monotonicity to obtain
   $$
   \max(|c_4|^3,c_6^2,1728|\Delta|)\le B^{12}.
   $$

**How the three pieces are assembled.** [`invariant_power_bound_of_natural_inequality`](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L21-L24) (`w636706`, `P.M75345 16–19`) takes $0<\epsilon<1/5$, $1\le K$ and the abc hypothesis [`AbcInequalityAt`](../Edition/P/AdditionalResults/A/AbcAndEffectiveNumberFieldVariants.lean#L17-L18) at $\epsilon,K$ (`w481361`, `P.M71087 12–13`). It applies [`invariant_power_of_radical_power`](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L54-L113) (`w913522`, `P.M63382 49–108`), with $\epsilon,K$ and the conditions $0<\epsilon$, $\epsilon<1/5$ and $1\le K$, to two further arguments. The first is [`minimal_model_common_scale_bound`](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L47-L66) (`w065003`, `P.M15763 42–61`). The second is the bound for primitive pairs that [`gcd_scaled_abc_implies_radical_bound`](../Edition/P/Consequences/W/WeightedRadicalBoundFromScaledAbc.lean#L189-L273) (`w282376`, `P.M72165 184–268`) obtains from [`abc_bound_implies_gcd_scaled_bound`](../Edition/P/Consequences/A/AbcBoundForIntegerTriples.lean#L41-L60) (`w751923`, `P.M86726 36–55`) and the abc hypothesis. That second argument is step 2. The two paragraphs below follow steps 1 and 3 and take it as given.

**The common scale.** [`MinimalModelCommonScaleBound`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L155-L157) (`w880273`, `P.M44073 149–151`) states the following. Let $W$ be an equation over $\mathbb Z$ with $\Delta\ne0$, globally minimal in the sense of [`ImportedIsGloballyMinimal`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L19-L21) (`w588313`, `P.M44073 13–15`), and let $u>0$ be a natural number with $u^4\mid c_4$ and $u^6\mid c_6$. Then $u\le6$. The public notion of global minimality is identified with `ImportedIsGloballyMinimal` by [`SzpiroRationalProof.globalMinimality_eq_imported`](../EntryPoints/project-10/SzpiroConjectureB.lean#L52) (`rfl`). `minimal_model_common_scale_bound` proves it. It writes $c_4=u^4a$ and $c_6=u^6b$ ([line 48](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L48)). [`exists_scaled_short_model_change`](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L20-L45) (`w860402`, `P.M15763 15–40`) gives a change of variables $C$ over $\mathbb Q$ that takes $W$ to the integral equation $[0,0,0,-27a,-54b]$. Its scale is $u/6$, which is nonzero because $u>0$ ([line 24](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L24)). By [`short_model_discriminant`](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L15-L18) (`w765021`, `P.M15763 10–13`) the discriminant of that equation is $1259712(a^3-b^2)$. Global minimality, applied to $C$ and that equation, gives $|\Delta|\le|1259712(a^3-b^2)|$ ([lines 50–51](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L50-L51)). Mathlib's `WeierstrassCurve.c_relation`, $1728\Delta=c_4^3-c_6^2$, gives $1728\Delta=u^{12}(a^3-b^2)$ ([lines 52–53](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L52-L53)). As arithmetic, $1259712\cdot1728=2176782336=6^{12}$, so $u^{12}\cdot1259712(a^3-b^2)=6^{12}\Delta$ ([lines 54–55](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L54-L55)). This is the discriminant $(6/u)^{12}\Delta$ of step 1. Multiplying the minimality inequality by $u^{12}\ge0$ gives $u^{12}|\Delta|\le6^{12}|\Delta|$ ([lines 56–62](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L56-L62)). Since $\Delta\ne0$, $|\Delta|>0$ and $u^{12}\le6^{12}$ ([line 63](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L63)). As $u\ge0$ and $6\ge0$, this gives $u\le6$ ([lines 64–66](../Edition/P/Consequences/M/MinimalModelCommonScale.lean#L64-L66)).

**From the primitive pair back to $W$.** [`RadicalPowerImpliesInvariantPower`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L164-L165) (`w147991`, `P.M44073 158–159`) states that for $0<\epsilon<1/5$ and $1\le K$, `MinimalModelCommonScaleBound` and [`PrimitiveRadicalPowerBound`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L144-L147) at $\epsilon,K$ (`w168928`, `P.M44073 138–141`) imply [`ExplicitInvariantPowerBound`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L159-L162) at $\epsilon,K$ (`w716492`, `P.M44073 153–156`). Write $M=\max(|x|^3,y^2,|x^3-y^2|)$. The second hypothesis concerns integers $x,y$ with $x^3\ne y^2$ that satisfy [`IsFourthSixthPrimitive`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L25) (`w102580`, `P.M44073 19`): no prime $p$ has both $p^4\mid x$ and $p^6\mid y$. For them it gives $M^{(1-5\epsilon)/6}\le K\,Q(x,x^3-y^2)^{1+\epsilon}$. The conclusion concerns $W$ over $\mathbb Z$ with $\Delta\ne0$ that satisfies `ImportedIsGloballyMinimal`. For it, $\max(|c_4|^3,c_6^2,1728|\Delta|)\le6^{12}\big(K(36\,T_W)^{1+\epsilon}\big)^{6/(1-5\epsilon)}$. `invariant_power_of_radical_power` proves it in four steps.

1. Call $v$ admissible if $v>0$, $v^4\mid c_4$ and $v^6\mid c_6$. The proof takes for $u$ the largest admissible $v\le6$, with `Nat.findGreatest` ([lines 57–59](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L57-L59)); $v=1$ is admissible (line 58). So $u$ is admissible and $u\le6$ (lines 59 and 62): $u>0$, and $c_4=u^4x$, $c_6=u^6y$ for integers $x,y$ (lines 63–64). By the scale bound every admissible $v$ satisfies $v\le6$, hence $v\le u$ ([lines 60–61](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L60-L61)).
2. The relation $1728\Delta=c_4^3-c_6^2$ gives $1728\Delta=u^{12}(x^3-y^2)$ (lines 65–66). As $\Delta\ne0$, $x^3\ne y^2$ (lines 67–71). Suppose a prime $p$ has $p^4\mid x$ and $p^6\mid y$. Then $pu$ is admissible, so $pu\le u$ by step 1. This is impossible since $p\ge2$ and $u>0$ ([lines 72–77](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L72-L77)). So $x,y$ satisfy `IsFourthSixthPrimitive`.
3. $Q(x,x^3-y^2)\le Q(c_4,1728\Delta)\le Q(c_4,1728)\,Q(c_4,\Delta)\le36\,T_W$ ([lines 79–84](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L79-L84)), using three lemmas in this order.
   * [`weighted_radical_mono_of_dvd`](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L11-L29) (`w910824`, `P.M63382 6–24`): if $x\mid x'$, $k\mid k'$ and $k'\ne0$, then $Q(x,k)\le Q(x',k')$. At a prime $p$ of $k$ the factor is $p$ or $p^2$, and replacing $x$ by $x'$ can only change $p$ into $p^2$, because $p\mid x$ implies $p\mid x'$ (lines 14–21). Since $k'\ne0$, the primes of $k$ are among those of $k'$, and every factor is at least 1 (lines 22–29). Here $c_4=x\,u^4$, $1728\Delta=(x^3-y^2)\,u^{12}$ and $1728\Delta\ne0$ (lines 81–82).
   * [`weighted_radical_mul_le`](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L31-L41) (`w267067`, `P.M63382 26–36`): for $a\ne0$ and $b\ne0$, $Q(x,ab)\le Q(x,a)\,Q(x,b)$. The right side is the left side times the product of the factors at the primes dividing both $a$ and $b$, which is positive. Here $a=1728$ and $b=\Delta$.
   * [`weighted_radical_1728_le`](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L43-L52) (`w399264`, `P.M63382 38–47`): $Q(x,1728)\le36$. The primes of $1728=2^6\cdot3^3$ are 2 and 3, and the two factors are at most $2^2$ and $3^2$, so their product is at most 36.
4. The sizes scale by $u^{12}$: $\max(|c_4|^3,c_6^2,1728|\Delta|)=u^{12}M$ ([lines 85–94](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L85-L94)). Step 3 gives $K\,Q(x,x^3-y^2)^{1+\epsilon}\le K(36\,T_W)^{1+\epsilon}$, since $1+\epsilon\ge0$ and $K\ge0$ ([lines 101–104](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L101-L104)). With the bound for primitive pairs at $x,y$ (line 95), $M^{(1-5\epsilon)/6}\le K(36\,T_W)^{1+\epsilon}$ (line 109). Since $M\ge0$ (lines 98–99) and $(1-5\epsilon)/6>0$ (line 100), raising both sides to the power $6/(1-5\epsilon)$ gives $M\le\big(K(36\,T_W)^{1+\epsilon}\big)^{6/(1-5\epsilon)}$ ([lines 105–110](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L105-L110)). Finally $u\le6$ gives $u^{12}\le6^{12}$, and, as $M\ge0$, multiplying the two inequalities gives the conclusion ([lines 111–113](../Edition/P/Consequences/W/WeightedRadicalToInvariantPower.lean#L111-L113)).

In `WeightedRadicalToInvariantPower.lean`, after introducing them at line 55, the proof reads the scale bound and global minimality only at line 61, where global minimality is passed to the scale bound. The bound $u\le6$ used at line 112 comes from the search range at line 62. Line 74 applies the maximality of step 1 to $pu$, which can exceed 6; line 61 is what covers such values. The conclusion still depends on `minimal_model_common_scale_bound`, which [line 23](../Edition/P/Consequences/I/InvariantSizeRootAndConductorBounds.lean#L23) of `InvariantSizeRootAndConductorBounds.lean` (`P.M75345 18`) passes as the scale bound.

**An example with $u=2$.** This example is the guide's own, not the source's. Take $y^2=x^3-x$, with coefficients $[0,0,0,-1,0]$. Then $b_2=b_6=0$ and $b_4=-2$, so $c_4=b_2^2-24b_4=48=2^4\cdot3$ and $c_6=-b_2^3+36b_2b_4-216b_6=0$. In $\Delta=-b_2^2b_8-8b_4^3-27b_6^2+9b_2b_4b_6$ only $-8b_4^3$ remains, so $\Delta=64=2^6$. We can check global minimality as in the examples of the previous section. The new discriminant is $64\,b^{12}/a^{12}$. Integrality forces $a^{12}\mid2^6$, hence $|a|=1$, so its absolute value cannot decrease. For every $v$, $v^6$ divides $c_6=0$. Among $1,\dots,6$, only $v=1$ and $v=2$ have $v^4\mid48$, as $3^4=81$, $4^4=256$, $5^4=625$ and $6^4=1296$ exceed 48. So $u=2$, $x=3$ and $y=0$. No prime $p$ has $p^4\mid3$, so the pair is primitive. Then $x^3-y^2=27$ and $u^{12}\cdot27=4096\cdot27=110592=1728\cdot64$. The equation $[0,0,0,-81,0]$ has discriminant $1259712\cdot27=34012224=3^{12}\cdot64=(6/2)^{12}\Delta$. Since $3\mid x$, $Q(x,27)=3^2=9$. Since $2\mid c_4$, $T_W=Q(48,64)=2^2=4$. Here $Q(x,x^3-y^2)=9$ exceeds $T_W=4$, because 3 divides $x^3-y^2$ but not $\Delta$. It is at most $36\cdot4=144$, as in step 3. Finally $|c_4|^3=48^3=110592=1728|\Delta|$ and $c_6^2=0$, so $\max(|c_4|^3,c_6^2,1728|\Delta|)=110592=2^{12}\cdot27=u^{12}M$ with $M=27$.

The exponent of $N$ after expansion is $6(1+\epsilon)/(1-5\epsilon)=6+36/(n+1)$. The rational parameter has a different scaling from the field parameter.

`Statements.SzpiroConjectureProvedB 29–68` proves equality of the two sets of candidate exponents by matching each Kodaira symbol in both directions, including separate zero and successor cases of $\mathrm I_n^*$. `Statements.SzpiroConjectureProvedB 70–78` takes the first projection of `w066376` **after** supplying the curve and bound arguments. The other projections are used in [the sharp version](SzpiroConjectureSharp.md).

## Reading the originals

With parts 6, 7 and 10 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) in the current directory, use the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to compare the two appearances of $5/6$.

```sh
python3 scripts/inventory.py --read . project-05 P.M14037 | cat -n | sed -n '516,538p'
python3 scripts/inventory.py --read . project-10 P.M72165 | cat -n | sed -n '213,268p'
```
