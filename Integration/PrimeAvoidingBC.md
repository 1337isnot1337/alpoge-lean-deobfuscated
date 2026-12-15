# The contradiction at a prime avoiding bc

Reading note for [issue #3](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/3). Original mathematics: Levent Alpöge, Anonymous and Claude, project 11 ([MIT source and verification](https://math.mit.edu/~drew/alpoge-anon-claude/)). Reading edition: Cinna Davis and GPT Astra. This explanation follows the [reading-edition revision a8689f3](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/commit/a8689f35620b963d8dfdfe690d5b6e4baa2337ce) and the pinned source mirror revision `e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`. It explains existing results, not a new proof of abc. The original declaration is `w403962.w233010.w854193.w378110` ([P.M03901:85–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L85-L92)).

## 1. The implication and its inputs

The standalone interface [LogBoundFromCertificate](../RationalAbc/LargeCase.lean#L50-L54) corresponds to `w466079` ([P.M41697:104–108](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L104-L108)). The original theorem packages three further inputs in `w001040` ([P.M41697:115](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L115)): polynomial bounds `w881079`, point and weights `w177155`, and second-stage membership `w747859`. In [the standalone proof](../RationalAbc/WeightedPoint.lean#L40-L80) these are called `hPoly`, `hPoint`, and `hMember`. The homogeneous certificate `w838412` and prime-selection assertion `v285448` are separate hypotheses of the implication, not conclusions established by the terminal argument.

Fix natural parameters with $j,r>0$, $m\ge1$, $2D\le N$, the degree balance `w551207`, $k\ge(r+2)^3(N+1)+4\kappa+2$, and $B\ge2$. Given the certificate and prime-selection hypotheses, the goal for positive coprime $a,b$ with $a+b=c$ and $B\le\log c$ is

$$ (1-1/j)\log c < \log\operatorname{rad}(abc). $$

Here the divisions in the logarithmic inequality are real. Assume the negation, so the opposite weak inequality holds. First order the triple by $a\le b$. These are precisely the hypotheses of the private theorem `w986210` ([P.M03901:23–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L23-L29)).

## 2. What the coprime triple supplies

From $a+b=c$ and $\gcd(a,b)=1$ we obtain $\gcd(a,c)=\gcd(b,c)=1$. The three positive entries are therefore pairwise coprime. Their factor bases can be combined without introducing common factors between entries; compare the original point construction `w970533` at [P.M53227:43–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M53227.lean#L43-L65). The cutoff gives $\log c\ge2$, hence $c\ge4$ (the proof only needs this weaker integer bound). Positivity and the ordering give $b\le c$ and $b\ge2$, whence $c\le2b\le b^2$. The last bound is used in the second-stage weight inequality, not merely in the final nonvanishing argument ([P.M53227:229–271](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M53227.lean#L229-L271)).

The point hypothesis `w177155` supplies an integer point $z$ with its first two coordinates $a,b$, weights $0\le\tau_l\le1/4$, height bounds $H(z_l)\le\tau_l J$ for $J=4\log c$, vanishing integer relations, and two stages of positive pairwise coprime factor values, bounded exponents and the required weighted inequalities. Here $H(x)=\log\max(1,|x|)$. The definitions of the relations, factors and exponents are at [P.M41697:15–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L15-L32), and the exact point assertion at [P.M41697:96–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L96-L102). The second stage uses the factors $b,c$ with exponent $3\kappa+2$, and the weight target $(2\kappa+1)/2$. The ordered-triple proof obtains this data at [P.M03901:30–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L30-L41).

## 3. Why the prime must avoid bc

Use `v285448` with $n=m+1$, two stages, both thresholds equal to $B$, $J=4\log c$, and the nonzero integer $M=bc$. The size bound implies $r^2+1\le k$ and $k\ge1$; the polynomial-bounds hypothesis supplies the coefficient and degree bounds, since $2B\le J$. Also

$$H(bc)=\log b+\log c\le 2\log c\le kJ.$$

All remaining inputs are the point and stage data above. See [P.M03901:42–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L42-L69) and the original prime-selection predicate [P.M56484:88–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M56484.lean#L88-L101). The output is a prime $p>k$ with $p\nmid bc$ and the assertion that every member of the final (stage 2) submodule evaluates to zero at the integer Witt point. The [standalone selection argument](../RationalAbc/WeightedPoint/Selection.lean) works for any vanishing test `V`. The contradiction uses [the original terminal test](../RationalAbc/WeightedPoint/Vanishing.lean#L57-L65), [compared here](Contradiction.lean#L13-L20) at arbitrary stage counts.

The choice $M=bc$ protects exactly the two factors of the terminal polynomial. No additional exclusion $p\nmid a$ is needed. This is an existence assertion for a prime with both avoidance and vanishing, not an assertion that every prime avoiding $bc$ has the vanishing property.

## 4. The certificate gives membership, not a nonzero evaluation

Write $K=\overline{\mathbb F_p}$, the algebraic closure of the prime field, called `w357961.w080701.w702044 p` ([P.M13756:17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M13756.lean#L17-L19)). Let $X,Y$ denote the first two ordinary variables indexed by `.inl 0` and `.inl 1`. The certificate `w838412` asserts a nonzero homogeneous binary polynomial of degree $\delta\le\kappa$ whose Witt lift has prescribed submodule membership for every prime exceeding $r$ and $\kappa$ ([P.M41697:48–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L48-L50)). Here $p>k$ and the size inequality ensure those prime bounds.

The [standalone proof of second-stage membership](../RationalAbc/Membership.lean) (`w747859`) takes that certificate, the numerical bounds and the admissible weights and places the lift of

$$F(X,Y)=(Y(X+Y))^{2\kappa+1}$$

in the final submodule `w174628 ... 2` ([P.M41697:83–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L83-L85)). The definition of `w174628` is the same `null` construction as in the prime-selection assertion, using the same relations, weights, factors and exponents ([P.M41697:41–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L41-L45)). Consequently applying the vanishing output to this membership gives zero; this is exactly `hK` followed by `hF _ hK` at [P.M03901:70–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L70-L71). We do not infer that the intermediate homogeneous certificate has a nonzero value at the point merely because it is a nonzero polynomial.

## 5. Evaluation and Frobenius

The private evaluation lemma `w636162` ([P.M03901:10–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L10-L21), [readable proof](../RationalAbc/WeightedPoint.lean#L24-L38)) identifies two $K$-algebra homomorphisms by their values on the variables:

$$\operatorname{ev}_{W(z)}(\operatorname{lift}_m(f))=f\big((\bar z_l^{p^m})_l\big).$$

The lift `w199037` sends a variable to the zeroth universal Witt coordinate raised to $p^{\mathrm{dep}(l)-1}$ ([P.M58801:18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M58801.lean#L18)); all depths here are $m+1$. Evaluation `ev` substitutes Witt coefficients ([P.M36453:62–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M36453.lean#L62-L69)); `w695311` evaluates a variable and `w657135` identifies the zeroth coefficient of `w664217 p K z` with the integer cast ([P.M44118:16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M44118.lean#L16), [P.M44118:75–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M44118.lean#L75-L80)). This explains the exponent $p^m$ without treating higher Witt coefficients as ordinary powers. The lemma itself is stated for a field with a prime parameter; characteristic $p$ is needed for the subsequent Frobenius step.

Apply the identity to $F$. Write $A=\bar a$, $U=\bar b$, $C=\bar c$ in $K$, and $q=p^m$. The vanishing becomes

$$ (U^q(A^q+U^q))^{2\kappa+1}=0. $$

But $A+U=C$ and iterated Frobenius in characteristic $p$ gives $A^q+U^q=C^q$. Since $p\nmid bc$, neither $p\mid b$ nor $p\mid c$; the integer casts $U,C$ are nonzero by `CharP.intCast_eq_zero_iff`. Therefore

$$ (U^q C^q)^{2\kappa+1}=(UC)^{q(2\kappa+1)}\ne0, $$

contradicting vanishing. The field argument works in any field of characteristic $p$; the upstream construction uses the algebraic closure. In Lean, `add_pow_char_pow` supplies Frobenius and `pow_ne_zero` and `mul_ne_zero` give the contradiction. See [P.M03901:72–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L72-L83) and [the readable conclusion](../RationalAbc/WeightedPoint.lean#L51-L66).

## 6. Removing the order restriction

The public theorem `w378110` assumes failure of the strict logarithmic bound and splits on `le_total a b`. The first case is the ordered theorem. In the second it exchanges $a,b$; positivity, coprimality and the sum remain valid, and `mul_comm b a` transports the failed radical inequality because $bac=abc$. Thus both orders yield false ([P.M03901:85–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M03901.lean#L85-L92), [reading edition](../RationalAbc/WeightedPoint.lean#L68-L80)). The [standalone reduction](../RationalAbc/WeightedPoint.lean#L82-L86) supplies the polynomial bounds and weighted point. The [two membership stages](../RationalAbc/Membership.lean) supply its last input, [second-stage membership](../RationalAbc/WeightedPoint/Vanishing.lean#L83-L88). The [full conditional theorem](../RationalAbc.lean) requires elimination and uniform prime selection.

## Verification scope

The source-linked explanation was compared with the pinned mirror and reading edition. The PR records the exact revision, commands and results of direct MIT archive verification, inventory checks and repository CI. No Lean file, proof, statement, name, axiom or coverage counter is changed; no Lean compilation or new proof of abc is claimed.
