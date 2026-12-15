# Why do the inverse gamma factors introduce no zeros on the right?

Original mathematics: Levent Alpöge, Anonymous and Claude.

Let $K$ be a number field with $r_1$ real places and $r_2$ complex
places, and let $s\in\mathbb C$. To remove the discriminant power and
archimedean factors from the completed Dedekind zeta function, multiply by

$$
A_K(s)=|\operatorname{disc} K|^{-s/2}
       \bigl(\Gamma_{\mathbb R}(s)^{-1}\bigr)^{r_1}
       \bigl(\Gamma_{\mathbb C}(s)^{-1}\bigr)^{r_2}.
$$

The discriminant is nonzero, so its fixed-base power is entire. The
reciprocals of both gamma factors are entire, even at their gamma poles.

At zero both reciprocal gamma factors vanish. Since
$r_1+2r_2=[K:\mathbb Q]>0$, at least one exponent is positive, so
$A_K(0)=0$. Lean assigns the value zero to gamma at its poles and
to the inverse of zero. The pointwise reciprocals thus agree at zero
with their entire extensions. On $\Re s>0$, the real
gamma factor is nonzero. The complex factor is the product of the
real factors at $s$ and $s+1$, both in that half-plane, so all three
factors in $A_K$ are nonzero.

The [next proof step](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M33739.lean#L66-L128)
assumes an entire, symmetric $\xi_K$ whose formula on $\Re s>1$ also
contains the factor $s(s-1)$. Thus $H=\xi_K A_K$ agrees there with
$s(s-1)\zeta_K(s)$. Since $H$ is entire and $H(0)=0$, the quotient
$H(s)/s$ extends through zero.

In the strip $0<\Re s<1/2$, the nonvanishing of $A_K(s)$ lets the proof
pass a putative zero back to $\xi_K$. The symmetry then reflects it to
$1-s$, where $\Re(1-s)>1/2$. This chapter supplies the facts about $A_K$.
The functional equation and the zero-free region remain separate inputs.

| Archive: project-zeros P.M33739 | Teaching declaration |
| --- | --- |
| 19–21, `w315215` | `absoluteDiscriminantNonzero` |
| 23–25, `w470266` | `inverseArchimedeanFactor` |
| 27–35, `w989352` | `inverseArchimedeanFactorEntire` |
| 37–47, `w180505` | `inverseArchimedeanFactorAtOrigin` |
| 49–52, `w688789` | `complexGammaFactorNonzero` |
| 54–60, `w271190` | `inverseArchimedeanFactorNonzero` |

[Archive passage](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M33739.lean#L19-L60);
[reversible Edition](../../Edition/P/Zeta/I/InverseGammaFactorProperties.lean).
The checker compares the definition's value and all five exact theorem
types, checks standard axioms and requires the new proof steps without
using any of the original factor declarations. Only the checker imports
the reversible reading.

```sh
lake env python3 scripts/check_examples.py Notes/DedekindArchimedeanRemoval --plan
lake env python3 scripts/check_examples.py Notes/DedekindArchimedeanRemoval
```
