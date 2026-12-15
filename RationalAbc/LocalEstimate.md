# Why one height works for all the local scales

The local estimate in project 11, P.M67108 lines 54–61, asks us to choose a pair of positive numbers **before** seeing the prime or the scale. Write $F$ for [the explicit height](Height.lean) at $c,n,E$. The pair $s=(A_0,\varepsilon)$ has to satisfy

$$
A_0\le F,\qquad \varepsilon\le 1,\qquad N_0=\varepsilon/A_0\le 1,\qquad 1\le F N_0.
$$

The [standalone choice](LocalEstimate/Choice.lean) also gives bounds for every subsequent scale. The rest of the local estimate, including the construction at the selected prime, is still needed for uniform prime selection.

## Count the coordinates

There are at most $c$ slots. A slot of depth $d_l$ contributes one coordinate for each $0\le j<d_l$. Since the slots are nonempty and $1\le d_l\le n$, the number $b=\sum_l d_l$ lies between $1$ and $cn$.

Set $a=2\lfloor\sqrt{\lfloor\log_2(6cn)\rfloor+1}\rfloor+3$ and $e=1/E$ with $E\ge 4$. The square $(a-1)^2/4$ is large enough to give $6b\le\exp((a-1)^2/4)$. The [height proof](LocalEstimate/Height.lean) uses this tail estimate along with two separate bounds on $F$.

## The product over the digit levels

The [mass lower bound](LocalEstimate/Parameters.lean) is half a product. For a coordinate at level $j$ its factor is

$$
\exp\left(-\frac{(na)^2}{2(j+1)}\right)
\frac{1}{8(j+1)}\left(\frac{(e/(2b))^2}{na}\right)^2.
$$

* **Exponential part.** In slot $l$, the sum of $1/(j+1)$ is the harmonic number $H_{d_l}$, at most $\lfloor\log_2 n\rfloor+2$. Summing over slots gives a product of exponentials at least $\exp(-X/2)\ge 2^{-X}$, with $X=c(\lfloor\log_2 n\rfloor+2)n^2a^2$.
* **Remaining part.** Its reciprocal is $128b^4E^4n^2a^2(j+1)$. Use $b\le cn$ and $j+1\le n$ to bound this by $Q=128n^3a^2(cn)^4E^4$. There are at most $cn$ factors, so their product is at least $Q^{-cn}$.

Thus the product with its factor of $1/2$ is at least $2^{-X}Q^{-cn}/2$. Multiplying by the actual height $F=4\cdot 2^X Q^{cn}$ gives at least $2$. The [Gaussian box estimate](LocalEstimate/Gaussian.md) uses this product in P.M57609 lines 44–50.

## The scale and the prime

Keeping just one factor of $Q$ in the height also gives $320 b^3naE^2\le F$. Now take $A_0=na$ and $\varepsilon=e/(2b)$. In particular, $1/N_0=2bnaE\le F$, which is the fourth inequality above.

For $k\ge 1$ and $\sigma\ge(k+1)F^2$, we have $\sigma\ge F$. This supplies the lower bound $320b^3na/e^2\le\sigma$ in the [scale conditions](LocalEstimate/Parameters.lean). The scaled box has

$$
A=A_0\sigma,\qquad N=N_0\sigma,\qquad \Delta=\varepsilon N,\qquad R=\sigma^2.
$$

The [eight scale inequalities](LocalEstimate/Scale.lean) include $80b\le\Delta$, $8\Delta\le N$ and $b(R+\Delta+2)<\sigma^3$. The last inequality stays strict when $\sigma^3\le p$. This explains why the construction can use the same $s$ for every such $p$.

[See the two inputs at their original types](../Integration/LocalParameters.lean) and [where the local estimate uses them](../Integration/LocalEstimate.lean). The source passages are P.M50915 lines 5–53, P.M84465 lines 9–203 and the numerical part of P.M77216 lines 86–179.
