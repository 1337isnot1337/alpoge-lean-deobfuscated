# Packing prime products by total log weight

Can five primes supply two disjoint blocks, each with product between
$30/11$ and $30$? In $S=\{2,3,5,7,11\}$ the blocks $\{2,11\}$ and
$\{3,7\}$ give products 22 and 21, with 5 left over.

Set $T=\log 30$ and $L=\log 11$. The source theorem asks for at least
$2(2T+1)\approx 15.60$ primes. There is a simpler sufficient test here.
The product of all five primes is $2310\ge 30^2$, so their total log
weight covers both targets. In [Check.lean](Check.lean), `fivePrimes`
checks both tests exactly and `twoBlocks` proves existence for this input.

## Why the test works

[Proof.lean](Proof.lean) starts with real weights $f(a)\le L$ and
nonnegative targets $T_i$ and cap $L$. Assume

$$\sum_i T_i \le \sum_{a\in S} f(a).$$

1. **Choose one block.** Among subsets of weight at most $T_0$, take
   one of largest cardinality. If its weight were below $T_0-L$, any unused
   element could be added. If none remain, the budget already gives weight
   at least $T_0$. This proves `oneBlock`.
2. **Remove it.** We spent at most $T_0$, so the remaining weight covers
   every remaining target together. Repeat on the complement. This gives
   pairwise disjoint blocks with weights in $[T_i-L,T_i]$ (`pack`).
   The argument even allows negative individual weights.
3. **Take logs.** For primes with $\log p\le L$, use $f(p)=\log p$
   and $T_i=T$. Then $mT\le\sum_{p\in S}\log p$ suffices for $m$ blocks
   whose products have logarithms in $[T-L,T]$ (`primeBlocks`). Empty
   blocks are possible when $T\le L$.

The source first reserves $\lceil 2T\rceil$ primes per block. To recover
its theorem directly, use $\log p\ge 1/2$ to see that
$\sum_{p\in S}\log p\ge |S|/2\ge m(2T+1)/2\ge mT$.
In the [prime window application](../../Edition/P/Auxiliary/P/PrimeWindowFilterAndProductPacking.lean#L251-L278)
the target is $wJ_i$. When $J_i\ge 1$ and the prime count is sufficient,
dividing the bounds by $J_i$ gives an error of at most
$L_i/J_i$, which explains why a single prime's log weight matters.

## Source and checks

[Alpöge, Anonymous and Claude](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 11, `P.M58324`, namespace `w357961.w075803.w992336`.
The line numbers below refer to the restored source.

| Original | Reading edition | Here |
| --- | --- | --- |
| `w380607` lines 11–13 | [half_le_log_prime](../../Edition/P/Auxiliary/D/DisjointPrimeBlocksWithBoundedLog.lean#L16-L18) | Derived inline in `fromCount` |
| `w926859` lines 45–54 | [exists_subset_sum_between](../../Edition/P/Auxiliary/D/DisjointPrimeBlocksWithBoundedLog.lean#L50-L59) | `oneBlock` by maximality |
| `w590250` lines 70–88 | [exists_disjoint_prime_blocks](../../Edition/P/Auxiliary/D/DisjointPrimeBlocksWithBoundedLog.lean#L75-L94) | `fromCount` via `primeBlocks` |

The proof imports only Mathlib. The check compares the type of `oneBlock`
by reflexivity and proves `fromCount` at the edition theorem's exact type.
It checks direct proof dependencies and limits axioms to `propext`,
`Classical.choice` and `Quot.sound`.

```sh
python3 scripts/edition.py --restore project-11 P.M58324
lake env python3 scripts/check_examples.py Notes/PrimeBlocks
```
