/- Reading edition
Q.M77866 (project-zilber-pink) · Uniform weighted degree bound for an auxiliary polynomial vanishing at the origin after admissible transforms

Conventions from Q.M32042: `WeightedDegeneration w N` (`w821299`) is weighted degree `≤ N`;
`WeightedOrderAtLeast w s` (`w423888`) is weighted order `≥ s`; `IsSplitGadget rk τ` (`w279396`)
is a unitriangular k-algebra endomorphism (`τ (X v) - X v ∈ supported k {u | rk u < rk v}`);
`IsEigen w rk T` (`w633124`) requires `0 < w v`, injective `rk`, `(T i P).coeff 0 = P`,
`Finsupp.weight w c + a = w v` on `((T i (X v)).coeff a).support`, rank-nonincreasing
`(T i (X v)).coeff a`, and nonzero `(T i F).coeff 1` for some `i` on every irreducible `F`; `CompatibleOppositePairs T τ` (`w469112`) means
`τ ((T i P).coeff a) = (T i (τ P)).coeff a` for all `i, P, a`.

Theorem `WittAuxiliary.exists_uniform_vanishing_polynomial` (`w137133`, source lines 13–52): for
any `l M : ℕ` (either may be 0), there exists `D : ℕ` (depending only on `l` and `M`) such that
for all `{σ α k : Type}` with `[Field k] [Infinite k]`, all `w rk : σ → ℕ`, all `T` with
`IsEigen w rk T`, and all `P : MvPolynomial σ k`, `N s : ℕ` with `P ≠ 0`,
`P ∈ supported k {v | rk v < l}`, `WeightedDegeneration w N P`, `0 < s` and `N ≤ M * s` (N may
be 0), there exists `H : MvPolynomial σ k` with `H ≠ 0`, `WeightedDegeneration w D H`, and
`constantCoeff (τ H) = 0` for every `τ` satisfying `IsSplitGadget rk τ`,
`CompatibleOppositePairs T τ` and `WeightedOrderAtLeast w s (τ P)`.

Proof by induction on `l`, generalizing `M` (lines 18–52):
· `l = 0` (19–28): take `D = 0`, `H = 1`. Support in `∅` gives `P = C c` with `c ≠ 0`, so
  `τ P = C c` has `0` in its support, contradicting `WeightedOrderAtLeast w s (τ P)` and `0 < s`.
· `l + 1` (29–52): obtain `D₁` from the induction hypothesis at `(l, 8 * (2 * M + 1) ^ 2)` and
  set `D = 2 * M + D₁` (30–31).
  1. `split` (Q.M28478, 33) writes `P = U * P₁` with `H₀ ≠ 0`, `WeightedDegeneration w (2 * M) H₀`,
     `U ∣ H₀ ^ r` and `2 * a < s` whenever `Irreducible F` and `F ^ a ∣ P₁` (so `P₁ ≠ 0`, degree
     `≤ N`, rank `< l + 1`, lines 34–36).
  2. `exists_rel_prime_companion` (Q.M28248, 37–38) with `t = (s - 1) / 2` (so `t = 0` when
     `s = 1`, and `2 * a < s → a ≤ t`) gives `Q` relatively prime to `P₁`, degree `≤ N`, rank
     `< l + 1`, such that for every `τ` with `CompatibleOppositePairs T τ` and every `s₀ : ℕ`,
     `WeightedOrderAtLeast w s₀ (τ P₁)` implies `WeightedOrderAtLeast w (s₀ - t) (τ Q)` (applied
     below at `s₀ = s`).
  3. Put `s₁ = s - (s - 1) / 2`; then `N ≤ 2 * M * s₁` (39–40), and with `0 < s₁` discharged
     inline by `omega`, `elim` (Q.M54146, 41–42) yields `R ≠ 0` of rank `< l`, weighted degree
     `≤ N'`, and `0 < s'` with `N' ≤ 8 * (2 * M + 1) ^ 2 * s'`, with
     `WeightedOrderAtLeast w s' (τ R)` whenever `τ` satisfies `IsSplitGadget rk τ` and both
     `τ P₁` and `τ Q` have weighted order `≥ s₁`.
  4. The induction hypothesis gives `H₁ ≠ 0` of weighted degree `≤ D₁` for `(R, N', s')` (43);
     set `H = H₀ * H₁` (44).
  5. For every `τ` satisfying both `IsSplitGadget rk τ` and `CompatibleOppositePairs T τ` with
     `WeightedOrderAtLeast w s (τ P)` (45–52): if
     `constantCoeff (τ H₀) = 0` we are done; else `U ∣ H₀ ^ r` forces `constantCoeff (τ U) ≠ 0`,
     `WeightedOrderAtLeast.of_const_mul_error` (Q.M18194) transfers order `≥ s` to `τ P₁`, hence
     `≥ s₁` to `τ P₁` and `τ Q`, hence `≥ s'` to `τ R`, forcing `constantCoeff (τ H₁) = 0`.

Imported by P.M56307 (which reuses `split`, `exists_rel_prime_companion` and `elim` with an
explicit `recursiveBound l M`) and Q.M62093.
-/

module
public import Q.SpecialSubvarieties.M.MultiplicitySplittingByWeightedDegree
public import Q.SpecialSubvarieties.T.TiltedFiltrationAndCoprimeCompanion
public import Q.SpecialSubvarieties.E.EliminationStepViaResultants

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

theorem exists_uniform_vanishing_polynomial (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, IsEigen w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → WeightedDegeneration w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ WeightedDegeneration w D H ∧
        ∀ τ, IsSplitGadget rk τ → CompatibleOppositePairs T τ → WeightedOrderAtLeast w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact WeightedDegeneration.C 0 1, fun τ _ _ hPOrder => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at hPOrder
    have := hPOrder 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, hD1Spec⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, hH0NeZero, hSplitBound2, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : WeightedDegeneration w N P₁ := hN.of_dvd3 hP (dvd_mul_left P₁ U)
    have hl₁ := supported_of_dvd hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := exists_rel_prime_companion (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, hRSupp, hRDeg, hs', hN', hROrder⟩ :=
      elim hT.weight_pos2 hT.rank_injective hP₁ hPQ hl₁ hQl hN₁ hQN (by omega) hM'
    obtain ⟨H₁, hH₁, hDegreeBound14, hH1Vanish⟩ := hD1Spec hT R N' s' hR hRSupp hRDeg hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero hH0NeZero hH₁, hSplitBound2.mul hDegreeBound14, fun τ hτ hc hPOrder => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have hWeightedOrder := WeightedOrderAtLeast.of_const_mul_error (by rwa [map_mul] at hPOrder) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [hH1Vanish τ hτ hc (hROrder τ hτ (hWeightedOrder.mono (Nat.sub_le _ _)) (hQ τ hc s hWeightedOrder)), mul_zero]
end WittAuxiliary
