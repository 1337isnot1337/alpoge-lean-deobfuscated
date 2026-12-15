import RationalAbc.UniformTransfer.ExtendedSystem

/-!
# From factor values back to factor polynomials

`PointwiseTransfer` states: assume the cardinalities are at most k,
0 < n ≤ k and s ≤ k. Then the preliminary bound for the extended system
at size 1000 k⁸, with thresholds J₀ and Q, implies prime selection for
the original system at size k. The minimum height becomes
max(J₀, (10⁴ k⁸ (Q + 1))²) and the coefficient bound becomes Q + 1.
Inside the proof the preliminary bound is applied at height 4kJ.

`pointwise_transfer` argues as follows. Given the original data at height
J, apply the extended bound at height 4kJ to the factor values. This
gives an auxiliary prime q. The extended point satisfies the hypotheses
at q, so we obtain a prime p avoiding q, M and every factor value, since
p does not divide q times the extended modulus. Every z' with
q^(e_l) z'_l ≡ y_l modulo p^n, where y is the extended point, passes the
extended vanishing test. This implies the original test at z.

Four estimates are used: `ExtendedInputBounds`,
`ExtendedPointAdmissible`, `ExtendedRelationsVanish` and
`VanishingTransfer`. The first bounds the extended weights, factor values
and modulus. The second bounds the exponents of q at each extended
coordinate. The third bounds the extended relations and shows they vanish
at the rational point. The last transfers vanishing back through the
filtration. This file assumes them, and pointwise_transfer_holds in the
assembly supplies all four.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M21381 · lines 289–293
-- The factor slot of an active factor stores its value.
theorem extendedPoint_factorSlot {ι φ : Type} {n s k q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    extendedPoint n k q J z u (factorSlot s j f) = eval z (u j f) := by
  simp only [factorSlot, hj, ↓reduceDIte]
  rfl

-- Project 11 · P.M14996 · lines 100–114
-- Assume the cardinalities are at most k, 0 < n ≤ k, s ≤ k, 0 < J, the
-- selection input at height J, M ≠ 0 and h(M) ≤ kJ. Under these hypotheses,
-- the extended weights lie in [0, 1/4], and the factor values satisfy the
-- hypotheses of the extended bound at height 4kJ with modulus M times the
-- product of the factor values.
def ExtendedInputBounds : Prop :=
  ∀ {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ},
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∀ {Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
      {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {M : ℤ}, 0 < J →
    SelectionInput s k Q J z ρ u g τ γ → M ≠ 0 → integerLogHeight M ≤ k * J →
    (∀ l, 0 ≤ extendedWeights (s := s) n k τ u l ∧ extendedWeights (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ extendedSize k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ extendedModulus s z u M ∧ integerLogHeight (eval z (u j f)) ≤ (heightScale k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ extendedThreshold k γ j ∧
      extendedThreshold k γ j + 1 / (extendedSize k : ℝ) ≤
        ∑ f, g j f * (integerLogHeight (eval z (u j f)) / (heightScale k * J))) ∧
    extendedModulus s z u M ≠ 0 ∧
      integerLogHeight (extendedModulus s z u M) ≤ (extendedSize k : ℝ) * (heightScale k * J)

-- Project 11 · P.M65297 · lines 307–315
-- Assume the selection input with coefficient bound Q₀ at height J, the
-- cardinalities at most k, 0 < n ≤ k and s ≤ k. Let J ≥ (10⁴ k⁸ (Q + 1))²,
-- Q + 1 ≤ Q₀ and q a prime with q ≤ 2 (4kJ)^10.
-- For each extended coordinate l, e_l log q ≤ w_l · 4kJ and
-- Q (h(y_l) - e_l log q) ≤ 4kJ, where h is the logarithmic height.
def ExtendedPointAdmissible : Prop :=
  ∀ {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ},
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∀ {Q₀ Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
      {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ},
    (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J → Q + 1 ≤ Q₀ →
    SelectionInput s k Q₀ J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (heightScale k * J) ^ 10 →
    ∀ l : ExtendedVariables ι φ s,
      extendedExponents n k q J τ z u l * Real.log q ≤ extendedWeights n k τ u l * (heightScale k * J) ∧
      Q * (integerLogHeight (extendedPoint n k q J z u l) - extendedExponents n k q J τ z u l * Real.log q) ≤
        heightScale k * J

-- Project 11 · P.M21381 · lines 272–280
-- Under the same hypotheses, the extended relations obey the extended
-- polynomial bounds and vanish at the rational point y / q^e.
def ExtendedRelationsVanish : Prop :=
  ∀ {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ},
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∀ {Q₀ Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
      {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ},
    (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J → Q + 1 ≤ Q₀ →
    SelectionInput s k Q₀ J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (heightScale k * J) ^ 10 →
    ∀ i : ExtendedRelations κ φ s,
      PolynomialBound (extendedSize k) Q (heightScale k * J) (extendedRelations n k τ ρ u i) ∧
      aeval (fun l => (extendedPoint n k q J z u l : ℚ) / (q : ℚ) ^ extendedExponents n k q J τ z u l)
        (extendedRelations n k τ ρ u i) = 0

-- Project 11 · P.M20350 · lines 27–36
-- Assume the cardinalities at most k, 0 < n ≤ k, s ≤ k, 0 < J and the
-- selection input at height J.
-- If every z' with q^(e_l) z'_l ≡ y_l modulo p^n passes the extended
-- vanishing test, where y is the extended point and p does not divide q,
-- then z passes the original test.
def VanishingTransfer : Prop :=
  ∀ {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ},
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∀ {Q₀ : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
      {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ}, 0 < J →
    SelectionInput s k Q₀ J z ρ u g τ γ →
    ∀ (p : ℕ) (hp : Fact p.Prime), ¬ (p : ℤ) ∣ q →
    (∀ z', CompatibleRepresentative q ((p : ℤ) ^ n) (extendedPoint n k q J z u) (extendedExponents n k q J τ z u) z' →
      WeightedPoint.terminalVanishing (ExtendedVariables ι φ s) (ExtendedRelations κ φ s) φ n s (extendedSize k)
        z' (extendedRelations n k τ ρ u) (fun j f => X (factorSlot s j f)) g (extendedWeights n k τ u)
        (extendedThreshold k γ) p hp) →
    WeightedPoint.terminalVanishing ι κ φ n s k z ρ u g τ γ p hp

-- Project 11 · P.M00169 · lines 23–49
theorem pointwise_transfer (bounds : ExtendedInputBounds) (admissible : ExtendedPointAdmissible)
    (relations : ExtendedRelationsVanish) (transfer : VanishingTransfer) : PointwiseTransfer := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hF J z ρ u g τ γ M hJ hz hρ hu hM hMHeight
  have hk : 1 ≤ k := by omega
  have hkSize : k < extendedSize k := by
    unfold extendedSize
    nlinarith [Nat.le_self_pow (by norm_num : 8 ≠ 0) k]
  have hC : SelectionInput s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans hJ
  have hJpos : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have hJ₀ : (J₀ : ℝ) ≤ heightScale k * J := by
    have h : (1 : ℝ) ≤ heightScale k := by unfold heightScale; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans hJ).trans (le_mul_of_one_le_left hJpos.le h)
  obtain ⟨hτ', hFactors, hM', hMHeight'⟩ := bounds hι hκ hφ hn hnk hs hJpos hC hM hMHeight
  obtain ⟨q, hq, hqM, hqJ, select⟩ := hF (heightScale k * J) (factorSlot s)
    (fun j f => eval z (u j f)) g (extendedWeights n k τ u) (extendedThreshold k γ)
    (extendedModulus s z u M) hJ₀ hτ' hFactors hM' hMHeight'
  obtain ⟨p, hp, hpqM, hkp, hVanish⟩ := select (extendedPoint n k q J z u)
    (extendedExponents n k q J τ z u) (extendedRelations n k τ ρ u)
    (fun l => admissible hι hκ hφ hn hnk hs hJ' le_rfl hC hq hqJ l)
    (fun i => relations hι hκ hφ hn hnk hs hJ' le_rfl hC hq hqJ i)
    (fun j hj f => extendedPoint_factorSlot z u hj f)
  refine ⟨p, hp, fun hd => hpqM (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    hkSize.trans hkp, ?_⟩
  exact transfer hι hκ hφ hn hnk hs hJpos hC p hp (fun h => hpqM (dvd_mul_of_dvd_left h _)) hVanish

end RationalAbcReading.UniformTransfer
