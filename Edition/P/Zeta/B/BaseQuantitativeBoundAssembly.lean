/- Reading edition
Combines band approximant existence with a transfer bound to prove existence of scaling
parameters N, eq, and eq1 satisfying the base quantitative estimate across polynomial
ranges of n and η.
-/

module
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BaseHeightEstimateFromTransfer
public import P.Zeta.B.BaseParameterChoice
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.DefectVanishesOn

open Classical

theorem exists_base_quantitative_bound (hH : ZeroEstimates.BandApproximantExists) (hT : BlockIndex3.MainApproximation) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ epsilon3 : ℝ, 0 < epsilon3 ∧ ∀ constA : ℝ,
    ∃ C C' : ℝ, constA ≤ C ∧ 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (constA + 2 * epsilon3) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h U : ℝ), ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (BlockApproximationData w sc h η β n (Fin ⌈((n : ℝ) ^ (-epsilon3))⁻¹ ^ 2⌉₊ × Fin N) (2 ^ eq) (2 ^ eq₁)
        (indexedBandWeight η n) ⌊Real.log ((n : ℝ) ^ (-epsilon3)) / η⌋
        (C' * h * Fintype.card (BlockSlotIndex ⌈((n : ℝ) ^ (-epsilon3))⁻¹ ^ 2⌉₊ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (BlockSlotIndex ⌈((n : ℝ) ^ (-epsilon3))⁻¹ ^ 2⌉₊ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (BlockSlotIndex ⌈((n : ℝ) ^ (-epsilon3))⁻¹ ^ 2⌉₊ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨ceThreshold, hW⟩ := exists_uniform_approximation_parameters hH hT
  refine ⟨max ceThreshold 20, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨epsilon3, hEpsBound, hW⟩ := hW ce (le_trans (le_max_left _ _) hce) C₀ β hC₀ hβ hβ'
  refine ⟨epsilon3, hEpsBound, fun constA => ?_⟩
  obtain ⟨C, hCSpec, hCBound2, hChoiceSpec3⟩ := choice epsilon3 hEpsBound constA
  obtain ⟨C', hC', hW⟩ := hW hCSpec
  refine ⟨C, C', hCBound2, hC', fun ϑ A hACond => ?_⟩
  obtain ⟨h₀, hh₀, C₁, K, c₀, hW⟩ := hW ϑ A hACond
  refine ⟨h₀, hh₀, fun a => ?_⟩
  obtain ⟨a', c, -, hChoiceSpec3⟩ := hChoiceSpec3 ϑ h₀ a hACond hh₀ C₁ K c₀
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hChoiceSpec3⟩ := hChoiceSpec3 ce (le_trans (le_max_right _ _) hce) B
  obtain ⟨x₁, hW⟩ := hW B
  refine ⟨max x₀ x₁, fun x hx η hη₁ hη₂ n hn₁ hn₂ => ?_⟩
  obtain ⟨N, eq, eq₁, hN₁, haAux, heq, hNAux, hNCond, hChoiceSpec3⟩ :=
    hChoiceSpec3 x (le_trans (le_max_left _ _) hx) η hη₁ hη₂ n hn₁ hn₂
  refine ⟨N, eq, eq₁, hN₁, haAux, heq, hNAux, hNCond, fun w sc h U hS hn₃ hn₄ hU₁ hU₂ => ?_⟩
  obtain ⟨Θ, kl, kTwo, kAux, R, W, hSt, hThetaAux, hR, hNLeReal, hq₁, hq, hQAux, hWBound, hY, hK₁, hK₂⟩ :=
    hChoiceSpec3 sc h hS hn₃ hn₄
  exact hW x w sc h η _ Θ U n _ kl kTwo kAux R W N (2 ^ eq) (2 ^ eq₁) (le_trans (le_max_right _ _) hx) hSt rfl
    hn₁ hn₂ hn₃ hn₄ hη₂ hThetaAux hR hNLeReal hq₁ hq hQAux hWBound hY hU₁ hU₂ hN₁ hK₁ hK₂

end ZetaTheory.Base
