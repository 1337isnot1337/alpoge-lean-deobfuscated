/- Reading edition
Shows family members are small under norm hypotheses and packages six numeric conditions
which together yield independence of the selected model for the given family.
-/

module

public import P.Zeta.S.SuperadditivityNearSelectedPoint
public import P.Zeta.P.PerturbedDropBoundForUpperRay
public import P.Zeta.F.FinitePlaceDisjointAdditionEstimate
public import P.Zeta.G.GroupActionAndEmbeddedSubadditivity
public import P.Zeta.T.TraceBoundOnBoundedStrip
public import P.Zeta.O.OutsideSumPairingBound

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem mem_family_small (hℓ : ∀ i, norm2 (ℓ i).1 ≤ ρ / 2 ∧ norm2 (ℓ i).2 ≤ ρ / 2) (ho : o ≤ ρ / 2) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → Small2 h.toExt ρ y ∧ Small2 h.toExt ρ u := by
  intro y u hq
  obtain ⟨hy0, hu0, i, g, hy, hu⟩ := hq
  have key : ∀ x z : h.W.M.F, dist x (g • z) ≤ o → norm2 z ≤ ρ / 2 → norm2 x ≤ ρ := by
    intro x z hd hz
    have hg : dist (g • z) 0 = norm2 z := by
      unfold norm2
      conv_lhs => rw [← action_zero (X := h.W.M.F) g]
      exact _root_.dist_smul g z 0
    have ht : norm2 x ≤ dist x (g • z) + dist (g • z) 0 := dist_triangle x (g • z) 0
    linarith
  exact ⟨⟨hy0, key y _ hy (hℓ i).1⟩, hu0, key u _ hu (hℓ i).2⟩

namespace LocalApproximationData

structure ApproximationErrorBounds2 (U : LocalApproximationData h p ℓ A ρ o) (γ : ℝ) : Prop where
  sup : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ
  abs_sub_le_of_box_perturbation : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  drop : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
    A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  sub : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ
  trace_zero_on_real_span : 2 * ρ * (U.e + 2 * U.θ) ≤ γ
  strip : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ

theorem linear_independent_of_cover (U : LocalApproximationData h p ℓ A ρ o) (hρ : 1 ≤ ρ) (hℓ : ∀ i, norm2 (ℓ i).1 ≤ ρ / 2 ∧ norm2 (ℓ i).2 ≤ ρ / 2)
    (ho : o ≤ ρ / 2) {γ : ℝ} (hb : U.ApproximationErrorBounds2 γ) : Indep U.s.toReductionData7 (centeredPairOrbitNeighborhood h.toExt ℓ o) A ρ γ :=
  ⟨mem_family_small hℓ ho, U.sup2 hb.sup, U.trace_zero_on_real_span hb.trace_zero_on_real_span, U.abs_sub_le_of_box_perturbation hb.abs_sub_le_of_box_perturbation, U.drop hb.drop, U.sub2 hb.sub,
    U.gram_box_le_gram_add_error hρ hb.strip⟩

end LocalApproximationData

end ZetaTheory.ScalarExtensionEquiv
