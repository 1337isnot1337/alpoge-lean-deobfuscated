/- Reading edition
For local independent labels and a support split into two disjoint prime sets, bounds a
combined stage energy by contributions of each part plus explicit logarithmic error terms.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.AuxiliaryBounds.G.GroupActionOnLocalPointData
public import P.AuxiliaryBounds.S.SplitSupportAdmissibleDefectEstimate
public import P.AuxiliaryBounds.F.FiniteBasicStepRegularity
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

open Classical in
theorem barrier_sum_nonneg {supportedSet : ℝ} {m0 : ℕ} (hL : BoxEstimates h supportedSet m0) {Γ Δ : Type} {W₀ : SampleDomain → Γ} {Z : SampleDomain → Δ}
    (hW : Loc W₀) (hDataZ : Loc Z) (hIndep41 : Indep W₀ Z) (ν : h.LocalPointData) {P₁ P₂ : Finset (Place2 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : Place2 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.stageFactor p).nu2 (t p))
    (ht : ∀ p ∈ ν.supp, InFixedPolar (t p) ∧ InAdaptedPathRange h (t p) ∧ Invariant2 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (hFirstMomentZero13 : F'.mean2 = 0) (hFPolar2 : InFixedPolar F')
    (hFFixed2 : Invariant2 W₀ F') {Λ : ℝ} (hΛ : norm2 F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : FinitelySupported y) (hDistLe25 : dist y ŷ ≤ E)
    (hYHatPolar : InFixedPolar ŷ) (hYHatMomentZero : ŷ.mean2 = 0) (hYHatFixed : Invariant2 W₀ ŷ) (hU : h.adjustedD ν y ≤ U)
    (hSPolar : InFixedPolar S) (hS0 : S.mean2 = 0) (hSFixed : Invariant2 Z S)
    (hSApprox2 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ FinitelySupported S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ FinitelySupported f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (hKappaLeOne : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.logPrimeWeight p * (h.stageFactor p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.logPrimeWeight p * (a * (pairing2 (ŷ ⊞₂ S) F' + norm2 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * supportedSet ^ 3 * R * Real.log (100 * supportedSet * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * supportedSet * (E + κ) * h.supportWeight ν := by
  obtain ⟨g, I₀, J₀, hIJ, hGSpec, hIJSpec⟩ := EquivariantIndependence.exists_injective_variable_code hIndep41
  have hNormSmulEq : ∀ x : h.W.M.F, norm2 (g • x) = norm2 x := fun x => by
    unfold norm2
    conv_lhs => rw [← action_zero g]
    exact _root_.dist_smul g x 0
  have hIsRatSmul : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ FinitelySupported (g • x) := fun hx =>
    ⟨is_rat_smul h hx g, Ext.isFiniteBasic.finitely_supported (is_rat_smul h hx g).fin⟩
  have hSmulSupportSpec : ∀ p ∈ ν.supp, InFixedPolar (g • t p) ∧ InAdaptedPathRange h (g • t p) ∧ Invariant2 (rename2 g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (smul_F_of_adapted (W := h.W) g hx).symm
  have hSmulEqOnPTwo : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have hExistsRatApproxS : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ FinitelySupported S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := hSApprox2
    exact ⟨g • S₁, (hIsRatSmul h1).1, (hIsRatSmul h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have hExistsRatApproxScaledF : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ FinitelySupported f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (hIsRatSmul h1).1, (hIsRatSmul h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := split_support_defect_bound h hL (hW.rename2 g) (hDataZ.rename2 g) (hIndep41.rename2 g) hGSpec hIJSpec hIJ (actOnPointData h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) hSmulSupportSpec hSmulEqOnPTwo ((smul_preserves_law_moment g F').2.trans hFirstMomentZero13) (hFPolar2.g g)
    (hFFixed2.smul g) ((hNormSmulEq F').trans_le hΛ) (hIsRatSmul hy).1 (hIsRatSmul hy).2 ((_root_.dist_smul g y ŷ).trans_le hDistLe25)
    (hYHatPolar.g g) ((smul_preserves_law_moment g ŷ).2.trans hYHatMomentZero) (hYHatFixed.smul g) ((adjustedD_act_eq h ν t hn g hy.fin).trans_le hU)
    (hSPolar.g g) ((smul_preserves_law_moment g S).2.trans hS0) (hSFixed.smul g) hExistsRatApproxS hExistsRatApproxScaledF hR hB hB₁ hE hκ hKappaLeOne hρ
  have e1 : ∀ p ∈ P₁, h.logPrimeWeight p * (h.stageFactor p).b (g • ŷ ⊞₂ g • S) ((actOnPointData h ν t g).n p) =
      h.logPrimeWeight p * (h.stageFactor p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← smul_box2]
    show _ * (h.stageFactor p).b (g • (ŷ ⊞₂ S)) ((h.stageFactor p).nu2 (g • t p)) = _
    rw [action_compatibility2, hn p hp']
  have e2 : ∀ p ∈ P₂, h.logPrimeWeight p * (a * (pairing2 (g • ŷ ⊞₂ g • S) (g • F') + norm2 (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.logPrimeWeight p * (a * (pairing2 (ŷ ⊞₂ S) F' + norm2 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← smul_box2, inner_smul_smul2, hNormSmulEq]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, supportWeight_act_eq h ν t hn g] at key
  exact key

end ZeroEstimates.Field.Quantitative2.admissibleDefect
