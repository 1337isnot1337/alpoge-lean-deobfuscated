/- Reading edition
Bundles an admissible extension with compatible equivariant pairs and a profile
realization, transports the bundle along extensions and dualization, and derives norm and
gram identities at regular rounding levels.
-/

module

public import P.PrimeCoordinates.S.StepFiberGramIdentities
public import P.PrimeCoordinates.P.ProfileRealizationClosedConeInvariance
import P.PrimeCoordinates.H.HatVectorExtremalEstimates
import P.PrimeCoordinates.S.ShiftedVertexProductTransport

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
open EquivariantFiltrationPair
structure AffineWeightedSystem (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p]
    [PerfectRing K p] [Algebra (ZMod p) K] : Type 1 where
  S : admissibleDefect K (finitaryGL p)
  X : EquivariantFiltrationPair S.src.a
  X' : EquivariantFiltrationPair S.tgt.a
  isActiveSlot : S.d.AffineCompatible X X'
  B : ProfileRealization X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.of_affine_compatible {S T : admissibleDefect K (finitaryGL p)} (E : Ext S T) {X : EquivariantFiltrationPair S.src.a}
    {X' : EquivariantFiltrationPair S.tgt.a} (h : S.d.AffineCompatible X X') : T.d.AffineCompatible (X.transfer3 E.i) (X'.transfer3 E.i') :=
  ⟨(congrArg E.i'.toFiltration3 h.1).trans (E.comm _).symm, (congrArg E.i'.toFiltration3 h.2).trans (E.comm _).symm⟩

namespace AffineWeightedSystem
variable (σ : AffineWeightedSystem K p)
@[reducible] def push {T : admissibleDefect K (finitaryGL p)} (E : Ext σ.S T) : AffineWeightedSystem K p :=
  ⟨T, σ.X.transfer3 E.i, σ.X'.transfer3 E.i', E.of_affine_compatible σ.isActiveSlot, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dualValuation : AffineWeightedSystem K p :=
  ⟨σ.S.upper_companion (tau2 p), σ.X.dualValuation, σ.X'.dualValuation, σ.isActiveSlot.dualValuation, σ.B.dualValuation σ.S.tgt.one⟩
structure Has2 (Y : EquivariantFiltrationPair σ.S.src.a) (γ : GaloisWeightFamily (p := p)) : Prop where
  compat : Compatible3 σ.X Y
  isActiveSlot : σ.S.d.AffineCompatible Y (σ.B.weight3 γ)
theorem smul_const_weight (l : ℝ≥0) : σ.Has2 (l • σ.X) (.const l) where
  compat := by simpa only [EquivariantFiltrationPair.one_smul3] using σ.X.compatible_refl.smul 1 l
  isActiveSlot := ⟨(σ.B.realize_const_eqv_smul l).1.trans (by simp [σ.isActiveSlot.1]; exact (toFiltration_smul _ l _).symm),
    (σ.B.realize_const_eqv_smul l).2.trans (by simp [σ.isActiveSlot.2]; exact (toFiltration_smul _ l _).symm)⟩

theorem Has2.push {σ : AffineWeightedSystem K p} {Y γ} (h : σ.Has2 Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).Has2 (Y.transfer3 E.i) γ :=
  ⟨(transfer_compatible_iff E.i).2 h.compat, σ.B.map_realize σ.S.tgt.one E.i' γ ▸ E.of_affine_compatible h.isActiveSlot⟩

theorem Has2.dualValuation {σ : AffineWeightedSystem K p} {Y γ} (h : σ.Has2 Y γ) : σ.dualValuation.Has2 Y.dualValuation γ :=
  ⟨h.compat.dualValuation, σ.B.dual_realize σ.S.tgt.one γ ▸ h.isActiveSlot.dualValuation⟩

private theorem step_fiber_zero_of_pos_smul {l : ℝ≥0} (hl : 0 < l) (Φ : EquivariantFamilyData (l • σ.X) 0) : Φ.HasDefectBound σ.X 0 := by
  intro i hi
  have k := Φ.admissibleMultiplicityFamilies i hi
  simp only [sectionMassDefect, smul_F, smul_H, inner_smul_right2] at k ⊢
  nlinarith [(mod_cast hl : (0 : ℝ) < l)]

theorem size_sq_eq_weight_of_defect_nonpos {Y γ} (h : σ.Has2 Y γ) (Φ : EquivariantFamilyData Y 0)
    (hK : sectionMassDefect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.roundingErrorIntegral σ.B.m :=
  PrimeWeights.size_sq_eq_weight_of_defect_nonpos Φ σ.S.src.one σ.S.tgt.one σ.isActiveSlot σ.B hK h.isActiveSlot

theorem constant_weight_fiber_gram_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0) :
    let P := σ.B.weight3 (GaloisWeightFamily.const l).roundedProfile
    norm2 (P.f 1) ^ 2 ≤ pairing2 (σ.S.d.toFiltration3 Φ.H₀) (P.f 1) ∧
      norm2 (P.f 1) ^ 2 =
        (p + 1) ^ 2 * norm2 ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g :=
  PrimeWeights.constant_weight_fiber_gram_bounds Φ σ.S.src.one σ.S.tgt.one σ.isActiveSlot σ.B (σ.step_fiber_zero_of_pos_smul hl.1 Φ 2 le_rfl) hl
    (σ.smul_const_weight l).isActiveSlot

theorem constant_weight_fiber_decomposition {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0) :
    let γ : GaloisWeightFamily (p := p) := .const l
    norm2 Φ.shiftedVertexProduct ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.toFiltration3 Φ.H₀ = σ.S.d.toFiltration3 Φ.b ⊞₂ (σ.B.weight3 γ.roundedProfile).f 1 ∧
      pairing2 (σ.S.d.toFiltration3 Φ.H₀) (σ.S.d.toFiltration3 Φ.b) = pairing2 Φ.H₀ Φ.b ∧
      σ.S.d.toFiltration3 Φ.sig = σ.S.d.toFiltration3 Φ.shiftedVertexProduct ⊞₂ σ.B.level2 γ.extendedProfile3 γ.roundingDeficit 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.weight3 δ).cancelsAt i (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) ∧
        pairing2 (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) ((σ.B.weight3 δ).f i) = 0 :=
  let ⟨h₁, h₂⟩ := σ.constant_weight_fiber_gram_bounds hl Φ
  ProfileRealizations.constant_weight_fiber_decomposition Φ σ.S.src.one σ.S.tgt.one σ.isActiveSlot (σ.step_fiber_zero_of_pos_smul hl.1 Φ) (σ.smul_const_weight l).isActiveSlot h₁ h₂

end AffineWeightedSystem

end AuxiliaryTheory.PrimeCoordinates
