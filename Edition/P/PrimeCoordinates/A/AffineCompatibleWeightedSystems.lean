/- Reading edition
Packages affine-compatible source and target data, transports them along extensions, and
derives squared size and fiber identities under additional defect and weight hypotheses.
-/

module

public import P.PrimeCoordinates.S.StepFiberNormIdentities
public import P.PrimeCoordinates.W.WeightedFamiliesInClosedCones
import P.PrimeCoordinates.C.CorrectedLiftAndRoundingBounds
import P.PrimeCoordinates.S.ShiftedVertexFiltrationSplitting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair
structure AffineWeightedSystem (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S : admissibleDefect K (finitaryGL p)
  X : EquivariantFiltrationPair S.src.a
  X' : EquivariantFiltrationPair S.tgt.a
  exists_nonzero_common_multiplier : S.d.AffineCompatible X X'
  B : ProfileRealization X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.of_affine_compatible {S T : admissibleDefect K (finitaryGL p)} (E : Ext S T) {X : EquivariantFiltrationPair S.src.a} {X' : EquivariantFiltrationPair S.tgt.a}
    (h : S.d.AffineCompatible X X') : T.d.AffineCompatible (X.transfer3 E.i) (X'.transfer3 E.i') :=
  ⟨by rw [f, f, transfer_F, transfer_F, E.comm]; exact congrArg _ h.1,
   by rw [EquivariantFiltrationPair.h, EquivariantFiltrationPair.h, transfer_H, transfer_H, E.comm]; exact congrArg _ h.2⟩
namespace AffineWeightedSystem
variable (σ : AffineWeightedSystem K p)
@[reducible] def push {T : admissibleDefect K (finitaryGL p)} (E : Ext σ.S T) : AffineWeightedSystem K p :=
  ⟨T, σ.X.transfer3 E.i, σ.X'.transfer3 E.i', E.of_affine_compatible σ.exists_nonzero_common_multiplier, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dualValuation : AffineWeightedSystem K p := ⟨σ.S.upper_companion (tau2 p), σ.X.dualValuation, σ.X'.dualValuation, σ.exists_nonzero_common_multiplier.dualValuation, σ.B.dualValuation σ.S.tgt.one⟩
structure Has2 (Y : EquivariantFiltrationPair σ.S.src.a) (γ : BoundedProfile (p := p)) : Prop where
  compat : Compatible3 σ.X Y
  exists_nonzero_common_multiplier : σ.S.d.AffineCompatible Y (σ.B.weight3 γ)
theorem has_const_smul (l : ℝ≥0) : σ.Has2 (l • σ.X) (.const l) :=
  ⟨by simpa only [EquivariantFiltrationPair.one_smul3] using σ.X.compatible_refl.smul 1 l,
    (σ.exists_nonzero_common_multiplier.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.realize_const_eqv_smul l).1.symm, (σ.B.realize_const_eqv_smul l).2.symm⟩⟩
theorem Has2.push {σ : AffineWeightedSystem K p} {Y γ} (h : σ.Has2 Y γ) {T} (E : Ext σ.S T) : (σ.push E).Has2 (Y.transfer3 E.i) γ :=
  ⟨(transfer_compatible_iff E.i).2 h.compat, by rw [ProfileRealization.map_realize]; exact E.of_affine_compatible h.exists_nonzero_common_multiplier⟩
theorem Has2.dualValuation {σ : AffineWeightedSystem K p} {Y γ} (h : σ.Has2 Y γ) : σ.dualValuation.Has2 Y.dualValuation γ :=
  ⟨h.compat.dualValuation, by rw [ProfileRealization.dual_realize]; exact h.exists_nonzero_common_multiplier.dualValuation⟩
theorem size_sq_eq_weight_of_defect_nonpos {Y γ} (h : σ.Has2 Y γ) (Φ : EquivariantFamilyData Y 0) (hK : sectionMassDefect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.roundingErrorIntegral σ.B.m :=
  ExtremalProfileBounds.size_sq_eq_weight_of_defect_nonpos Φ σ.S.src.one σ.S.tgt.one σ.exists_nonzero_common_multiplier σ.B hK h.exists_nonzero_common_multiplier
theorem constant_weight_fiber_gram_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0) :
    let P := σ.B.weight3 (BoundedProfile.const l).roundedProfile
    norm2 (P.f 1) ^ 2 ≤ pairing2 (σ.S.d.toFiltration3 Φ.H₀) (P.f 1) ∧
      norm2 (P.f 1) ^ 2 = (p + 1) ^ 2 * norm2 ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine ExtremalProfileBounds.constant_weight_fiber_gram_bounds Φ σ.S.src.one σ.S.tgt.one σ.exists_nonzero_common_multiplier σ.B ?_ hl (σ.has_const_smul l).exists_nonzero_common_multiplier
  have h := Φ.admissibleMultiplicityFamilies 2 le_rfl
  rw [sectionMassDefect, f, EquivariantFiltrationPair.h, smul_F, smul_H, inner_smul_right2, inner_smul_right2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem constant_weight_fiber_decomposition {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0) :
    let γ : BoundedProfile (p := p) := .const l
    norm2 Φ.shiftedVertexProduct ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.toFiltration3 Φ.H₀ = σ.S.d.toFiltration3 Φ.b ⊞₂ (σ.B.weight3 γ.roundedProfile).f 1 ∧
      pairing2 (σ.S.d.toFiltration3 Φ.H₀) (σ.S.d.toFiltration3 Φ.b) = pairing2 Φ.H₀ Φ.b ∧
      σ.S.d.toFiltration3 Φ.sig = σ.S.d.toFiltration3 Φ.shiftedVertexProduct ⊞₂ σ.B.level2 γ.roundingExcess γ.roundingDeficit 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.weight3 δ).cancelsAt i (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) ∧ pairing2 (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) ((σ.B.weight3 δ).f i) = 0 := by
  refine ProfileRealizations.constant_weight_fiber_decomposition Φ σ.S.src.one σ.S.tgt.one σ.exists_nonzero_common_multiplier (fun i hi => ?_) (σ.has_const_smul l).exists_nonzero_common_multiplier
    (σ.constant_weight_fiber_gram_bounds hl Φ).1 (σ.constant_weight_fiber_gram_bounds hl Φ).2
  have h := Φ.admissibleMultiplicityFamilies i hi
  rw [sectionMassDefect, f, EquivariantFiltrationPair.h, smul_F, smul_H, inner_smul_right2, inner_smul_right2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end AffineWeightedSystem

end AuxiliaryTheory.PrimeCoordinates
