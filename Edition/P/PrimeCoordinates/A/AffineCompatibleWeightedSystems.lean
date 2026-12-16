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
  S : AdmissibleDimensionMap K (finitaryGL p)
  X : EquivariantFiltrationPair S.src.a
  X' : EquivariantFiltrationPair S.tgt.a
  affineCompat : S.d.MapsBasePair X X'
  B : ProfileRealization X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.of_affine_compatible {S T : AdmissibleDimensionMap K (finitaryGL p)} (E : Ext S T) {X : EquivariantFiltrationPair S.src.a} {X' : EquivariantFiltrationPair S.tgt.a}
    (h : S.d.MapsBasePair X X') : T.d.MapsBasePair (X.transfer3 E.i) (X'.transfer3 E.i') :=
  ⟨by rw [f, f, transfer_F, transfer_F, E.comm]; exact congrArg _ h.1,
   by rw [EquivariantFiltrationPair.h, EquivariantFiltrationPair.h, transfer_H, transfer_H, E.comm]; exact congrArg _ h.2⟩
namespace AffineWeightedSystem
variable (σ : AffineWeightedSystem K p)
@[reducible] def push {T : AdmissibleDimensionMap K (finitaryGL p)} (E : Ext σ.S T) : AffineWeightedSystem K p :=
  ⟨T, σ.X.transfer3 E.i, σ.X'.transfer3 E.i', E.of_affine_compatible σ.affineCompat, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def dual : AffineWeightedSystem K p := ⟨σ.S.restrictAction (tau2 p), σ.X.dual, σ.X'.dual, σ.affineCompat.dual, σ.B.dual σ.S.tgt.one⟩
structure HasProfile (Y : EquivariantFiltrationPair σ.S.src.a) (γ : BoundedProfile (p := p)) : Prop where
  compat : Compatible3 σ.X Y
  affineCompat : σ.S.d.MapsBasePair Y (σ.B.realize γ)
theorem has_const_smul (l : ℝ≥0) : σ.HasProfile (l • σ.X) (.const l) :=
  ⟨by simpa only [EquivariantFiltrationPair.one_smul3] using σ.X.compatible_refl.smul 1 l,
    (σ.affineCompat.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.realize_const_eqv_smul l).1.symm, (σ.B.realize_const_eqv_smul l).2.symm⟩⟩
theorem HasProfile.push {σ : AffineWeightedSystem K p} {Y γ} (h : σ.HasProfile Y γ) {T} (E : Ext σ.S T) : (σ.push E).HasProfile (Y.transfer3 E.i) γ :=
  ⟨(transfer_compatible_iff E.i).2 h.compat, by rw [ProfileRealization.map_realize]; exact E.of_affine_compatible h.affineCompat⟩
theorem HasProfile.dual {σ : AffineWeightedSystem K p} {Y γ} (h : σ.HasProfile Y γ) : σ.dual.HasProfile Y.dual γ :=
  ⟨h.compat.dual, by rw [ProfileRealization.dual_realize]; exact h.affineCompat.dual⟩
theorem S_sq_eq_roundingErrorIntegral_of_defect_nonpos {Y γ} (h : σ.HasProfile Y γ) (Φ : EquivariantFamilyData Y 0) (hK : sectionMassDefect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.roundingErrorIntegral σ.B.m :=
  ExtremalProfileBounds.S_sq_eq_roundingErrorIntegral_of_defect_nonpos Φ σ.S.src.one σ.S.tgt.one σ.affineCompat σ.B hK h.affineCompat
theorem constant_weight_fiber_gram_bounds {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0) :
    let P := σ.B.realize (BoundedProfile.const l).roundedProfile
    norm2 (P.f 1) ^ 2 ≤ pairing2 (σ.S.d.toFiltration3 Φ.H₀) (P.f 1) ∧
      norm2 (P.f 1) ^ 2 = (p + 1) ^ 2 * norm2 ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine ExtremalProfileBounds.constant_weight_fiber_gram_bounds Φ σ.S.src.one σ.S.tgt.one σ.affineCompat σ.B ?_ hl (σ.has_const_smul l).affineCompat
  have h := Φ.defect_bound 2 le_rfl
  rw [sectionMassDefect, f, EquivariantFiltrationPair.h, smul_F, smul_H, inner_smul_right2, inner_smul_right2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem shifted_vertex_filtration_splitting {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0) :
    let γ : BoundedProfile (p := p) := .const l
    norm2 Φ.shiftedVertexProduct ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.toFiltration3 Φ.H₀ = σ.S.d.toFiltration3 Φ.b ⊞₂ (σ.B.realize γ.roundedProfile).f 1 ∧
      pairing2 (σ.S.d.toFiltration3 Φ.H₀) (σ.S.d.toFiltration3 Φ.b) = pairing2 Φ.H₀ Φ.b ∧
      σ.S.d.toFiltration3 Φ.sig = σ.S.d.toFiltration3 Φ.shiftedVertexProduct ⊞₂ σ.B.profileDiff γ.roundingExcess γ.roundingDeficit 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.realize δ).cancelsAt i (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) ∧ pairing2 (σ.S.d.toFiltration3 Φ.shiftedVertexProduct) ((σ.B.realize δ).f i) = 0 := by
  refine ProfileRealizations.shifted_vertex_filtration_splitting Φ σ.S.src.one σ.S.tgt.one σ.affineCompat (fun i hi => ?_) (σ.has_const_smul l).affineCompat
    (σ.constant_weight_fiber_gram_bounds hl Φ).1 (σ.constant_weight_fiber_gram_bounds hl Φ).2
  have h := Φ.defect_bound i hi
  rw [sectionMassDefect, f, EquivariantFiltrationPair.h, smul_F, smul_H, inner_smul_right2, inner_smul_right2, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end AffineWeightedSystem

end AuxiliaryTheory.PrimeCoordinates
