/- Reading edition
Proves extensionality, monotonicity and transitivity of controlled approximation, together
with algebraic identities for scaling, composing and cutting reweighted graded families.
The name `normFamily_eq_reweight_top` concerns the scaled partition family. It states no
norm. The namespace name `BlockIndex3` is shared.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.C.CutOutOfConstantShift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ReweightAlgebra

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2} {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem gradedFamily_ext {y y' : StructuralData w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

theorem controlled_trans {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : TransferCertificate.ControlledApprox y y' e) (h' : TransferCertificate.ControlledApprox y' y'' e') :
    TransferCertificate.ControlledApprox y y'' (e + e') := by
  intro X hX
  exact (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem controlledApprox_mono {y y' : StructuralData w Γ} {e e' : ℝ} (h : TransferCertificate.ControlledApprox y y' e) (he : e ≤ e') : TransferCertificate.ControlledApprox y y' e' := by
  intro X hX
  exact (h X hX).trans he

theorem smul_reweight (c ρ : ℝ≥0) (φ : Γ → Θ) (y : StructuralData w Γ) :
    StructuralData.smul c (TransferCertificate.reweight ρ φ y) = TransferCertificate.reweight (c * ρ) φ (StructuralData.smul c y) := by
  apply gradedFamily_ext
  funext X
  show c • (y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o)) =
    c • y.Y X ⊞₂ (c * ρ) • partitionValue w.A.toEquivariantModel fun o => φ (X o)
  rw [MetricCone.smul_box, smul_smul]

theorem reweight_reweight (ρ ρ' : ℝ≥0) (φ : Γ → Θ) (y : StructuralData w Γ) :
    TransferCertificate.reweight ρ φ (TransferCertificate.reweight ρ' φ y) = TransferCertificate.reweight (ρ' + ρ) φ y := by
  apply gradedFamily_ext
  funext X
  exact AuxiliaryTheory.PrimeCoordinates.box_smul_assoc _ _ _ _

theorem reweight_id_eq_add (ρ : ℝ≥0) (u : StructuralData w Γ) : TransferCertificate.reweight ρ id u = TransferCertificate.add (StructuralData.scaledPartitionFamily ρ) u := by
  apply gradedFamily_ext
  funext X
  exact MetricCone.box_comm _ _

theorem normFamily_eq_reweight_top (ρ : ℝ≥0) : (StructuralData.scaledPartitionFamily ρ : StructuralData w Γ) = TransferCertificate.reweight ρ id TransferCertificate.topPath := by
  apply gradedFamily_ext
  funext X
  exact (MetricCone.zero_box _).symm

theorem add_smul_add_smul (P Q : StructuralData w Γ) (a b : ℝ≥0) :
    TransferCertificate.add (TransferCertificate.add P (StructuralData.smul a Q)) (StructuralData.smul b Q) = TransferCertificate.add P (StructuralData.smul (a + b) Q) := by
  apply gradedFamily_ext
  funext X
  exact AuxiliaryTheory.PrimeCoordinates.box_smul_assoc _ _ _ _

theorem cut_reweight_controlled (θ ρ : ℝ≥0) (hθ : 0 < θ) (hThetaLeRho : θ ≤ ρ) (y : StructuralData w Γ) :
    TransferCertificate.ControlledApprox (TransferCertificate.cutOutInWeight θ (TransferCertificate.reweight ρ id y)) (TransferCertificate.reweight (ρ - θ) id y) 0 := by
  set Z := TransferCertificate.reweight (ρ - θ) id y with hDataZ
  have hY : ∀ X, (StructuralData.smul θ (StructuralData.smul θ⁻¹ Z)).Y X = Z.Y X := by
    intro X
    show θ • θ⁻¹ • Z.Y X = Z.Y X
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have h1 : TransferCertificate.reweight ρ id y = TransferCertificate.add (StructuralData.smul θ (StructuralData.smul θ⁻¹ Z)) (StructuralData.scaledPartitionFamily θ) := by
    apply gradedFamily_ext
    funext X
    show _ = (StructuralData.smul θ (StructuralData.smul θ⁻¹ Z)).Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel X
    rw [hY X]
    show y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel (fun o => id (X o)) =
      (y.Y X ⊞₂ (ρ - θ) • partitionValue w.A.toEquivariantModel (fun o => id (X o))) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => id (X o))
    rw [AuxiliaryTheory.PrimeCoordinates.box_smul_assoc, tsub_add_cancel_of_le hThetaLeRho]
  have key := ZetaTheory.Filter.CutOutApprox.controlledApprox_const_add_zero (StructuralData.smul θ⁻¹ Z) θ
  rw [h1]
  intro X hX
  have h := key X hX
  rw [hY X] at h
  exact h

end ZetaTheory.BlockIndex3.ReweightAlgebra
