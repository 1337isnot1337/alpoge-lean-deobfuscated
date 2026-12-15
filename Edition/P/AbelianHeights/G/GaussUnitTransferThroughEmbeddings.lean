/- Reading edition
Shows Gauss unit families persist under composition with further embeddings, then combines
shift invariance and auxiliary inputs to prove the Gauss unit transfer statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.A.AlgIndependenceAndResidueClosure
public import P.AbelianHeights.G.GaussUnitResidueIndependence
public import P.AbelianHeights.C.CompositumSymmetryProof
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.AbelianHeights.R.ResiduePreimageSubring
public import P.AbelianHeights.A.AlgebraicIndependenceBaseLift
public import P.AbelianHeights.R.ResidueReductionSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal

namespace GaussUnitTransfer

theorem gaussUnit_comp {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Φ]
    [Algebra AlgebraicNumbers3 Ω] {g : ℕ} (i : F →ₐ[AlgebraicNumbers3] Φ) (l : Φ →ₐ[AlgebraicNumbers3] Ω) (w : Valuation Ω ℝ≥0) (x : Fin g → Φ)
    (h : isGaussUnitVia i (segmentPoint w l) x) : isGaussUnitVia (l.comp i) w (l ∘ x) := by
  intro P
  have hP := h P
  simp only [MvPolynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hP ⊢
  rw [show MvPolynomial.eval₂ ((l.comp i : F →+* Ω)) (l ∘ x) P = l (MvPolynomial.eval₂ (i : F →+* Φ) x P) from
    (MvPolynomial.eval₂_comp_left (l : Φ →+* Ω) (i : F →+* Φ) x P).symm]
  exact hP

theorem is_algebraic_of_subfield_subset {κ : Type} [Field κ] (M P : Subfield κ) (N : IntermediateField P κ)
    (h : (M : Set κ) ⊆ N) {y : κ} (hy : IsAlgebraic M y) : IsAlgebraic N y := by
  letI : Algebra M N := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : IsScalarTower M N κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap M N) := fun a b hab =>
    Subtype.ext (congrArg (fun z : N => (z : κ)) hab)
  exact IsAlgebraic.extendScalars (R := M) (S := N) hinj hy

end GaussUnitTransfer

private theorem gauss_unit_transfer_of_inputs (hC : IsShiftInvariant.ResidueTranscendenceBasis) (hX : GaussUnitTransfer.AlgIndepOverLargerBase)
    (hR : GaussUnitTransfer.ResidueClosureGeneration) : GaussUnitTransferStep := by
  intro _ hInput9 hFAux hFBound F E Ω _ _ _ _ _ _ b e s w hw g Φ _ _ i₁ i₂ c l u heightBoundProd hLamBound addPowTwoLeTower hCoeffBound hCoeffAux hVanish hLinearSpec
  have h1 : ∀ z, l (i₁ z) = e (u z) := fun z => AlgHom.congr_fun hLamBound z
  have h2 : ∀ z, l (i₂ z) = b z := fun z => AlgHom.congr_fun addPowTwoLeTower z
  have hwl : isValueCompatible s (segmentPoint w l) := ⟨fun c => (congrArg w (l.commutes c)).trans (hw.1 c), fun x => hw.2 (l x)⟩
  obtain ⟨tangentCoords, hBoundAux⟩ := hCoeffBound
  obtain ⟨conjRootVectors, hCountBound⟩ := hCoeffAux
  have hGaussUnit : isGaussUnitVia e w (b ∘ tangentCoords) := (hFAux F E Ω b e s w hw hVanish).2.1 g tangentCoords hBoundAux.auxiliaryValue2
  have hResiduesIndep := (IsShiftInvariant.gaussUnit_iff_residues_algIndep E Ω (e : E →+* Ω) w g (b ∘ tangentCoords) fun j => hBoundAux.frame.mem j).1 hGaussUnit
  have hGaussUnitSeg : isGaussUnitVia i₁ (segmentPoint w l) (c ∘ conjRootVectors) :=
    (hFAux F F Φ c i₁ s (segmentPoint w l) hwl hLinearSpec).2.1 g conjRootVectors hCountBound.auxiliaryValue2
  have hGaussUnitComp : isGaussUnitVia (e.comp u) w ((l.comp c) ∘ conjRootVectors) := hLamBound ▸ GaussUnitTransfer.gaussUnit_comp i₁ l w _ hGaussUnitSeg
  have hResiduesComp := (IsShiftInvariant.gaussUnit_iff_residues_algIndep F Ω ((e.comp u) : F →+* Ω) w g ((l.comp c) ∘ conjRootVectors)
    fun j => hCountBound.frame.mem j).1 hGaussUnitComp
  have hRangeLe : IsShiftInvariant.residueSubfield2 w (Set.range ((e.comp u) : F →+* Ω)) ≤ IsShiftInvariant.residueSubfield2 w (Set.range (e : E →+* Ω)) := by
    refine Subfield.closure_mono (Set.image_mono ?_)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact ⟨⟨u z, rfl⟩, hz⟩
  have hGridBoundary2 : PreservesOrthonormality s (segmentPoint w l) i₂ i₁ := by
    intro n x hx e'
    have hx' : ∀ cc : Fin n → AlgebraicNumbers3, w (b (∑ i, cc i • x i)) = Finset.univ.sup fun i => s.v (cc i) := fun cc => by
      rw [← h2]
      exact hx cc
    have h := hVanish n x hx' (u ∘ e')
    show w (l (∑ i, i₂ (x i) * i₁ (e' i))) = Finset.univ.sup fun i => w (l (i₁ (e' i)))
    simp only [map_sum, map_mul, h1, h2]
    exact h
  have hDual : isCompositumPair i₂ i₁ := Dual.Compositum2.compositum_symm_holds _ _ _ _ _ _ _ _ heightBoundProd
  have hSegmentPoint : hasSharpFrame s g (segmentPoint (segmentPoint w l) i₂) := by
    have e2 : segmentPoint (segmentPoint w l) i₂ = segmentPoint w b := by
      rw [← addPowTwoLeTower]
      rfl
    rw [e2]
    exact ⟨tangentCoords, hBoundAux⟩
  have hFSpec := (hFBound F F Φ i₂ i₁ s (segmentPoint w l) hwl g hDual hSegmentPoint hGridBoundary2).1
  set S : Set Φ := i₂ '' {x | segmentPoint w l (i₂ x) ≤ 1} ∪ i₁ '' {x | segmentPoint w l (i₁ x) ≤ 1}
  have hBoundedOnS : ∀ y ∈ S, w (l y) ≤ 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
  set κ := IsLocalRing.ResidueField w.valuationSubring
  set residueField : Subfield κ := IsShiftInvariant.residueSubfield2 w (Set.range ((e.comp u) : F →+* Ω))
  set M : IntermediateField residueField κ := IntermediateField.adjoin residueField (Set.range (IsShiftInvariant.residueOrZero3 w ∘ b ∘ tangentCoords))
  have hClosureSub : (Subfield.closure (Set.range (IsShiftInvariant.residueOrZero3 w ∘ b ∘ tangentCoords)) : Set κ) ⊆ M :=
    (Subfield.closure_le (t := M.toSubfield)).2 (IntermediateField.subset_adjoin residueField _)
  have hsub : Subfield.closure (IsShiftInvariant.residueOrZero3 w '' (l '' S)) ≤ (algebraicClosure M κ).toSubfield := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show _ ∈ algebraicClosure M κ
    rw [mem_algebraicClosure_iff]
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [h2]
      exact GaussUnitTransfer.is_algebraic_of_subfield_subset _ residueField M hClosureSub (hC F Ω b s w g tangentCoords hBoundAux x ((h2 x) ▸ hx))
    · rw [h1]
      have hImageMemBase : IsShiftInvariant.residueOrZero3 w (e (u x)) ∈ residueField :=
        Subfield.subset_closure ⟨_, ⟨⟨x, rfl⟩, (h1 x) ▸ hx⟩, rfl⟩
      have hResidueMem : IsShiftInvariant.residueOrZero3 w (e (u x)) ∈ M := M.algebraMap_mem ⟨_, hImageMemBase⟩
      exact isAlgebraic_algebraMap (⟨_, hResidueMem⟩ : M)
  have hCoordsAlgebraic : ∀ j, IsAlgebraic M ((IsShiftInvariant.residueOrZero3 w ∘ (l.comp c) ∘ conjRootVectors) j) := fun j =>
    (mem_algebraicClosure_iff).1 (hsub (hR Φ Ω (l : Φ →+* Ω) w S hBoundedOnS hFSpec (c (conjRootVectors j)) (hCountBound.frame.mem j)))
  have hXSpecialized := hX κ residueField (IsShiftInvariant.residueSubfield2 w (Set.range (e : E →+* Ω))) g _ _ hRangeLe hResiduesComp hResiduesIndep hCoordsAlgebraic
  have hG : isGaussUnitVia e w ((l.comp c) ∘ conjRootVectors) :=
    (IsShiftInvariant.gaussUnit_iff_residues_algIndep E Ω (e : E →+* Ω) w g ((l.comp c) ∘ conjRootVectors) fun j => hCountBound.frame.mem j).2 hXSpecialized
  exact hInput9 F E Ω (l.comp c) e s w hw g conjRootVectors ⟨conjRootVectors, hCountBound⟩ hG

public theorem gauss_unit_transfer_holds : GaussUnitTransferStep :=
  gauss_unit_transfer_of_inputs IsShiftInvariant.residue_transcendence_basis_holds GaussUnitTransfer.alg_indep_lift_base_of_basis GaussUnitTransfer.residue_mem_closure_of_generating

end ArithmeticCore.AbelianHeights2.Semistable2
