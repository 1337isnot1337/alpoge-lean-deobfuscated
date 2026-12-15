/- Reading edition
Restricts coordinates to their finitely generated field and uses tangent uniqueness and a
derivation basis to represent logarithmic tangent minors as determinants.
-/

module

public import P.Arithmetic.F.FieldForwardStepCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open MvPolynomial Module
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

namespace GeneratedFieldTangentMinors

variable {ι K : Type} [Field K] [CharZero K]

def restrict2 (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem algebraMap_comp_restrict (w : ι → K) : algebraMap (gen w) K ∘ restrict2 w = w := rfl

theorem gen_restrict_eq_top (w : ι → K) : gen (restrict2 w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem fg_top_gen [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (restrict2 w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact gen_restrict_eq_top w

omit [CharZero K] in
theorem map_aeval_int {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end GeneratedFieldTangentMinors

open GeneratedFieldTangentMinors in
theorem tangent_minors_over_generated_field : TangentMinorRealization := by
  intro hTU hTB σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := restrict2 x'
  have hcomp : ι ∘ x₀ = x' := algebraMap_comp_restrict x'
  have hIotaAeval : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [map_aeval_int, hcomp]
  have hAevalRhoZero : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [hIotaAeval, hzero', map_zero])
  have hJacDetNeZero : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [hIotaAeval]
  have hAlgIndep : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨shiftDerivation, hShiftDeriv⟩ := hTB σ ν (gen x') ρ x₀ (gen_restrict_eq_top x') hAevalRhoZero hJacDetNeZero hAlgIndep
  have hIotaDerivEq : (fun s l => ι (shiftDerivation s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := hShiftDeriv
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, hIotaAeval]
  refine ⟨gen x', inferInstance, inferInstance, ι, shiftDerivation.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, fg_top_gen x', hcomp, fun I => ?_⟩
  rw [logJacobianDet, RingHom.map_det, tangentLogMinor, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← hIotaDerivEq]
  rfl

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
