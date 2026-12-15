/- Reading edition
Combines the ground hypotheses, the existence of local rings, and cofinite imported
models. Together they prove that the degree-one norm on weighted copy families is adapted
to the degree-one section space.
-/

import P.Arithmetic.V.VariantStatementsForWeightedFamilies
import P.Arithmetic.S.StatementsAssembly

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Assembly6

open Module
open scoped NNReal Classical

open Statements3 in
theorem weighted_family_adapted_holds : GlobalGeometryInputs → LocalModelInputs → ImportedModelsCofinite → Assembly6.WeightedFamilyAdapted := by
  intro G K N L Ω F _ _ _ _ _ _ t ht hg C
  have W := (Statements3.done G K).1
  have hFix := fun γ : Ω ≃ₐ[C.N.1] Ω => (W.commutesD Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.hFixed66 γ⟩ (C.fix γ)).2
  obtain ⟨r, e, he, li, inv, -⟩ := quantitative_matrix_descent_reduction G.degreeSub L Ω F t ht hg C (C.X.R 1 0) (G.saturated_of_lift_base.finiteDim _ _ _)
    fun γ => (hFix γ).1 1
  refine ⟨fun b => (submultiplicative_weights G K N W.gaussSupNorm L Ω F t ht hg C b 1 zero_le_one).1, C.N, r, e, he,
    fun γ b b' h a => ((hFix γ).2 1 b.1 b'.1 h _).trans (congrArg _ ?_),
    eventual_orthonormal G K N W.gaussSupNorm (derivation_independence_of_constants G.saturated_of_lift_base) (generic_unit_step_holds G K.gaussSum) L Ω F t ht hg C 1 zero_le_one r e li
      fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  simp only [map_sum, Algebra.smul_def, map_mul, C.hFixed66, inv]

end ArithmeticCore.ValuedFunctionFields.Assembly6
