/- Reading edition
Choose a component through the coefficient tuple and apply constancy of general-type
subfields there to replace the original generators by ratios with bounded data.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.S.SubfieldParametrizationByCoefficients
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers

set_option autoImplicit false
namespace UniformPoints2.SubfieldParametrization.Y
open MvPolynomial Set IntermediateField
open Coordinates4 (Qbar)
open ImportedFramework (U)
open UniformPoints2.W (ackIterate Control)

theorem subfield_param_main (hRationalBasis : UniformPoints2.S.boundedRationalTranscendenceBasis) (hMinimalRelationDegree : UniformPoints2.S.minimalRelationDegreeBound) (hSubfieldConstancy : UniformPoints2.Y.ConstancyOfGeneralTypeSubfields) (hMinimalPrimePoints : UniformPoints2.Y.MinimalPrimeBoundedPoints) (hPolynomialClosure : ImportedFramework.polynomialClosureProperties) (hEquivalenceExtension : ImportedFramework.equivalenceExtension) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) : UniformPoints2.Y.BoundedSubfieldGenerators := by
  intro va
  obtain ⟨C, c1, c2⟩ := hMinimalPrimePoints
  refine ⟨ackIterate 7 (100 ^ 4), fun _ => le_rfl, fun s K ι _ _ _ _ _ N T κ c hT L _ _ ξ hGenericPoint W le gt => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  refine ratios_of_generated_extension sub (fun L _ _ ξ hGenericPoint top W gt => ?_) ξ hGenericPoint W le gt
  let _ : Algebra Qbar L := ((algebraMap K L).comp (algebraMap Qbar K)).toAlgebra
  have : IsScalarTower Qbar K L := .of_algebraMap_eq' rfl
  obtain ⟨d, hd, V, τ, p₀, k, hV, hτ, rfl, H⟩ := exists_bounded_parametrization_of_general_type (κ := κ) hPolynomialClosure hEquivalenceExtension hT hGenericPoint hMinimalRelationDegree hRationalBasis va c top gt
  have b : Control 7 12 s (ackIterate 7 12 s) := le_rfl
  have hLinearS : Control 7 (100 ^ 4) s (ackIterate 7 12 s) := b.mono
  have hLinearU : Control 7 (100 ^ 4) s (C (U 27 (ackIterate 7 12 s))) := (Control.map_mem2 (c1 _) (Control.map_mem2 (UniformPoints2.EffectiveAlgebraicCharts.W.uniform_bound_le_ack_iterate 27 _) b)).mono
  have hLinearTwo : Control 7 (100 ^ 4) s 2 := Control.mono (j := 1) .discriminant_estimates_le_bound
  obtain ⟨q, m, z, ir⟩ := exists_irreducible_component (S := {p | Sum.elim κ p ∈ {z | ImportedFramework.Condition (U 27 (ackIterate 7 12 s)) (Sum.elim κ p₀) z}}) (p := p₀) fun _ _ => Iff.rfl
  obtain ⟨p, s1, s2, hSpec⟩ := c2 (U 27 (ackIterate 7 12 s)) K ι _ {z | ImportedFramework.Condition (U 27 (ackIterate 7 12 s)) (Sum.elim κ p₀) z} κ (k.trans (ImportedFramework.le_U _ _)) (fun _ _ a b => ImportedFramework.Condition.trans b a) q m
  obtain ⟨T', -, t⟩ := UniformPoints2.ScaledLocalCharts.S.exists_equations_for_ratio_vanishing (k := K) τ (tagInput V ξ) hτ
  have e := hSubfieldConstancy K L _ V (Fin d) (tagInput V ξ) (fun o l => .inl (o, l)) (UniformPoints2.ScaledLocalCharts.S.gen K _ τ) _ (top ▸ fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField K L).FG) ir
    (fun p' a b => (t p' b).1 fun A r => a A (m.1.2 fun x y => (t x (H x y).1.1).2 (H x y).2 A r)) p₀ ⟨z, (H p₀ fun _ _ => Iff.rfl).1⟩ p ⟨fun A r => s2 r, (H p s1).1⟩ gt
  obtain ⟨a, a1, a2, a3⟩ := fin V hd (fun l r => (hV l r).trans hLinearS) ξ (fun o l => p (.inl (o, l))) (H p s1).1.1 (Φ := UniformPoints2.Y.BoundedAlgebraicOver (ackIterate 7 (100 ^ 4) s) κ)
    ⟨X none, ImportedFramework.poly_bound_X hLinearTwo _, aeval_X _ _, 1, (aeval_X _ _).trans_ne one_ne_zero⟩ fun o l => (hSpec _).imp fun P r => ⟨r.1.mono hLinearU, r.2⟩
  exact ⟨a, a1, a2, e.trans a3⟩
end UniformPoints2.SubfieldParametrization.Y
