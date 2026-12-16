/- Reading edition
Put the defining equations in one family by varying their coefficients. Specialize the
obstruction on a fibre power to obtain a bounded hypersurface containing the points.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.E.EffectiveIrreducibleComponentCovers
import P.UniformPoints.S.SpecializationAndUniformBoxBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.SpecializationBoxBounds.Y
open MvPolynomial Set UniformPoints2.W UniformPoints2.Y UniformPoints2.EffectiveAlgebraicCharts.W
open ImportedFramework (productCoeff U)
open Coordinates4 (Qbar)
theorem budget_linear_approach (s : ℕ) : Control 20 6 s (budget s) :=
  have m : Control 20 2 s ((s + 1) ^ s) := .pow (.succ_of_scale_by_q .pairSub) .pairSub
  show Control 20 6 s ((s + 1) ^ s * (s + 1) ^ s + s * s + s + 1) from .succ_of_scale_by_q (.add (.add (.mul m m) (.mul .pairSub .pairSub)) .pairSub)
theorem composed_bounds_le_ack_iterate (z x : ℕ) : (U 30 ∘ fun n => U 9 (ackIterate 19 (100 ^ 4) (n + z))) x ≤ ackIterate 19 (101 ^ 4) (x + z) := by
  have a : Control 19 (100 ^ 4) (x + z) (ackIterate 19 (100 ^ 4) (x + z)) := le_rfl
  rw [Function.comp_apply]
  exact (Control.map_mem2 (uniform_bound_le_ack_iterate 30 _) (Control.map_mem2 (uniform_bound_le_ack_iterate 9 _) a)).mono
theorem uniform_box_bound_of_inputs (generic_point_principle_of_framework : UniformPoints2.Y.heightNoetherNormalization) (uniform_dominance_transfer : UniformPoints2.Y.DominanceTransferToParameters) (point_bound_of_tuples_and_lattice : UniformPoints2.Y.PolynomialObstructionOnFiberPower) (hCommonFieldExtension : ImportedFramework.boundedCommonFieldExtension) (hEquivalenceExtension : ImportedFramework.equivalenceExtension) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) : UniformPoints2.Y.UniformBoxBoundFromDominance := by
  intro hUniform wp
  obtain ⟨C₁, b₁, uniform_dominance_transfer⟩ := uniform_dominance_transfer hUniform
  obtain ⟨C₂, b₂, point_bound_of_tuples_and_lattice⟩ := point_bound_of_tuples_and_lattice hUniform wp
  refine ⟨_, fun _ => le_rfl, fun s k _ _ _ N l t ht S ⟨T, d, hS⟩ ⟨e, dom⟩ => ?_⟩
  obtain ⟨n, hn, g, hgSpec, hg⟩ := UniformPoints2.AlgebraicRelationBounds.exists_finite_defining_subset T fun A m => (d A m).1
  obtain rfl : {x | ∀ i, eval x (g i) = 0} = S := Set.ext fun x => ⟨fun r => hS.ge (hg x r), fun r i => hS.le r _ (hgSpec i)⟩
  choose a am ha using fun i => exists_bounded_monomial_expansion (d _ (hgSpec i)).1
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra Qbar k := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := k)).toRingHom.toAlgebra
  obtain ⟨K, _, _, _, _, _, _, -⟩ := hCommonFieldExtension Qbar k
  have p : (s + 1) ^ N ≤ (s + 1) ^ s := Nat.pow_le_pow_right s.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have hLeMulSelf := Nat.le_mul_self ((s + 1) ^ s)
  have hSLMul := Nat.mul_le_mul_right s l
  have hUniversalPolynomialBound (i : Fin n) : productCoeff (budget s) (map (Int.castRingHom Qbar) (universalPolynomial N s i)) :=
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((universal_poly_total_degree_le i).trans (by unfold budget; omega)), fun m => by
      rw [coeff_map]
      exact ImportedFramework.boundedNum_int ((universal_poly_coeff_nat_abs_le i m).trans_lt (by unfold budget; omega))⟩
  have cd : Fintype.card (Fin n × (Fin N → Fin (s + 1))) + N + 1 ≤ budget s := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold budget
    omega
  have ev (E : Type) [Field E] [Algebra k E] [Algebra Qbar E] (i x) :
      aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k E (a q.1 q.2)) x) (map (Int.castRingHom Qbar) (universalPolynomial N s i)) = aeval x (g i) := by
    rw [ha i, generic_polynomial_eq_sum_monomials]
    simp
  have mem (q : Fin n × (Fin N → Fin (s + 1))) : a q.1 q.2 ∈ IntermediateField.adjoin ℚ t := (am _ _).elim fun α r => r ▸ (d _ (hgSpec _)).2 α
  have hFamilyProp (E : Type) [Field E] [Algebra k E] [Algebra Qbar E] : parameterFiber (range fun i : Fin n => map (Int.castRingHom Qbar) (universalPolynomial N s i)) (fun q => algebraMap k E (a q.1 q.2)) = {x | ∀ i, aeval x (g i) = 0} :=
    Set.ext fun x => forall_mem_range.trans (forall_congr' fun i => by rw [ev])
  obtain ⟨m, hm, η, hEtaSpec, gp⟩ := generic_point_principle_of_framework K _ (fun n => U 9 (ackIterate 19 (100 ^ 4) (n + budget s))) (fun _ _ h => ImportedFramework.uniform_mono le_rfl (ack_iterate_mono le_rfl le_rfl (Nat.add_le_add_right h _)))
    (fun n => ((Nat.le_add_right n _).trans le_ack_iterate).trans (ImportedFramework.le_U _ _)) fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k K (a q.1 q.2)
  have hCoeffBudget : ∀ A ∈ range fun i : Fin n => map (Int.castRingHom Qbar) (universalPolynomial N s i), productCoeff (m + budget s) A := forall_mem_range.2 fun i => (hUniversalPolynomialBound i).mono (Nat.le_add_left _ _)
  replace hEtaSpec := hEtaSpec.mono (Nat.le_add_right m (budget s))
  obtain ⟨r, hr, P, hIsPolynomial, ⟨x, hOrigWitt, xz⟩, hCoeffVanish⟩ := point_bound_of_tuples_and_lattice (m + budget s) K _ N _ η (by omega) hCoeffBudget hEtaSpec (uniform_dominance_transfer (m + budget s) K _ N _ _ (by omega) hCoeffBudget η hEtaSpec
    (gp.lower_left_trace_eq_zero (((b₁ _).trans (ack_iterate_mono (by omega) (by norm_num) le_rfl)).trans (ImportedFramework.le_U _ _)))
    ⟨e, (congrArg (UniformBounds2.GeneralPosition2.Dominates2 e) (hFamilyProp K)).mpr (quarterMin sub hBaseChange dom)⟩)
  have c₂ : Control 19 (100 ^ 3) (m + budget s) (C₂ (m + budget s)) := b₂ _
  have c₁ : Control 19 (100 ^ 3) (m + budget s) N := .pairSub
  have c₀ : Control 19 (100 ^ 3 + 1) (m + budget s) (Fintype.card (Fin n × (Fin N → Fin (s + 1)))) := .pairSub
  have c₃ : Control 19 (100 ^ 4) (m + budget s) (Fintype.card (Fin n × (Fin N → Fin (s + 1))) + r * N + 1) := (Control.succ_of_scale_by_q (b := 1) (c₀.add (Control.mul (hr.trans c₂) c₁))).mono
  have c₄ : Control 19 (100 ^ 4) (m + budget s) (C₂ (m + budget s)) := c₂.mono
  have hLinearApproach : Control 20 6 s (101 ^ 4) := .pow .discriminant_estimates_le_bound .discriminant_estimates_le_bound
  have c₆ : Control 20 10 s (100 ^ 3) := .pow .discriminant_estimates_le_bound .discriminant_estimates_le_bound
  have hBudgetApproach : Control 20 (100 ^ 1) s (ackIterate 19 (100 ^ 3) (m + budget s)) := (bound (budget_linear_approach s) hLinearApproach c₆ (composed_bounds_le_ack_iterate _) (by omega) hm).mono
  exact (congrArg (PointsInBoundedHypersurface _ _) (hFamilyProp k)).mp (points_in_bounded_hypersurface_of_separating_poly hEquivalenceExtension ht mem (fun A v => (hCoeffBudget A v).mono le_ack_iterate) gp c₃ (hIsPolynomial.mono c₄) (hIsPolynomial.1.trans (c₂.trans hBudgetApproach)) hOrigWitt xz hCoeffVanish)
end UniformPoints2.SpecializationBoxBounds.Y
