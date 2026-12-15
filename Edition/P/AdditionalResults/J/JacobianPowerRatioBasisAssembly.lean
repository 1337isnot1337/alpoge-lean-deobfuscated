/- Reading edition
Combines a bounded section span principle with existence of modular polynomials to
establish a statement providing derivations, Eisenstein-type data and Möbius relations
attached to a chosen coordinate configuration.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.L.LayeredAnalyticCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

open Filter Topology MvPolynomial EffectiveModularRelations.B
open ModularFiniteness.Z (EntrywiseAnalyticAt OpenUnitInterval)

noncomputable section

theorem effective_relation_of_inputs : boundedSectionSpan → ExistsFrobFrameOperator → LogarithmExistence := by
  intro hE hΦ
  unfold LogarithmExistence
  intro n k x J T1 I hP
  classical
  obtain ⟨z, hzMem, hj, hrel, hcst, hzSpec⟩ := exists_analytic_family_of_setup hΦ k x J T1 I hP
  choose! o c0 c1 c2 finiteness_branch_of_auxiliary_results ho hmo using hzSpec
  have hdom : IsDomain EntrywiseAnalyticAt := ModularFiniteness.Z.GermAnalyticFoundations.analytic_domain_holds
  have hZInput : ModularFiniteness.Z.AnalyticFractionDerivation := ModularFiniteness.Z.GermAnalyticFoundations.analytic_fraction_derivation_holds
  obtain ⟨fracMap, hD0, hDomSpec⟩ := @hZInput hdom
  obtain ⟨s0⟩ : Nonempty OpenUnitInterval := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let coeffVec : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, finiteness_branch_of_auxiliary_results i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing EntrywiseAnalyticAt) (LayeredIndex n) Empty (generatorFamily2 z hzMem coeffVec)
    (fun j => fracMap (generatorFamily2 z hzMem coeffVec j)) Empty.elim hP.left_independent_input_proof fun G hG => by rw [← derivation_aeval_sum3 fracMap _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing EntrywiseAnalyticAt) = generatorFamily2 z hzMem coeffVec j := fun j => (hy j).1
  have hLPrimeEq : ∀ j, (l' j : FractionRing EntrywiseAnalyticAt) = fracMap (generatorFamily2 z hzMem coeffVec j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (optionIndex q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (jRelation_transfer_iff z hzMem coeffVec hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨ramanujan_system_of_derivation z hzMem coeffVec fracMap hD0 φ D y' l' hy1 hLPrimeEq hD s0 i, (derivation_zero_iff_const z hzMem coeffVec fracMap hDomSpec φ D y' l' hLPrimeEq hD i).trans (hcst i),
        derivation_const_coord_eq_zero z hzMem coeffVec fracMap φ D y' l' hLPrimeEq hD i, fun hi =>
          ⟨ho i hi, mobius_relation_transfer z hzMem coeffVec φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end EffectiveModularRelations
