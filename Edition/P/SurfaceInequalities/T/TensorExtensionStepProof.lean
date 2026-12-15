/- Reading edition
Proves the tensor extension step, transferring global consistency data for a curve
extension to valuation-theoretic frame reduction data over a larger algebraically closed
field.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.V.ValuationClosureAndBudgetLemmas
import P.SurfaceInequalities.T.TensorValuationBaseChange
import P.SurfaceInequalities.L.LocalDropGenericPointRescaling

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

open LocalDropAssembly.LogarithmicDataOfExtension budget7 in
theorem logarithmic_data_of_extension_inputs : LogarithmicDataOfExtensionInputs := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n N d d' hN hA hF s π κ' ν' hν hle hκ hBound
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := o.k.nonempty_scaled_point hB
  have hd : PreservesConstantsAndValuation E n d := (hF b₀).adm
  obtain ⟨⟨hGen, -⟩, hH⟩ := o.poleDivisor L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hd
  have hc : ∀ (b : NormalizedPlace L t) (V : ValuationSubring K), BogomolovMiyaokaYauTheory.IsUnitBounded b.1 V →
      BogomolovMiyaokaYauTheory.IsUnitBounded b.1 (V.comap (algebraMap F K)) := fun b V hV a ha => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hV a ha
  have hBudgetPow : ∀ V, divisorValue ((1 / N : ℚ) • generatorDefectDivisor t K E d) V ^ N = divisorValue (generatorDefectDivisor t K E d) V := fun V => by
    rw [← budget_nsmul, smul_smul, mul_one_div_cancel (by exact_mod_cast hN.ne'), one_smul]
  have top : ∀ V : ValuationSubring K, divisorValue (localSelection (algebraMap F K ∘ fun i : d => i.1.g.2)) V =
      d.sup fun i => V.valuation (algebraMap F K i.g.2) := fun V => by
    obtain ⟨σ, -, h1, h2⟩ := exists_sup_witness_comap V (algebraMap F K) d fun i => i.g.2
    rw [h2, generalPosition_iff_valuation_eq.1 (general_position_of_sup_valuation o.gen V d (fun i => i.g.2) hg0 h1.symm)]
  have key : ∀ (V : ValuationSubring K) (u x : F), (V.comap (algebraMap F K)).valuation u = supScalarValuation d _ →
      supSecondValuation d _ ^ 3 * baseValuationPower t E _ = (V.comap (algebraMap F K)).valuation (x * u) ^ 3 *
        E.l.sup (V.comap (algebraMap F K)).valuation →
      divisorValue (generatorDefectDivisor t K E d) V * V.valuation (algebraMap F K x) = 1 := by
    intro V u x hu heq
    obtain ⟨σ, -, h1, h2⟩ := exists_sup_witness_comap V (algebraMap F K) d fun i => i.g.2
    obtain ⟨a, -, h3, -⟩ := exists_sup_witness_comap V (algebraMap F K) E.l fun q => q
    obtain ⟨τ, -, h5, hTauSpec⟩ := exists_sup_witness_comap V (algebraMap F K) {1, algebraMap Ω F t} fun q => q
    simp only [Finset.sup_insert, Finset.sup_singleton, map_one, ← IsScalarTower.algebraMap_apply] at h5 hTauSpec
    rw [supSecondValuation, baseValuationPower, h1, h5, show E.l.sup _ = _ from h3, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      comap_valuation_eq_iff3] at heq
    have hBudgetCube : divisorValue (c1_2 t K E) V ^ 3 = V.valuation (algebraMap F K a) / V.valuation (algebraMap F K τ) ^ E.k := by
      rw [← budget_nsmul, c1_2, smul_smul, generalPosition_iff_valuation_eq.1 (general_position_of_sup_valuation o.gen V E.l (fun q => q) hGen h3.symm), ← hTauSpec, ← divisorValue_genericFiber_eq_max,
        ← budget_nsmul, ← budget_sub]
      norm_num
    have n1 := budget_ne_zero (localSelection (algebraMap F K ∘ fun i : d => i.1.g.2)) V
    have hValuation := budget_ne_zero (eval2 K t) V
    rw [top, h2] at n1
    rw [divisorValue_genericFiber_eq_max, hTauSpec] at hValuation
    refine pow_left_injective2 three_ne_zero ?_
    rw [generatorDefectDivisor, budget_sub, divisorValue_add, top, h2, hCompatR2, ← generalPosition_iff_valuation_eq.1 (general_position_of_sup_valuation o.gen V d (fun i => i.s) hs0 hu), mul_pow, div_pow,
      mul_pow, hBudgetCube]
    simp only [map_mul, map_pow, mul_pow] at heq
    field_simp
    rw [mul_comm (_ ^ E.k), heq]
    ac_rfl
  let T : SubFamily F ρ →+ SubFamily K s := (GeneratorTransferWithFiberShift.matrixLift π).toAddMonoidHom.comp (baseChangeSubFamily F K ρ)
  have hu : ∀ e, T (up F e) = up K (π *ᵥ e) := fun e => by
    have := baseChange_smul_up (K := K) (1 : F) e
    rw [one_smul, map_one, one_smul] at this
    exact (congrArg (GeneratorTransferWithFiberShift.matrixLift π) this).trans (GeneratorTransferWithFiberShift.matrixMap_up_eq_up_mulVec π e)
  refine ⟨effective_iff_exists_valuation_le.2 ⟨1, one_ne_zero, fun V hV => ?_⟩, (hNegS d).image (π *ᵥ ·), (auxiliaryImage d).image T, (auxiliaryImage d').image T,
    d.image fun i => algebraMap F K i.φ, hν, hBound, hN, fun b V hV => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (o.projectiveIndex.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, z, m, p, l, -, -, h1, h2, -, -, hl⟩ := (hF b).span5 _ (hc b V hb)
    rw [map_one, ← key V u x h1 h2]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hl.mem7)
  · obtain ⟨u, x, z, m, p, l, -, -, h1, h2, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := (hF b).span5 _ (hc b V hV)
    obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) hN
    obtain ⟨θ, hθ⟩ := exists_generalPosition (c1_2 t K E) V
    have hKey := key V u x h1 h2
    have hGeneralPos : RepresentsDivisorValuation (hCompatR2 K d) V (algebraMap F K u) := general_position_of_sup_valuation o.gen V d (fun i => i.s) hs0 h1
    refine ⟨1 * algebraMap F K u, θ, X, algebraMap F K z, algebraMap F K m, π *ᵥ p, T l, by rwa [one_mul], hθ,
      generalPosition_iff_valuation_eq.2 (pow_left_injective2 hN.ne' ?_), hle b p hp, ⟨c, _, Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.mulVec_smul]⟩,
      ?_, ?_⟩
    · rw [← map_pow, hX, budget_neg, inv_pow, hBudgetPow]
      exact eq_inv_of_mul_eq_one_right hKey
    · rw [generatorDefectDivisor, budget_sub, divisorValue_add, div_mul_eq_mul_div, div_eq_one_iff_eq (budget_ne_zero _ _), top] at hKey
      rw [auxiliaryImage, Finset.image_image, Finset.sup_image, hX, one_mul, map_mul, map_mul, generalPosition_iff_valuation_eq.1 hGeneralPos, generalPosition_iff_valuation_eq.1 hθ, hKey]
      rfl
    · rw [hX, ← hu]
      refine hl.map (algebraMap F K) (fun _ h => h) T (fun a w => by simp [T, baseChangeSubFamily_smul]) (fun _ => rfl)
        (fun g => (GeneratorTransferWithFiberShift.rho_matrixMap_of_vecMul_eq π hκ _).trans (contract_pair_map E.κ g)) 1 ?_ ?_
        (fun g hg => by rw [scaled_span_one]; exact Submodule.subset_span (by simpa using hg)) (by rw [scaled_span_one, Finset.coe_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, hle b e he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by ext <;> simp [logDerivativePair, hA]⟩
  · refine cofinite_mono (o.comparison8 L Ω F t hB hg ρ r E η ξ hE n d hd) fun b hb V hV => ?_
    obtain ⟨u, hu⟩ := (V.comap (algebraMap F K)).valuation_surjective (supScalarValuation d _)
    have := key V u 1 hu (by rw [one_mul, hu]; exact (hb.2.2.2.2 _ (hc b V hV)).2.2)
    exact generalPosition_iff_valuation_eq.2 (pow_left_injective2 hN.ne' (by rw [hBudgetPow]; simpa using this.symm))

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
