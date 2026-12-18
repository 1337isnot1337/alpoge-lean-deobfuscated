/- Reading edition
Bounds the sum over chart fibres of theta coordinate data by combining a fundamental
domain for the period cell with quasi-periodicity of theta functions.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria
import P.AbelianHeights.T.ThetaQuotientPointEvaluation
import P.AbelianHeights.T.ThetaSeriesMeasureTheory
import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory MvPolynomial Filter Topology ThetaFunctionFieldEvaluation

theorem theta_chart_fiber_sum_bound : thetaChartFiberSumBoundOfInputs := by
  intro hshift hPrev g M hM L _ F _ _ ρ s τ σ ε m hGeneric6 hFinal
  obtain ⟨hτ, hε, hKer, hRange, himage, hsep⟩ := hGeneric6
  have hCoeffRep := map_base_variable_ne_zero hM hKer hε m
  set coeffF : F := ((m.coeff : thetaFunctionField hM ρ) : F) with hFSpec
  set coordF : Fin g → F := fun j => ((m.coord j : thetaFunctionField hM ρ) : F) with hxF
  set U := thetaFractionDomain s τ σ ε ρ coeffF ∩ ⋂ j, thetaFractionDomain s τ σ ε ρ (coordF j) with hU
  set mapU : (Fin g → ℂ) → Fin g → ℂ := fun u j => thetaFractionEval s τ σ ε ρ (coordF j) u with hDep
  set H := thetaFractionEval s τ σ ε ρ coeffF with hH
  have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L ×
      MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r : thetaFunctionField hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
    intro r
    obtain ⟨d, A, B, -, -, hB, hr, -⟩ := hFinal.2 (r : thetaFunctionField hM ρ) r.2
    exact ⟨(A, B), hB, hr⟩
  have hAeMem : ∀ r : m.ring,
      ∀ᵐ u, u ∈ thetaFractionDomain s τ σ ε ρ ((r : thetaFunctionField hM ρ) : F) := by
    intro r
    obtain ⟨⟨A, B⟩, hB, hr⟩ := hrep r
    filter_upwards [theta_eval_ne_zero_ae_of_map_ne_zero hτ hKer hB] with u hu
    exact ⟨(A, B), hB, hr, hu⟩
  have hDiffOn : DifferentiableOn ℂ mapU U := differentiableOn_pi.2 fun j u hu =>
    (differentiable_at_theta_fraction_eval hτ hKer (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  refine ⟨U, mapU, H, ?_, ?_, hDiffOn, ?_, ?_, ?_, ?_⟩
  · exact (is_open_theta_fraction_domain hτ _).inter (isOpen_iInter_of_finite fun j => is_open_theta_fraction_domain hτ _)
  · have haeMem : ∀ᵐ u, u ∈ U := by
      filter_upwards [hAeMem m.coeff, ae_all_iff.2 fun j => hAeMem (m.coord j)] with u h1 h2
      exact ⟨h1, Set.mem_iInter.2 h2⟩
    exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 haeMem)
  · exact fun u hu => (differentiable_at_theta_fraction_eval hτ hKer hu.1).differentiableWithinAt
  · obtain ⟨fCoeff, hQf, hf⟩ := exists_denominator_eventually_eq_evaluation hτ hKer (hrep m.coeff)
    choose hQRep hQx hx using fun j => exists_denominator_eventually_eq_evaluation hτ hKer (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [modelJacobianFunction, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose homLift homLiftSpec hHomSpec using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      exists_period_representative_of_hom hM hτ hshift hPrev hKer hRange himage hFinal hCoeffRep φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ periodParallelotope τ M ∧ mapU u = z} := fun φ =>
      ⟨homLift φ, ⟨⟨(hHomSpec φ m.coeff).1, Set.mem_iInter.2 fun j => (hHomSpec φ (m.coord j)).1⟩, homLiftSpec φ⟩,
        funext fun j => (hHomSpec φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : homLift φ₁ = homLift φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(hHomSpec φ₁ r).2, (hHomSpec φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(hHomSpec φ m.coeff).2]
  · obtain ⟨T, hT⟩ := m.ringFinitelyGenerated
    have hgen : ∀ k : (T : Set (thetaFunctionField hM ρ)),
        ∃ Q : MvPolynomial (ThetaCharacteristic g M) L,
          (∀ᵐ u, evalThetaPolynomial s τ σ ε Q u ≠ 0) ∧ ∀ u, evalThetaPolynomial s τ σ ε Q u ≠ 0 →
            u ∈ thetaFractionDomain s τ σ ε ρ ((k : thetaFunctionField hM ρ) : F) := by
      intro k
      have hk : (k : thetaFunctionField hM ρ) ∈ m.ring := hT ▸ Algebra.subset_adjoin k.2
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := hFinal.2 k hk
      exact ⟨B, theta_eval_ne_zero_ae_of_map_ne_zero hτ hKer hB, fun u hu => ⟨(A, B), hB, hr, hu⟩⟩
    choose Q hQ hQNonzero using hgen
    choose R hR hRStep using fun c : ThetaCharacteristic g M =>
      exists_denominator_eventually_eq_evaluation (σ := σ) (ε := ε)
        (k := ρ (X c) / ρ (X (zeroCharacteristic hM)))
        hτ hKer ⟨(X c, X (zeroCharacteristic hM)), hCoeffRep, rfl⟩
    obtain ⟨Z, hZNull, hZSep⟩ := hsep
    have hAeNonzero : ∀ᵐ u, (∀ k, evalThetaPolynomial s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, evalThetaPolynomial s τ σ ε (R c) u ≠ 0 := by
      filter_upwards [ae_all_iff.2 hQ, ae_all_iff.2 hR] with u h1 h2
      exact ⟨h1, h2⟩
    set N : Set (Fin g → ℂ) := {u | ¬((∀ k, evalThetaPolynomial s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, evalThetaPolynomial s τ σ ε (R c) u ≠ 0)} ∪ Z with hN
    have hNullN : volume N = 0 := measure_union_null (ae_iff.1 hAeNonzero) hZNull
    have hGeneric6 : ∀ u ∉ N, (∀ k, evalThetaPolynomial s τ σ ε (Q k) u ≠ 0) ∧
        ∀ c, evalThetaPolynomial s τ σ ε (R c) u ≠ 0 := by
      intro u hu
      by_contra h
      exact hu (Set.mem_union_left Z h)
    have hreg : ∀ u ∉ N, ∀ r : m.ring,
        u ∈ thetaFractionDomain s τ σ ε ρ ((r : thetaFunctionField hM ρ) : F) := by
      intro u hu r
      have hr : (r : thetaFunctionField hM ρ) ∈ Algebra.adjoin L (T : Set _) := by
        rw [hT]
        exact r.2
      exact mem_domain_of_mem_adjoin hKer (fun k hk => hQNonzero ⟨k, hk⟩ u ((hGeneric6 u hu).1 ⟨k, hk⟩))
        hr
    have hVolZero : volume (mapU '' (N ∩ U)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((hDiffOn.mono Set.inter_subset_right).restrictScalars ℝ)
        (measure_mono_null Set.inter_subset_left hNullN)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hVolZero] with z hz
    have hnot : ∀ u : {u // u ∈ U ∩ periodParallelotope τ M ∧ mapU u = z}, u.1 ∉ N :=
      fun u hu => hz ⟨u.1, ⟨hu, u.2.1.1⟩, u.2.2⟩
    let ψ : {u // u ∈ U ∩ periodParallelotope τ M ∧ mapU u = z} →
        {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} :=
      fun u => ⟨evalRingHom3 hKer m u.1 (hreg u.1 (hnot u)),
        evalRingHom_comp_algebraMap hKer m u.1 _, fun j => congrFun u.2.2 j⟩
    have hinj : Function.Injective ψ := by
      intro u₁ hu1_2 h
      have hφ := congrArg Subtype.val h
      by_contra hNonzero
      have hne' : u₁.1 ≠ hu1_2.1 := fun h' => hNonzero (Subtype.ext h')
      obtain ⟨c, hc⟩ := hZSep u₁.1 ⟨u₁.2.1.2, fun h' => hnot u₁ (Or.inr h')⟩
        hu1_2.1 ⟨hu1_2.2.1.2, fun h' => hnot hu1_2 (Or.inr h')⟩ hne'
      apply hc
      rw [(hRStep c u₁.1 ((hGeneric6 u₁.1 (hnot u₁)).2 c)).eq_of_nhds,
        (hRStep c hu1_2.1 ((hGeneric6 hu1_2.1 (hnot hu1_2)).2 c)).eq_of_nhds]
      exact congrArg (fun φ : m.ring →+* ℂ => φ ⟨thetaRatio2 hM ρ c, hFinal.1 c⟩) hφ
    refine le_trans (le_of_eq (tsum_congr fun u => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2)
    rfl

end ArithmeticCore.AbelianHeights2
