/- Reading edition
Expresses the squared differential norm as an integral on a cover using local sections and
the derivative of the chosen evaluation coordinate.
-/

import P.GeometricBounds.C.ConnectedCoverOfGenusGapAlgebra
import P.GeometricBounds.L.LocalInversesAndCutOutDomains
import P.GeometricBounds.M.MassAsIntegralOverSections

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials.DifferentialNormInvariance
open LaurentBasics
open Hyperbolic2 (ComplexVec)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type}

private theorem norm_sq_eq_mass_of_cofinite_eval {V : BranchedDomain Y 1} {x : Y → A →ₐ[ℂ] ℂ} {ψ : A}
    (hp : ∀ z ∈ V.Ω, V.p z 0 = x z ψ) (hi : InjOn x V.Ω) (hc : (x '' V.Ω)ᶜ.Finite) (a : A) (D : ℂ[X]) :
    differentialNormSq ψ a D = V.mass2 fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2 := by
  have e : differentialNormSq ψ a D = ∫⁻ ξ : ComplexVec 1, ∑' w : periodPoints2 ψ (ξ 0), ‖w.1 a / D.eval (ξ 0)‖ₑ ^ 2 :=
    ((volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      fun T => ∑' w : periodPoints2 ψ T, ‖w.1 a / D.eval T‖ₑ ^ 2).symm
  rw [e]
  refine lintegral_congr_ae ?_
  have hN : volume ((fun w _ => w ψ : (A →ₐ[ℂ] ℂ) → ComplexVec 1) '' (x '' V.Ω)ᶜ) = 0 := (hc.image _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  have hb : BijOn x (V.stableLead ξ) (periodPoints2 ψ (ξ 0)) := by
    refine ⟨fun z hz => (hp z hz.1).symm.trans (congrFun hz.2 0), hi.mono inter_subset_left, fun w hw => ?_⟩
    have hw' : (fun _ => w ψ) = ξ := funext fun i => by rw [Subsingleton.elim i 0]; exact hw
    obtain ⟨z, hz, rfl⟩ : w ∈ x '' V.Ω := by_contra fun h => hξ ⟨w, h, hw'⟩
    exact ⟨z, ⟨hz, funext fun i => by rw [Subsingleton.elim i 0, hp z hz]; exact hw⟩, rfl⟩
  rw [← (hb.equiv x).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [show x z ψ = ξ 0 from hb.mapsTo z.2]
  rfl

private theorem det_fderiv_eq_deriv_one_dim {F : ComplexVec 1 → ℂ} {t : ℂ} (hF : DifferentiableAt ℂ F fun _ => t) :
    (fderiv ℂ (fun ξ (_ : Fin 1) => F ξ) fun _ => t).det = deriv (fun s => F fun _ => s) t := by
  have h₁ : HasFDerivAt (fun ξ (_ : Fin 1) => F ξ) (ContinuousLinearMap.pi fun _ => fderiv ℂ F fun _ => t) fun _ => t :=
    hasFDerivAt_pi.2 fun _ => hF.hasFDerivAt
  have h₂ : HasDerivAt (fun s => F fun _ => s) (fderiv ℂ F (fun _ => t) fun _ => 1) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun _ => hasDerivAt_id t)
  rw [h₁.fderiv, h₂.deriv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_unique,
    LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
  congr 1
  ext i
  simp [Subsingleton.elim i default]

variable [TopologicalSpace Y] {U : BranchedDomain Y 1} {x : Y → A →ₐ[ℂ] ℂ} {φ : A}

private theorem id_is_covering_of_degree_one : U.IsCoveringOfDegree id 1 :=
  ⟨fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, trivial, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun z _ => encard_singleton z⟩

private theorem IsEvaluationCover.indep_singleton_of_order_neg (H : IsEvaluationCover φ U x) {ψ : A} (hψ : ψ.1.order < 0) :
    U.Indep (fun (_ : Fin 1) z => x z ψ) fun _ => 1 := by
  intro Q hQ
  have ev : ∀ t : ℂ, (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]).eval t = MvPolynomial.eval (fun _ => t) Q := fun t => by
    rw [← coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hq : (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]) ≠ 0 := fun h => hQ <| MvPolynomial.funext fun ξ => by
    rw [show ξ = fun _ => ξ 0 from funext fun i => by rw [Subsingleton.elim i 0], ← ev, h, eval_zero, map_zero]
  obtain ⟨z, hz, h⟩ := H.exists_ne_zero _ (aeval_ne_zero_of_neg_order hψ hq)
  exact ⟨z, hz, one_ne_zero, by simpa only [div_one, ← ev, ← algHom_aeval_eq_eval] using h⟩

def IsLocalSectionFamily (U : BranchedDomain Y 1) (σ : Y → ComplexVec 1 → Y) : Prop :=
  ∀ z ∈ U.Ω, ∃ O, U.IsLocalSection O (σ z) ∧ U.p z ∈ O ∧ σ z (U.p z) = z

theorem IsEvaluationCover.differential_mass_eq_chart_deriv_mass (L : BoxEstimates) (H : IsEvaluationCover φ U x) {σ : Y → ComplexVec 1 → Y} (hσ : IsLocalSectionFamily U σ)
    {ψ : A} (hψ : ψ.1.order < 0) (a : A) {D : ℂ[X]} (hD : D ≠ 0) : differentialNormSq ψ a D =
      U.mass2 fun z => ‖deriv (fun s => x (σ z fun _ => s) ψ) (U.p z 0) * (x z a / D.eval (x z ψ))‖ₑ ^ 2 := by
  have hU := H.smooth_chart
  obtain ⟨V, J, hV, hp⟩ := (L.extensionBound2 1 Y U _ hU (H.hData27 (aeval ψ D))
    (H.exists_ne_zero _ (aeval_ne_zero_of_neg_order hψ hD))).2 _ _ (fun _ => H.hData27 ψ) (ChartCover2.regular_const 1)
      (H.indep_singleton_of_order_neg hψ)
  simp only [div_one, algHom_aeval_eq_eval] at hp
  have hVU : V.Ω ⊆ U.Ω := ChartCover2.omega_subset_of_scaled_auto hV
  have hc : ∀ y : A, ContinuousOn (fun z => x z y) V.Ω := fun y =>
    ((L.hAddition3 1 Y U hU.1).2.2.2.2.2.1 _ (H.hData27 y).1).mono hVU
  have hfin : (x '' V.Ω)ᶜ.Finite := by
    obtain ⟨-, ⟨z₀, hz₀⟩, ⟨h, hh, hhSpec, -⟩, -⟩ := hV
    refine (H.cofinite.union ((H.finite_zero_set_of_ne_zero h hh ⟨z₀, hhSpec.subset hz₀⟩).image x)).subset fun w hw => ?_
    by_cases hw' : w ∈ x '' U.Ω
    · obtain ⟨z, hz, rfl⟩ := hw'
      exact Or.inr ⟨z, ⟨hz, by_contra fun h0 => hw ⟨z, hhSpec.superset ⟨hz, h0⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl hw'
  have hg : ContinuousOn (fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2) V.Ω := (ENNReal.continuous_pow 2).comp_continuousOn
    ((hc a).div (D.continuous.comp_continuousOn (hc ψ)) fun z hz => (hp z hz).1).enorm
  rw [norm_sq_eq_mass_of_cofinite_eval (fun z hz => (hp z hz).2.2 0) (H.injOn.mono hVU) hfin]
  refine (((L.change 1 Y U V J hU hV).2.2.2 Y id 1 id_is_covering_of_degree_one).2.2.2.1 _ hg).trans ?_
  refine ChartCover2.mass_congr_off_null_image (U := U) (ChartCover2.volume_image_autoDomain_compl_null L.hAddition3 hU hV) fun z hz => ?_
  have hzV : z ∈ V.Ω := by_contra fun h => hz.2 ⟨hz.1, h⟩
  obtain ⟨O, hO, hEvalMem, hSigmaEq⟩ := hσ z hz.1
  have hBound := hV.2.2.2.2.2.2 O (σ z) hO _ hEvalMem (hSigmaEq.symm ▸ hzV)
  have hCompEq : V.p ∘ σ z =ᶠ[𝓝 (U.p z)] fun ξ _ => x (σ z ξ) ψ := by
    have := ChartCover2.tendsto_section_nhds_within hO hEvalMem
    rw [hSigmaEq] at this
    filter_upwards [this (ChartCover2.autoDomain_mem_nhdsWithin L.hAddition3 hU.1 hV hzV)] with ξ hξ
    exact funext (hp _ hξ).2.2
  have hd := ((H.hData27 ψ).1 O _ hO).differentiableAt (hO.1.mem_nhds hEvalMem)
  have hpz : U.p z = fun _ => U.p z 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hCompEq.fderiv_eq, hSigmaEq] at hBound
  rw [hpz] at hBound hd
  simp only [id, ← hBound, enorm_mul, mul_pow]
  rw [det_fderiv_eq_deriv_one_dim (F := fun ξ => x (σ z ξ) ψ) hd]

end ArithmeticCore.MilnorWood2.FiltrationDifferentials.DifferentialNormInvariance
