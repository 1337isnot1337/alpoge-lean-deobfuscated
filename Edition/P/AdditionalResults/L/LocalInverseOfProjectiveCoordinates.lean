/- Reading edition
Proves basic proportionality identities and constructs a local analytic left inverse for
normalized projective coordinates, establishing discreteness of the additive map’s kernel.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.B.BaseChangeAndAlgebraicMatrices
import P.AdditionalResults.P.ProjectiveEmbeddingAndDiscreteKernel
import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives

namespace ThetaFunctions.Coordinates5

open Hypotheses Matrix Complex Filter Topology Polynomial
open Model4 (IsProportional)
variable {ν ν' ι A A' : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [AddCommGroup A] [AddCommGroup A']
  {π : (ν → ℂ) →+ A} {π' : (ν' → ℂ) →+ A'} {f : (ν → ℂ) → ι → ℂ} {P : ℂ × ℂ} {ψ α : ℂ × ℂ → A}
  {σ : RingAut ℂ}

omit [Fintype ι] in
theorem proportional_symm3 {x y : ι → ℂ} (h : IsProportional x y) : IsProportional y x := by
  obtain ⟨c, c0, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [smul_smul, inv_mul_cancel₀ c0, one_smul]⟩

omit [Fintype ι] in
theorem proportional_trans3 {x y z : ι → ℂ} (h : IsProportional x y) (k : IsProportional y z) : IsProportional x z := by
  obtain ⟨c, c0, rfl⟩ := h
  obtain ⟨d, d0, rfl⟩ := k
  exact ⟨c * d, mul_ne_zero c0 d0, by rw [smul_smul]⟩

omit [Fintype ι] in
theorem normalized_eq_of_proportional {x y : ι → ℂ} (h : IsProportional x y) (i : ι) : (x i)⁻¹ • x = (y i)⁻¹ • y := by
  obtain ⟨c, c0, rfl⟩ := h
  rw [smul_smul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ c0, mul_one]

theorem exists_analytic_normalized_left_inv (h : CoordinateRankEmbedding π f) (z₀ : ν → ℂ) : ∃ (i : ι) (G : (ι → ℂ) → ν → ℂ), f z₀ i ≠ 0 ∧
    AnalyticAt ℂ G ((f z₀ i)⁻¹ • f z₀) ∧ ∀ᶠ z in 𝓝 z₀, G ((f z i)⁻¹ • f z) = z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne z₀)
  replace hi : f z₀ i ≠ 0 := hi
  have hFAnalytic : AnalyticAt ℂ f z₀ :=
    Transcendence.K.analyticOnNhd_of_differentiableOn2 isOpen_univ h.diff.differentiableOn z₀ trivial
  have hCoordAnalytic : AnalyticAt ℂ (fun z => f z i) z₀ := analyticAt_pi_iff.1 hFAnalytic i
  obtain ⟨ch, hch⟩ : ∃ ch : (ν → ℂ) → ι → ℂ, ch = fun z => (f z i)⁻¹ • f z := ⟨_, rfl⟩
  have ac : AnalyticAt ℂ ch z₀ := hch ▸ (hCoordAnalytic.inv hi).smul hFAnalytic
  have ev : f =ᶠ[𝓝 z₀] fun z => f z i • ch z := by
    filter_upwards [hCoordAnalytic.continuousAt.eventually_ne hi] with z hz
    rw [hch, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have d := (hCoordAnalytic.differentiableAt.hasFDerivAt.fun_smul ac.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ev
  have inj : LinearMap.ker (fderiv ℂ ch z₀ : (ν → ℂ) →ₗ[ℂ] ι → ℂ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    replace ht : fderiv ℂ ch z₀ t = 0 := ht
    refine h.hFderivInj z₀ t (fderiv ℂ (fun z => f z i) z₀ t * (f z₀ i)⁻¹) ?_
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ht, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply]
    rw [hch, smul_smul]
  obtain ⟨L₀, hL⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  let L := LinearMap.toContinuousLinearMap L₀
  have hLChAnalytic : AnalyticAt ℂ (L ∘ ch) z₀ := (L.analyticAt _).comp ac
  have hLChDeriv : HasFDerivAt (L ∘ ch) (ContinuousLinearEquiv.refl ℂ (ν → ℂ) : (ν → ℂ) →L[ℂ] ν → ℂ) z₀ := by
    refine (L.hasFDerivAt.comp z₀ ac.differentiableAt.hasFDerivAt).congr_fderiv ?_
    ext1 t
    exact LinearMap.congr_fun hL t
  have hLChSmooth : ContDiffAt ℂ ⊤ (L ∘ ch) z₀ := hLChAnalytic.contDiffAt
  have n0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨i, hLChSmooth.localInverse hLChDeriv n0 ∘ L, hi, ?_, ?_⟩
  · have := (hLChSmooth.to_localInverse hLChDeriv n0).analyticAt
    refine AnalyticAt.comp ?_ (L.analyticAt _)
    convert this using 1
    rw [hch]; rfl
  · have := (hLChSmooth.hasStrictFDerivAt' hLChDeriv n0).eventually_left_inverse
    subst hch
    exact this

theorem CoordinateRankEmbedding.eventually_at_zero (h : CoordinateRankEmbedding π f) : HasDiscreteKernel π := by
  obtain ⟨i, G, -, -, e⟩ := exists_analytic_normalized_left_inv h 0
  refine eventually_nhdsWithin_iff.2 (e.mono fun z hz z0 p => z0 ?_)
  rw [normalized_eq_of_proportional ((h.inj z 0).2 (by rw [p, map_zero])) i, e.self_of_nhds] at hz
  exact hz.symm

end ThetaFunctions.Coordinates5
