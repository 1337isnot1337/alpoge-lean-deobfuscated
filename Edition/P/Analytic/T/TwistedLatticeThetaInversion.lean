/- Reading edition
Establishes a theta inversion formula for a periodic bounded weight on a fractional ideal,
transforming the twisted theta sum into one over the trace dual with a normalized finite
Fourier transform.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.M.MixedSpaceFourierTransform
import P.Analytic.L.LatticeSumOverCosets
import P.Analytic.F.FractionalIdealIndexNorm
import P.Analytic.T.ThetaKernelGaussianBound
import P.Analytic.M.MixedSpaceGaussianFourierTransform
import P.Analytic.T.TracePairingEmbeddingFormulas
import P.Analytic.P.PoissonSummationFractionalIdeal

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma gaussian_bound_mono {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have hCNonneg : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) hCNonneg
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma summable_mul_bounded {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma covolume_factor_rewrite (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have hAbsNormCastNeZero : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hSqrtDiscrCastNeZero : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have hHalfPowCastNeZero : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at hHalfPowCastNeZero ⊢
  field_simp

theorem twisted_theta_inversion (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hMLeLambda : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    thetaSeries2 (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        thetaSeries2 (traceDual2 (M : Set K))
          (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have hSetAux : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      thetaSeries2 S u A y' = ∑' a : S, u a * FourierTransform2.mixedGaussian K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold thetaSeries2
    refine tsum_congr fun a ↦ ?_
    rw [FourierTransform2.thetaKernel_mixedEmbedding, mul_assoc]
  rw [hSetAux, hSetAux]
  set latticeGroup : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with hRegAux
  set HeightFiniteness : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with hMLe7
  obtain ⟨hfin, hnorm⟩ := FourierTransform2.absNorm_eq_index_mul_absNorm_of_le Λ M hΛ hM hMLeLambda
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with hFDef
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := FourierTransform2.mixedGaussian K A y with hg
  set g' := FourierTransform2.mixedGaussian K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, FourierTransform2.mixedFourierTransform K g b = κ * g' b := fun b ↦ FourierTransform2.fourier_weighted_gaussian_eq A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := FourierTransform2.thetaKernel_gaussian_bound A y hy
  obtain ⟨cOne, c2, hCOne, h2⟩ := FourierTransform2.thetaKernel_gaussian_bound A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖FourierTransform2.mixedFourierTransform K g z‖ ≤ (‖κ‖ * cOne) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 hCOne
  have hgd := gaussian_bound_mono g C1 c1 (max C1 (‖κ‖ * cOne)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have hGaussianDecay := gaussian_bound_mono (FourierTransform2.mixedFourierTransform K g) (‖κ‖ * cOne) c2 (max C1 (‖κ‖ * cOne)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    FourierTransform2.poisson_summation_fractionalIdeal N hN g (FourierTransform2.continuous_thetaKernel A y) _ _ hc hgd hGaussianDecay r
  let latticeEquiv : latticeGroup ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let subLatticeEquiv : HeightFiniteness ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have hWeightedSummable : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    summable_mul_bounded _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : latticeGroup ↦ w a * g (mixedEmbedding K a) := by
    have := (latticeEquiv.summable_iff).2 hWeightedSummable
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : latticeGroup, w a * g (mixedEmbedding K a) :=
    (latticeEquiv.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have hSubgroupLe : HeightFiniteness ≤ latticeGroup := fun x hx ↦ hMLeLambda hx
  have hC := FourierTransform2.tsum_eq_finsum_quotient_tsum latticeGroup HeightFiniteness hSubgroupLe hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set covolume2 : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with hRewrite8
  have hinner : ∀ r : latticeGroup ⧸ HeightFiniteness.addSubgroupOf latticeGroup,
      ∑' m : HeightFiniteness, w (((Quotient.out r : latticeGroup) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : latticeGroup) : K) + m)) =
        ∑' b : traceDual2 (M : Set K), w ((Quotient.out r : latticeGroup) : K) * covolume2⁻¹ *
          (FourierTransform2.mixedFourierTransform K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : latticeGroup) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : latticeGroup) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : HeightFiniteness, w ((Quotient.out r : latticeGroup) : K) *
            g (mixedEmbedding K (((Quotient.out r : latticeGroup) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : latticeGroup) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : latticeGroup) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (latticeGroup ⧸ HeightFiniteness.addSubgroupOf latticeGroup) := Fintype.ofFinite _
  have hCosetSpec : ∀ r ∈ (Finset.univ : Finset (latticeGroup ⧸ HeightFiniteness.addSubgroupOf latticeGroup)),
      Summable fun b : traceDual2 (M : Set K) ↦ w ((Quotient.out r : latticeGroup) : K) * covolume2⁻¹ *
          (FourierTransform2.mixedFourierTransform K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : latticeGroup) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (summable_mul_bounded (fun b : traceDual2 (M : Set K) ↦ FourierTransform2.mixedFourierTransform K g (mixedEmbedding K b))
      (fun b : traceDual2 (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : latticeGroup) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum hCosetSpec]
  have key : covolume2⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (latticeGroup ⧸ HeightFiniteness.addSubgroupOf latticeGroup) : ℕ) : ℂ)⁻¹ := by
    rw [hRewrite8, hκ]
    exact covolume_factor_rewrite Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold normalizedFourierTransform
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : latticeGroup) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : latticeGroup) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end HeckeAnalysis

end Deduction2
