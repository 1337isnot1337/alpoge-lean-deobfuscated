/- Reading edition
Combines lattice coordinates, trace dual bases, and torus Poisson summation to prove
Poisson summation for shifted fractional ideals in the mixed space, with the covolume and
trace-dual lattice appearing.
-/

import Mathlib
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.M.MixedSpaceFourierTransform
import P.Analytic.T.TorusPoissonSummation
import P.Analytic.G.GaussianDecayLatticeSummability
import P.Analytic.L.LatticeCoordinateFourierIntegral
import P.Analytic.T.TraceDualIntegerCoordinates
import P.Analytic.T.TracePairingEmbeddingFormulas

namespace Deduction2.HeckeAnalysis.FourierTransform2

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem integrable_of_gaussian_bound (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
    (hc : 0 < c) (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) : Integrable g := by
  have h : Integrable (fun z : mixedSpace K ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (mixedSpace K))
      (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_sq hc
      (s := ((Module.finrank ℝ (mixedSpace K) - 1 : ℕ) : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (mixedSpace K) - 1); linarith)
    refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact (h.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ hgd)

private theorem tracePairing_comm (x y : mixedSpace K) : mixedPairing K x y = mixedPairing K y x := by
  unfold mixedPairing
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (x.2 _)]

private theorem tracePairing_zero_left (y : mixedSpace K) : mixedPairing K 0 y = 0 := by
  simp [mixedPairing]

private theorem injective_int_combination {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def intCoordsEquiv {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ injective_int_combination v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem intCoordsEquiv_apply {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((intCoordsEquiv v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem mem_fractionalIdeal_iff_int_combination (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem mixedEmbedding_int_combination {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem trace_basis_mul_dual_combination {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, mul_smul_comm, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def coordLinearMap {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

private theorem coordLinearMap_apply {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    coordLinearMap w t = ∑ j, t j • w j := rfl

theorem poisson_summation_fractionalIdeal (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (hGaussianDecay : ∀ z, ‖mixedFourierTransform K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : Deduction2.HeckeAnalysis.traceDual2 (M : Set K) ↦ mixedFourierTransform K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : Deduction2.HeckeAnalysis.traceDual2 (M : Set K), mixedFourierTransform K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with hIndexJ
  set idealBasis := basisOfFractionalIdeal K J with hKAux
  set e := fractionalIdealLatticeBasis K J with he
  set cd := idealBasis.traceDual with hcd
  have hBasisEmbedding : ∀ i, e i = mixedEmbedding K (idealBasis i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set eq_of_intertwines_on_fixed := intCoordsEquiv idealBasis (M : Set K) (mem_fractionalIdeal_iff_int_combination M hM) with map_apply_eq
  set isFormula_index_eq := intCoordsEquiv cd (Deduction2.HeckeAnalysis.traceDual2 (M : Set K)) (mem_traceDual_iff_int_combination M hM)
    with comp_apply_eq
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with hBetaDef
  set ψ := coordLinearMap (fun j ↦ mixedEmbedding K (cd j)) with hPsiEq
  have hPsiEqBeta : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [hPsiEq, coordLinearMap_apply, hBetaDef, mixedEmbedding_int_combination]
  have hPsiCoords : ∀ t i, mixedPairing K (ψ t) (e i) = t i := by
    intro t i
    have h := tracePairing_affine_left (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, tracePairing_zero_left, zero_add] at h
    rw [hPsiEq, coordLinearMap_apply, h]
    simp only [hBasisEmbedding, tracePairing_mixedEmbedding_eq_trace, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have hPsiInjective : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← hPsiCoords t i, ← hPsiCoords t' i, h]
  have hBetaCoords : ∀ k i, mixedPairing K (e i) (β k) = k i := by
    intro k i
    rw [hBasisEmbedding, hBetaDef, tracePairing_mixedEmbedding_eq_trace, hcd, trace_basis_mul_dual_combination]
    simp
  have hgi : Integrable g := integrable_of_gaussian_bound g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with hFDef
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := gaussian_bound_pullback_le_prod e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have hFDecay : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [hFDef, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := summable_norm_lattice_of_gaussian_bound e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [hFDef, Module.Basis.equivFun_symm_apply] using this
  have hNormSummable : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖mixedFourierTransform K g (β k)‖ := by
    have := summable_norm_lattice_of_gaussian_bound ψ hPsiInjective C c hc 0 (mixedFourierTransform K g) hGaussianDecay
    simp only [zero_add, hPsiEqBeta] at this
    exact this
  set covolume2 : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with hVolumeEq2
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (covolume2 : ℂ)⁻¹ * exp (((2 * Real.pi * mixedPairing K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          mixedFourierTransform K g (β n) := by
    intro n
    exact integral_basis_coords_eq_fourier e g hgi (mixedEmbedding K r) (β n) n (hBetaCoords n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (hNormSummable.mul_left ‖(covolume2 : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := poisson_summation_torus F hFc C' hFDecay hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have hShiftedEmbedding : ∀ k, g (mixedEmbedding K (r + (eq_of_intertwines_on_fixed k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [map_apply_eq, intCoordsEquiv_apply, map_add, mixedEmbedding_int_combination, hFDef]
    simp only [hBasisEmbedding]
  have hvol : covolume2 = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← eq_of_intertwines_on_fixed.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, hShiftedEmbedding] using hsF
  · rw [← isFormula_index_eq.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, comp_apply_eq, intCoordsEquiv_apply, hBetaDef] using hNormSummable
  · rw [← eq_of_intertwines_on_fixed.tsum_eq, ← isFormula_index_eq.tsum_eq]
    simp only [hShiftedEmbedding]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [hBetaDef, tracePairing_mixedEmbedding_eq_trace]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end Deduction2.HeckeAnalysis.FourierTransform2
