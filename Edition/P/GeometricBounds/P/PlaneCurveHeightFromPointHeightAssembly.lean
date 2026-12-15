/- Reading edition
Combines plane discriminant existence, archimedean and non-archimedean discriminant
estimates, analytic branch bounds, and pointed-curve construction to assemble the
reduction of plane-curve height bounds to pointed-curve height bounds.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PlaneDiscriminantScalingAndNonvanishing
import P.GeometricBounds.F.FinitePlaceLogarithmsUnderExtension
import P.GeometricBounds.F.FinitePlaceBranchDifferentialEstimates
import P.GeometricBounds.I.InfinitePlaceDiscriminantBound
import P.GeometricBounds.G.GlobalHeightAndPrimeSumEstimates

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2 PlaneDiscriminantProperties FinitePlaceLogarithms GlobalHeightEstimates











set_option maxHeartbeats 800000 in
theorem plane_height_of_point_height : PlaneHeightFromLocalEstimates := by
  intro hHomExt exists_power_series_factor hJointInput gb hProjection fs inf pointed δ r ε B hδ hε0 hLeOne hPointMem F _ _ hF G x hG hs hx0
  obtain ⟨Δ, hΔ⟩ := hJointInput δ (by omega)
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    have := hs F (RingHom.id F) ![1, 0, 0] (by simp) (by simp)
    exact one_ne_zero (congrFun this 0)
  set coeffMap : G.support → F := fun m => G.coeff m with importedConstantH
  have hLogHeightNonneg : 0 ≤ Height.logHeight coeffMap := Height.logHeight_nonneg _
  have hLogDiscNonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hThreeLeDelta : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (4 : ℝ) ≤ ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have hSmallNonneg : (0 : ℝ) ≤ (small (genus2 δ) : ℝ) := Nat.cast_nonneg _
  by_cases hx : x = 0
  · subst hx
    rw [Height.logHeight_zero, mul_zero]
    have : (0 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genus2 δ)) := by positivity
    positivity

  have hValueNe : coeffInvariant Δ G ≠ 0 := discriminant_ne_zero_of_smooth (by omega) hΔ G hG hs
  obtain ⟨X, ρ, hRho, hpc, hRhoBound, hPointedAux⟩ := pointed δ Δ hδ hΔ F G x hG hs hx0 hx
  have hMaxCoeff : ∀ f : AbsoluteValue F ℝ, ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) :=
    fun f => exists_max_abs_coeff f G hGNeZero
  choose mF hSupportMem3 hCoeffLe9 using hMaxCoeff
  set a : AbsoluteValue F ℝ → F := fun f => (G.coeff (mF f))⁻¹ with ha
  have hcF : ∀ f, G.coeff (mF f) ≠ 0 := fun f => MvPolynomial.mem_support_iff.mp (hSupportMem3 f)
  have hScaledCoeffLe : ∀ (f : AbsoluteValue F ℝ) m, f (a f * G.coeff m) ≤ 1 := by
    intro f m
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hCoeffLe9 f m) (f.nonneg _)
  set N : ℕ := 3 * (δ - 1) ^ 2 with hN
  set D : FinitePlace F → F := fun w => coeffInvariant Δ (C (a w.1) * G) with hDDef
  have hD : ∀ w, D w ≠ 0 := fun w => by
    simp only [hDDef, discriminant_C_mul hΔ]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hcF _))) hValueNe
  have hDLeOne : ∀ w : FinitePlace F, w (D w) ≤ 1 := fun w =>
    value_le_one_of_coeff_le_one w.1 (fun s t => w.add_le s t) Δ _ fun m => by rw [coeff_C_mul]; exact hScaledCoeffLe w.1 m
  set g := genus2 δ with hg
  have hSmallNe : (small g : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  set S1 : Set (FinitePlace F) := {w | w (small g : F) ≠ 1} with hSOneEq
  set badPlaces : Set (FinitePlace F) := {w | w (D w) < 1} with hSEq
  have hS1 : S1.Finite := FinitePlace.hasFiniteMulSupport hSmallNe
  have hS2 : badPlaces.Finite := by
    have hU : (⋃ m ∈ (G.support : Set (Fin 3 →₀ ℕ)),
        Function.mulSupport fun w : FinitePlace F => w (G.coeff m)).Finite :=
      Set.Finite.biUnion G.support.finite_toSet fun m hm =>
        FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    refine ((FinitePlace.hasFiniteMulSupport hValueNe).union hU).subset ?_
    intro w hw
    by_contra h
    have h1 : w (coeffInvariant Δ G) = 1 := by
      by_contra h'
      exact h (Or.inl h')
    have h2 : ∀ m ∈ G.support, w (G.coeff m) = 1 := fun m hm => by
      by_contra h'
      exact h (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hm) h'))
    have hCoeffNorm : w (a w.1) = 1 := by
      change w.1 (G.coeff (mF w.1))⁻¹ = 1
      rw [map_inv₀]
      have := h2 _ (hSupportMem3 w.1)
      change w.1 _ = 1 at this
      rw [this, inv_one]
    have : w (D w) = 1 := by
      change w.1 (coeffInvariant Δ (C (a w.1) * G)) = 1
      rw [discriminant_C_mul hΔ, map_mul, map_pow]
      change w (a w.1) ^ _ * w (coeffInvariant Δ G) = 1
      rw [hCoeffNorm, h1, one_pow, one_mul]
    exact (ne_of_lt hw) this
  set S := (hS1.union hS2).toFinset with hS4
  have hGoodPlace : ∀ w ∉ S, HasSmoothIntegralModel g (regularSubalgebra3 X) w.1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    refine hRhoBound w (a w.1) (not_not.mp hw.1) (fun m => hScaledCoeffLe w.1 m) ?_
    exact le_antisymm (hDLeOne w) (not_lt.mp hw.2)
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hSumZero, hsum⟩ := hPointMem F hF (regularSubalgebra3 X) S hpc hGoodPlace

  set φ : F →+* E := algebraMap F E with hPhiEq4
  have hφ : Function.Injective φ := φ.injective
  set xE : Fin 3 → E := φ ∘ x with hxFieldDef
  have hxE : xE ≠ 0 := fun h => hx (funext fun i => hφ ((congrFun h i).trans (map_zero φ).symm))
  set coeffE : G.support → E := φ ∘ coeffMap with hQuadraticStepDef
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty] : G.support ≠ ∅)
  have hCoeffNe : coeffE ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hm0)
    (hφ ((congrFun h ⟨m0, hm0⟩).trans (map_zero φ).symm))
  set leadCoeff := ρ.coeff 0 with hConstCoeffDef
  have hLeadNe : leadCoeff ≠ 0 := hRho.2.2.2.1.ne_zero
  set placeFamily := map φ G with hMappedGDef
  have hGE : placeFamily.IsHomogeneous δ := hG.map φ
  have hFamilyValid : DefinesSmoothPlaneCurve placeFamily := isSmoothForm_map2 φ G hs
  have hCoeffMap4 : ∀ m, placeFamily.coeff m = φ (G.coeff m) := fun m => coeff_map φ G m
  have hValueScale : ∀ t : E, coeffInvariant Δ (C t * placeFamily) = t ^ N * φ (coeffInvariant Δ G) := fun t => by
    rw [discriminant_C_mul hΔ, hMappedGDef, value_commutes_with_map]
  set lx : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ i, f (xE i)) with hLogX
  set logCoeffSup : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ m, f (coeffE m)) with hlg
  set logValue : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ (coeffInvariant Δ G))) with hLD
  set lR : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ leadCoeff)) with hReal
  set b : AbsoluteValue E ℝ → ℝ := fun f => N * logCoeffSup f - logValue f with hb
  have hSupPos : ∀ f : AbsoluteValue E ℝ, 0 < ⨆ i, f (xE i) := fun f => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxE
    exact lt_of_lt_of_le (f.pos hj) (le_ciSup (f := fun i => f (xE i)) (Set.finite_range _).bddAbove j)
  have hCastSub : ((δ - 3 : ℕ) : ℝ) = (δ : ℝ) - 3 := by rw [Nat.cast_sub hδ]; norm_num
  have hNEq : (N : ℝ) = 3 * ((δ : ℝ) - 1) ^ 2 := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ δ)]; ring
  have hSupportCoeffBound : ∀ (f : AbsoluteValue E ℝ) (m₀ : Fin 3 →₀ ℕ), m₀ ∈ G.support →
      (∀ m, f (φ (G.coeff m)) ≤ f (φ (G.coeff m₀))) → (⨆ m, f (coeffE m)) = f (φ (G.coeff m₀)) := by
    intro f m₀ hm₀ hmax
    have : Nonempty G.support := ⟨⟨m₀, hm₀⟩⟩
    exact le_antisymm (ciSup_le fun m => hmax m) (le_ciSup (f := fun m : G.support => f (coeffE m))
      (Set.finite_range _).bddAbove ⟨m₀, hm₀⟩)

  set C₁ : ℝ := (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 with hC₁
  have hinf : ∀ v : InfinitePlace E, ((δ : ℝ) - 3) * lx v.1 + Real.log (v (μ v)) + lR v.1 + logCoeffSup v.1 ≤
      b v.1 / 2 + Real.log C₁ / 2 ∧ -b v.1 ≤ Real.log (2 ^ (3 * δ) ^ 5) := by
    intro v
    obtain ⟨ι, hι⟩ := hμ v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', hCoeffEq48, hy1, hzPole, hHeightBoundAux, hCoordBound17, hc, hAdjoinMem11, hH, hOneLeH3, hNonzero, heq⟩ :=
      hPointedAux E v.1 ι (μ v) hι
    have hFamilyNe : placeFamily ≠ 0 := fun h => hGNeZero (map_injective φ hφ (by rw [← hMappedGDef, h, map_zero]))
    obtain ⟨mv, hmvMem2, hmvMax⟩ := exists_max_abs_coeff v.1 placeFamily hFamilyNe
    have hCoeffMvNe : placeFamily.coeff mv ≠ 0 := MvPolynomial.mem_support_iff.mp hmvMem2
    have hmvMem : mv ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact hCoeffMvNe (by rw [hCoeffMap4, h, map_zero])
    have hEstimate59 := InfinitePlaceDiscriminantBound.discriminant_place_bound_of_branch hδ hΔ gb inf v placeFamily hGE hFamilyValid (placeFamily.coeff mv)⁻¹
      (inv_ne_zero hCoeffMvNe) (fun m => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hmvMax m) (v.1.nonneg _))
      xE hxE X' ρ' c y z n H H' hb' hy1 hzPole hHeightBoundAux hCoordBound17 hc hAdjoinMem11 hH hOneLeH3 hNonzero heq
    rw [hValueScale, map_mul, map_pow] at hEstimate59
    have hμ0 : μ v ≠ 0 := hι.1
    have hCoeffPos : 0 < v (placeFamily.coeff mv) := v.pos_iff.mpr hCoeffMvNe
    have hA : 0 < v (placeFamily.coeff mv)⁻¹ := v.pos_iff.mpr (inv_ne_zero hCoeffMvNe)
    have hV : 0 < v (φ (coeffInvariant Δ G)) := v.pos_iff.mpr ((map_ne_zero φ).mpr hValueNe)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [hCoeffEq48]; exact v.pos_iff.mpr (mul_ne_zero hμ0 ((map_ne_zero φ).mpr hLeadNe))
    have hLogCoeff2 : Real.log (v (ρ'.coeff 0)) = Real.log (v (μ v)) + lR v.1 := by
      rw [hCoeffEq48, map_mul, Real.log_mul (v.pos_iff.mpr hμ0).ne' (v.pos_iff.mpr ((map_ne_zero φ).mpr hLeadNe)).ne']
      rfl
    have hsup : (⨆ m, v.1 (coeffE m)) = v (placeFamily.coeff mv) := by
      rw [hSupportCoeffBound v.1 mv hmvMem fun m => by rw [← hCoeffMap4, ← hCoeffMap4]; exact hmvMax m, hCoeffMap4]
      rfl
    have hlg : logCoeffSup v.1 = -Real.log (v (placeFamily.coeff mv)⁻¹) := by
      rw [map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hlb := log_bound_of_sq_mul_le (δ - 3) N (hSupPos v.1) hP hA hV hEstimate59.2
    have hLogLe := Real.log_le_log (by positivity) hEstimate59.1
    rw [Real.log_mul (by positivity) hV.ne', Real.log_pow] at hLogLe
    rw [hCastSub] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (xE i)) := rfl
    have e2 : logValue v.1 = Real.log (v (φ (coeffInvariant Δ G))) := rfl
    have hBDef8 : b v.1 = N * logCoeffSup v.1 - logValue v.1 := rfl
    have hLogC : Real.log C₁ = Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) := rfl
    have hbEq : b v.1 = -(N * Real.log (v (placeFamily.coeff mv)⁻¹)) - logValue v.1 := by rw [hBDef8, hlg]; ring
    rw [e1, hbEq, hLogC, hlg, e2]
    constructor <;> linarith
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ ArithmeticModel.four_point_height_bound E {w} := by
    intro v
    have : v ∈ ArithmeticModel.four_point_height_bound E (Set.univ : Set (FinitePlace F)) := by rw [(exists_power_series_factor.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, w, rfl, hw⟩
  have hProjSpec := (exists_power_series_factor.2.2.1 F E).2.2
  set q : FinitePlace E → ℝ := fun v => ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + logCoeffSup v.1 with hq
  set bFinite : FinitePlace E → ℝ := fun v => b v.1 with hbF
  have hPlaceSpec : ∀ w v, v ∈ ArithmeticModel.four_point_height_bound E {w} → bFinite v = -Real.log (v (φ (D w))) ∧
      q v ≤ -Real.log (v (φ (D w))) / 2 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0) := by
    intro w v hWitness
    obtain ⟨ι, hι⟩ := hν v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', hCoeffEq48, hy1, hzPole, hHeightBoundAux, hCoordBound17, hc, hAdjoinMem11, hH, hOneLeH3, hNonzero, heq⟩ :=
      hPointedAux E v.1 ι (ν v) hι
    have hEstimate59 := SizeBounds3.finite_place_scaled_coeff_bounds hδ hΔ exists_power_series_factor fs hProjection w v hWitness G hG hs (a w.1) (hScaledCoeffLe w.1)
      xE hxE X' ρ' c y z hb' hc hAdjoinMem11 hHeightBoundAux hCoordBound17
    have hc0 : φ (G.coeff (mF w.1)) ≠ 0 := (map_ne_zero φ).mpr (hcF _)
    have hpos : 0 < v (φ (G.coeff (mF w.1))) := FinitePlace.pos_iff.mpr hc0
    have hCoeffLeMax : ∀ m, v (φ (G.coeff m)) ≤ v (φ (G.coeff (mF w.1))) := fun m => by
      have h1 := ((hProjSpec w v hWitness (a w.1 * G.coeff m)).1).mpr (hScaledCoeffLe w.1 m)
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at h1
      rwa [inv_mul_le_one₀ hpos] at h1
    have hsup : (⨆ m, v.1 (coeffE m)) = v (φ (G.coeff (mF w.1))) := hSupportCoeffBound v.1 (mF w.1) (hSupportMem3 w.1) hCoeffLeMax
    have hA : 0 < v (φ (a w.1)) := by rw [map_inv₀, map_inv₀]; exact inv_pos.mpr hpos
    have hlg : logCoeffSup v.1 = -Real.log (v (φ (a w.1))) := by
      rw [map_inv₀, map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hNuNe : ν v ≠ 0 := hι.1
    have hV : 0 < v (φ (coeffInvariant Δ G)) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr hValueNe)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [hCoeffEq48]; exact FinitePlace.pos_iff.mpr (mul_ne_zero hNuNe ((map_ne_zero φ).mpr hLeadNe))
    have hLogCoeff2 : Real.log (v (ρ'.coeff 0)) = Real.log (v (ν v)) + lR v.1 := by
      rw [hCoeffEq48, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hNuNe).ne'
        (FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr hLeadNe)).ne']
      rfl
    have hDEq : v (φ (D w)) = v (φ (a w.1)) ^ N * v (φ (coeffInvariant Δ G)) := by
      change v (φ (coeffInvariant Δ (C (a w.1) * G))) = _
      rw [discriminant_C_mul hΔ, map_mul, map_pow, map_mul, map_pow]
    have hLogDEq : Real.log (v (φ (D w))) = N * Real.log (v (φ (a w.1))) + Real.log (v (φ (coeffInvariant Δ G))) := by
      rw [hDEq, Real.log_mul (by positivity) hV.ne', Real.log_pow]
    have h1 := hEstimate59.1
    rw [show v (algebraMap F E (coeffInvariant Δ (C (a w.1) * G))) = v (φ (a w.1)) ^ N * v (φ (coeffInvariant Δ G)) from hDEq] at h1
    have hlb := log_bound_of_sq_mul_le (C := 1) (δ - 3) N (hSupPos v.1) hP hA hV h1
    rw [hCastSub, Real.log_one] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (xE i)) := rfl
    have e2 : logValue v.1 = Real.log (v (φ (coeffInvariant Δ G))) := rfl
    have hBDef8 : bFinite v = N * logCoeffSup v.1 - logValue v.1 := rfl
    have hqDef : q v = ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + logCoeffSup v.1 := rfl
    refine ⟨by rw [hBDef8, hLogDEq, hlg, e2]; ring, by rw [hqDef, hLogDEq, e1, hlg]; linarith, fun hFinal => ?_⟩
    have hBound := log_nonpos_of_pow_mul_div_le_one (δ - 3) (hSupPos v.1) hP hA (hEstimate59.2 hFinal)
    rw [hCastSub] at hBound
    rw [hqDef, e1, hlg]
    linarith

  have hPhiLeadNe : φ leadCoeff ≠ 0 := (map_ne_zero φ).mpr hLeadNe
  have hPhiValueNe : φ (coeffInvariant Δ G) ≠ 0 := (map_ne_zero φ).mpr hValueNe
  have hsx : (Function.support fun v : FinitePlace E => lx v.1).Finite := finite_support_log_sup_finite_places xE hxE
  have hsg : (Function.support fun v : FinitePlace E => logCoeffSup v.1).Finite := finite_support_log_sup_finite_places coeffE hCoeffNe
  have hNuSupport : (Function.support fun v : FinitePlace E => Real.log (v (ν v))).Finite :=
    hSumZero.subset fun v hWitness h1 => hWitness (by show Real.log (v (ν v)) = 0; rw [show v (ν v) = 1 from h1, Real.log_one])
  have hLRSupport : (Function.support fun v : FinitePlace E => lR v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport hPhiLeadNe).subset fun v hWitness h1 =>
      hWitness (by change Real.log (v (φ leadCoeff)) = 0; rw [show v (φ leadCoeff) = 1 from h1, Real.log_one])
  have hLogSupport : (Function.support fun v : FinitePlace E => logValue v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport hPhiValueNe).subset fun v hWitness h1 =>
      hWitness (by change Real.log (v (φ (coeffInvariant Δ G))) = 0; rw [show v (φ (coeffInvariant Δ G)) = 1 from h1, Real.log_one])
  have hLxSupport : (Function.support fun v : FinitePlace E => ((δ : ℝ) - 3) * lx v.1).Finite :=
    hsx.subset (Function.support_mul_subset_right _ _)
  have hNSupport : (Function.support fun v : FinitePlace E => (N : ℝ) * logCoeffSup v.1).Finite :=
    hsg.subset (Function.support_mul_subset_right _ _)
  have hSupportFinite := (hLxSupport.union hNuSupport).subset (Function.support_add _ _)
  have hSumSupportFinite := (hSupportFinite.union hLRSupport).subset (Function.support_add _ _)
  have hsq : (Function.support q).Finite := (hSumSupportFinite.union hsg).subset (Function.support_add _ _)
  have hSupportFinite2 : (Function.support bFinite).Finite := (hNSupport.union hLogSupport).subset (Function.support_sub _ _)
  have hFinsumSplit : ∑ᶠ v, q v = ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 + ∑ᶠ v : FinitePlace E, Real.log (v (ν v)) +
      ∑ᶠ v : FinitePlace E, lR v.1 + ∑ᶠ v : FinitePlace E, logCoeffSup v.1 := by
    rw [mul_finsum, ← finsum_add_distrib hLxSupport hNuSupport, ← finsum_add_distrib hSupportFinite hLRSupport, ← finsum_add_distrib hSumSupportFinite hsg]
  have hFinsumEq : ∑ᶠ v, bFinite v = N * ∑ᶠ v : FinitePlace E, logCoeffSup v.1 - ∑ᶠ v : FinitePlace E, logValue v.1 := by
    rw [mul_finsum, ← finsum_sub_distrib hNSupport hLogSupport]
  have hacc := finsum_add_primeSum_le exists_power_series_factor q bFinite hsq hSupportFinite2 D hD hDLeOne hS2 (fun w v hWitness => (hPlaceSpec w v hWitness).1)
    (fun w v hWitness => (hPlaceSpec w v hWitness).2.1) (fun w v hWitness => (hPlaceSpec w v hWitness).2.2) ε hε0
  set LayeredIndex := ∑ v : InfinitePlace E, (v.mult : ℝ) * lx v.1
  set infiniteDimSum := ∑ v : InfinitePlace E, (v.mult : ℝ) * logCoeffSup v.1
  set infiniteLdSum := ∑ v : InfinitePlace E, (v.mult : ℝ) * logValue v.1
  set IR := ∑ v : InfinitePlace E, (v.mult : ℝ) * lR v.1
  set archLogSum := ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))
  set T := ∑ v : InfinitePlace E, (v.mult : ℝ) * b v.1
  set L := Real.log (2 ^ (3 * δ) ^ 5 : ℝ)
  have hMultSumEq : (∑ v : InfinitePlace E, (v.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hT : T = N * infiniteDimSum - infiniteLdSum := by
    simp only [T, infiniteDimSum, infiniteLdSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hb]; ring
  have hNegLe : -(finrank ℚ E * L) ≤ T := by
    rw [← hMultSumEq, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by nlinarith [(hinf v).2, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hIq : ((δ : ℝ) - 3) * LayeredIndex + archLogSum + IR + infiniteDimSum ≤ T / 2 + finrank ℚ E * (Real.log C₁ / 2) := by
    rw [← hMultSumEq, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [(hinf v).1, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hhx : Height.logHeight xE = LayeredIndex + ∑ᶠ v : FinitePlace E, lx v.1 := log_height_eq_sum_places4 xE hxE
  have hLogHeightEq : Height.logHeight coeffE = infiniteDimSum + ∑ᶠ v : FinitePlace E, logCoeffSup v.1 := log_height_eq_sum_places4 coeffE hCoeffNe
  have hProductFormula : IR + ∑ᶠ v : FinitePlace E, lR v.1 = 0 := sum_log_places_eq_zero7 (φ leadCoeff) hPhiLeadNe
  have hProductFormulaLd : infiniteLdSum + ∑ᶠ v : FinitePlace E, logValue v.1 = 0 := sum_log_places_eq_zero7 (φ (coeffInvariant Δ G)) hPhiValueNe
  have hex : Height.logHeight xE = finrank F E * Height.logHeight x := hHomExt F E (Fin 3) x
  have hHeightScale : Height.logHeight coeffE = finrank F E * Height.logHeight coeffMap := hHomExt F E G.support coeffMap

  set relativeDegree : ℝ := (finrank F E : ℝ) with hRelativeDegreeDef
  set degF : ℝ := (finrank ℚ F : ℝ) with hFinrankEq8
  set degE : ℝ := (finrank ℚ E : ℝ) with hFinrankPos
  have hDegreeTower : degE = degF * relativeDegree := by
    rw [hFinrankPos, hFinrankEq8, hRelativeDegreeDef, ← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hRelativeDegreePos : 0 < relativeDegree := by rw [hRelativeDegreeDef]; exact_mod_cast Module.finrank_pos
  set ld := Real.log |(NumberField.discr F : ℝ)| with hLogDiscrDef
  set pS := primeSum2 ((S : Set (FinitePlace F))) with hPrimeSumEq
  set primeSumSmall := primeSum2 S1 with hSmallPrimeSumDef
  set dPrimeSum := primeSum2 {w : FinitePlace F | w (D w) < 1} with hDPrimeSumDef
  have hSc : ((S : Set (FinitePlace F))) = S1 ∪ badPlaces := Set.Finite.coe_toFinset _
  have hpS : pS ≤ primeSumSmall + dPrimeSum := by
    have hU := primeSum_union_le exists_power_series_factor hS1 hS2
    rw [hPrimeSumEq, hSc]
    exact hU
  have hSmallPrimeSumLe : primeSumSmall ≤ degF * Real.log (small g) := primeSum_natCast_le (small g) (Nat.factorial_pos _)
  have hFiniteSumEq : ∑ᶠ v, bFinite v = N * Height.logHeight coeffE - T := by
    rw [hFinsumEq, hLogHeightEq, hT]; linear_combination (-1 : ℝ) * hProductFormulaLd
  rw [hFiniteSumEq] at hacc
  have h3 : ((δ : ℝ) - 3) * Height.logHeight xE = ((δ : ℝ) - 3) * LayeredIndex + ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 := by
    rw [hhx, mul_add]
  have hY : ((δ : ℝ) - 3) * Height.logHeight xE + Height.logHeight coeffE ≤ T / 2 + degE * (Real.log C₁ / 2) +
      (1 + ε) * (N * Height.logHeight coeffE - T) - relativeDegree * (1 + ε) * dPrimeSum + relativeDegree * ((1 + ε) * (pS + ld) + B) := by
    linarith [hIq, hacc, hsum, hProductFormula, hFinsumSplit, hLogHeightEq, h3]
  set Z : ℝ := (1 + ε) * N * Height.logHeight coeffMap + degF * ((1 / 2 + ε) * L + Real.log C₁ / 2) +
    (1 + ε) * (degF * Real.log (small g) + ld) + B with hDataZ
  have key : relativeDegree * (((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight coeffMap) ≤ relativeDegree * Z := by
    have hHalfScaled := mul_le_mul_of_nonneg_left hNegLe (by positivity : (0 : ℝ) ≤ 1 / 2 + ε)
    have hScaledBound := mul_le_mul_of_nonneg_left hpS (by positivity : (0 : ℝ) ≤ relativeDegree * (1 + ε))
    have hScaledBound2 := mul_le_mul_of_nonneg_left hSmallPrimeSumLe (by positivity : (0 : ℝ) ≤ relativeDegree * (1 + ε))
    rw [hex, hHeightScale, hDegreeTower] at hY
    rw [hDegreeTower] at hHalfScaled
    rw [hDataZ]
    ring_nf at hY hHalfScaled hScaledBound hScaledBound2 ⊢
    linarith
  have h1 : ((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight coeffMap ≤ Z := le_of_mul_le_mul_left key hRelativeDegreePos

  have hOneLeSmall : (1 : ℝ) ≤ (small g : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hDegreeLeR : degF ≤ r := by rw [hFinrankEq8]; exact_mod_cast hF
  rw [hDataZ, hNEq] at h1
  exact height_bound_of_split_estimates2 δ r hδ ε B hε0 hLeOne (small g) hOneLeSmall _ _ ld degF hLogDiscNonneg (by positivity) hDegreeLeR h1

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
