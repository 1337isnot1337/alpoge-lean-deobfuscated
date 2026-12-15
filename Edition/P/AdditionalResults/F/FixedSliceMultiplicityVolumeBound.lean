/- Reading edition
Bounds multiplicity times the volume of a fixed target slice using a chart zero bound and
auxiliary functions controlling the remaining coordinate derivatives.
-/

import Mathlib
import P.AdditionalResults.D.DifferentialControlForFibreMaps

set_option autoImplicit false

namespace GrowthBounds.RegularZeroBounds

open EffectiveZilberPink.K EffectiveZilberPink.K.ChartCalculus EffectiveZilberPink.K.AdjointBasics EffectiveZilberPink.K.FrameStability Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ BaseIndex2 μ ι : Type} [Fintype κ] [Fintype BaseIndex2] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : LocalAlgebraicChart X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem fixed_slice_mul_volume_le {b : ℕ} (hC : IsCOneChart C) (hb : UniformQuantitativeBounds C M b) (h : ChartDerivativeBounds C M ξ l B ψ K) (hB : IsOpen B)
    (hd : finrank ℝ X = finrank ℝ (BaseIndex2 ⊕ μ → ℝ)) {H : X → BaseIndex2 → ℝ} (hH : ∀ i, ArithmeticCompatibleForms C M fun x => H x i) (s : BaseIndex2 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim s n ∈ valuesWithManyRegularPreimages C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b : ℕ) := by
  classical
  have c1 := contDiffOn_sum_elim (cont_diff_on_of_poly_map hC (degree_bound_of_coord_bounds hH)) h.cd
  have op := (isOpen_regular_multiplicity_set (N := N) hd hC.1 c1).preimage (show Continuous fun p : (BaseIndex2 → ℝ) × (μ → ℝ) => Sum.elim p.1 p.2 from
    continuous_pi (by rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop))
  have hSliceOpen : IsOpen {n | n ∈ B ∧ Sum.elim s n ∈ valuesWithManyRegularPreimages C.U (fun x => Sum.elim (H x) (l x)) N} :=
    hB.inter (op.preimage (Continuous.prodMk_right s))
  rw [hSliceOpen.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun Q => iSup_le fun hQAdmissible => iSup_le fun hQCompact => ?_
  obtain ⟨r, hRadiusPos, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hQCompact.eventually_forall_of_forall_eventually
    (x₀ := s) (P := fun u n => Sum.elim u n ∈ valuesWithManyRegularPreimages C.U (fun x => Sum.elim (H x) (l x)) N) fun n hn => op.mem_nhds (hQAdmissible hn).2)
  let box : Set (μ → ℝ) → Set (BaseIndex2 ⊕ μ → ℝ) := fun Q =>
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ) ⁻¹' Metric.closedBall s r ×ˢ Q
  have hBoxVolume : ∀ Q, volume (box Q) = volume (Metric.closedBall s r) * volume Q := fun Q =>
    ((volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ).measure_preimage_equiv _).trans (Measure.prod_prod _ _)
  have hBoxClosed : ∀ Q, IsClosed Q → IsClosed (box Q) := fun Q h => (Metric.isClosed_closedBall.prod h).preimage
    (show Continuous fun y : BaseIndex2 ⊕ μ → ℝ => ((fun i => y (.inl i), fun i => y (.inr i)) : (BaseIndex2 → ℝ) × (μ → ℝ)) by fun_prop)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hd.symm
  have hPreimageOpen := hC.1.preimage e.continuous
  have ce : ∀ Ψ : X → BaseIndex2 ⊕ μ → ℝ, ContDiffOn ℝ 1 Ψ C.U → ContDiffOn ℝ 1 (Ψ ∘ e) (e ⁻¹' C.U) := fun Ψ h =>
    h.comp e.contDiff.contDiffOn fun _ h => h
  obtain ⟨row, r1, r2⟩ : ∃ row : (X →L[ℝ] ℝ) → BaseIndex2 ⊕ μ → ℝ, (∀ φ t, row φ ⬝ᵥ t = φ (e t)) ∧
      ∀ (Ψ : X → BaseIndex2 ⊕ μ → ℝ) y, ContDiffOn ℝ 1 Ψ C.U → e y ∈ C.U →
        (fderiv ℝ (Ψ ∘ e) y).det = (Matrix.of fun i => row (fderiv ℝ (fun x => Ψ x i) (e y))).det :=
    ⟨fun φ k => φ (e (Pi.single k 1)), fun φ t => by
      conv_rhs => rw [pi_eq_sum_univ' t]
      simp [dotProduct, mul_comm], fun Ψ y h hy => by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', e.comp_right_fderiv]
      refine congrArg _ (Matrix.ext fun i k => ?_)
      rw [LinearMap.toMatrix'_apply]
      exact fderiv_apply_coord ((h.differentiableOn one_ne_zero).differentiableAt (hC.1.mem_nhds hy)) _ i⟩
  have hBoxPreimageMeasurable : MeasurableSet (e ⁻¹' C.U ∩ ((fun x => Sum.elim (H x) (l x)) ∘ e) ⁻¹' box Q) := by
    obtain ⟨u, u1, hClosedPreimageEq⟩ := continuousOn_iff_isClosed.1 (ce _ c1).continuousOn _ (hBoxClosed Q hQCompact.isClosed)
    rw [inter_comm, hClosedPreimageEq]
    exact u1.measurableSet.inter hPreimageOpen.measurableSet
  have pj : ∀ (j : μ → ι) i, ArithmeticCompatibleForms C M fun x => Sum.elim (H x) (fun a => ψ (j a) x) i := by
    rintro j (i | i); exacts [hH i, h.right_base_of_compatible_forms _]
  have hComponentRegularity := fun j => cont_diff_on_of_poly_map hC (degree_bound_of_coord_bounds (pj j))
  have main := (mul_volume_le_lintegral_jacobian hPreimageOpen (ce _ c1) (hBoxClosed Q hQCompact.isClosed).measurableSet hBoxPreimageMeasurable fun y hy => regular_multiplicity_subset_precomp e
    (Sum.elim_comp_inl_inr y ▸ hr hy.1 _ hy.2)).trans (setLIntegral_mono' (g := fun y => ∑ j : μ → ι,
      (K : ℝ≥0∞) ^ Fintype.card μ * ENNReal.ofReal
        |(fderiv ℝ ((fun x => Sum.elim (H x) fun a => ψ (j a) x) ∘ e) y).det|) hBoxPreimageMeasurable fun y hy => by
    obtain ⟨j, hj⟩ := exists_row_replacement_det_bound (fun i => row (fderiv ℝ (fun x => Sum.elim (H x) (l x) i) (e y)))
      (fun j => row (fderiv ℝ (ψ j) (e y))) K.cast_nonneg (Finset.univ.map Embedding.inr) fun a ha t => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
        simp only [r1]
        exact (h.hLocalBound26 _ hy.1 (hQAdmissible hy.2.2).1).2 a _
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (j ∘ .inr)))
    rw [r2 _ y c1 hy.1, r2 _ y (hComponentRegularity _) hy.1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow K.cast_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hj.trans_eq ?_)
    rw [Finset.card_map, Finset.card_univ]
    congr 4
    funext i
    rcases i with i | i <;> simp [Finset.piecewise])
  have mm : ∀ Ψ : (BaseIndex2 ⊕ μ → ℝ) → BaseIndex2 ⊕ μ → ℝ, Measurable fun y =>
      (K : ℝ≥0∞) ^ Fintype.card μ * ENNReal.ofReal |(fderiv ℝ Ψ y).det| := fun Ψ =>
    (((ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ Ψ)).abs).ennreal_ofReal).const_mul _
  rw [lintegral_finset_sum _ fun j _ => mm _] at main
  replace main := main.trans (Finset.sum_le_card_nsmul _ _ ((K : ℝ≥0∞) ^ Fintype.card μ *
      (b * volume (box (Metric.closedBall 0 K)))) fun j _ => by
    rw [lintegral_const_mul' _ _ (by simp)]
    refine mul_le_mul_right (lintegral_jacobian_le_mul_volume hPreimageOpen (ce _ (hComponentRegularity j)) (hBoxClosed _ Metric.isClosed_closedBall).measurableSet hBoxPreimageMeasurable inter_subset_left
      (fun y hy => ⟨hy.2.1, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg K.cast_nonneg).2 fun a =>
        (h.hLocalBound26 _ hy.1 (hQAdmissible hy.2.2).1).1 _)⟩) fun y n hy => ?_) _
    obtain ⟨Z, hZRegular, hZSubset⟩ := regular_multiplicity_subset_precomp e.symm hy
    rw [comp_assoc, e.self_comp_symm, comp_id, ← preimage_comp, e.self_comp_symm, preimage_id] at hZSubset
    exact hZRegular.trans (hb _ (fun x => Sum.elim (H x) (fun a => ψ (j a) x) - y) (degree_bound_of_coord_bounds fun i => .congr
      (fun x _ => sub_eq_add_neg _ _) (.add (pj j i) (.mono M.zero_le (.const (-y i))))) Z fun x hx =>
        ⟨(hZSubset x hx).1.1, sub_eq_zero.2 (hZSubset x hx).2, by rw [fderiv_sub_const]; exact bijective_of_injective_finrank_eq hd (hZSubset x hx).1.2⟩))
  rw [hBoxVolume, hBoxVolume, Real.volume_pi_closedBall 0 K.cast_nonneg, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul] at main
  refine (ENNReal.mul_le_mul_iff_right (Metric.measure_closedBall_pos volume s hRadiusPos).ne'
    measure_closedBall_lt_top.ne).1 ((mul_left_comm _ _ _).le.trans (main.trans_eq ?_))
  rw [show ((2 * K : ℝ)) ^ Fintype.card μ = ((2 * K) ^ Fintype.card μ : ℕ) by norm_cast, ENNReal.ofReal_natCast]
  push_cast
  simp only [mul_pow]
  ring

end GrowthBounds.RegularZeroBounds
