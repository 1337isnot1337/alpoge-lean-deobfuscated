/- Reading edition
Relates the coordinate pairing and squared norm to Euclidean inner products, shows bounded
multipliers preserve L², and derives an exponentially weighted pairing identity for
orthogonal projections.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace weighted_projection_identity

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

lemma pair_eq_inner_to_lp (v a : Hyperbolic2.ComplexVec n) :
    pair2 v a = ⟪(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin n)), WithLp.toLp 2 v⟫_ℂ := by
  simp [pair2, PiLp.inner_apply]

lemma normSq_eq_euclidean_norm_sq (v : Hyperbolic2.ComplexVec n) :
    Hyperbolic2.normSq2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  rfl

lemma pair_smul_left_eq_inner (r : ℝ) (t : Hyperbolic2.ComplexVec n) (w : EuclideanSpace ℂ (Fin n)) :
    pair2 (r • w.ofLp) t = ⟪r • (WithLp.toLp 2 t : EuclideanSpace ℂ (Fin n)), w⟫_ℂ := by
  have : (WithLp.toLp 2 (r • w.ofLp) : EuclideanSpace ℂ (Fin n)) = r • w := rfl
  rw [pair_eq_inner_to_lp, this, ← Complex.coe_smul r, ← Complex.coe_smul r, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]

lemma inner_smul_smul_eq_pair (r s : ℝ) (hrs : r * s = 1) (t v : Hyperbolic2.ComplexVec n) :
    ⟪r • (WithLp.toLp 2 t : EuclideanSpace ℂ (Fin n)), s • WithLp.toLp 2 v⟫_ℂ = pair2 v t := by
  rw [pair_eq_inner_to_lp, ← Complex.coe_smul r, ← Complex.coe_smul s, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, hrs,
    Complex.ofReal_one, one_mul]

lemma pair_smul_right_eq_inner (r : ℝ) (v : Hyperbolic2.ComplexVec n) (w : EuclideanSpace ℂ (Fin n)) :
    pair2 v (r • w.ofLp) = ⟪w, r • (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
  have : (WithLp.toLp 2 (r • w.ofLp) : EuclideanSpace ℂ (Fin n)) = r • w := rfl
  rw [pair_eq_inner_to_lp, this, ← Complex.coe_smul r, ← Complex.coe_smul r, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]

lemma memLp_two_bounded_smul {Y F : Type} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Y → ℝ} {f : Y → F} {C : ℝ} (hg : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ x ∂μ, |g x| ≤ C) (hf : MemLp f 2 μ) : MemLp (fun x => g x • f x) 2 μ :=
  hf.of_le_mul (hg.smul hf.aestronglyMeasurable) (by
    filter_upwards [hb] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma lp_norm_sq_eq_integral_norm_sq {Y E : Type} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : Y → E) x‖ ^ 2 ∂μ := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  have h2 := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x => ‖(f : Y → E) x‖ ^ 2)
  push_cast at h2
  rw [h2] at h
  exact_mod_cast h

theorem weighted_l2_estimate : weightedL2Solvability := by
  intro n Y _ μ ψ c T a hψ hc hT ha
  classical
  let g : Y → ℝ := fun x => Real.exp (ψ x / 2)
  let h : Y → ℝ := fun x => Real.exp (-ψ x / 2)
  have hgm : AEStronglyMeasurable g μ :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).comp_aestronglyMeasurable hψ
  have hMeas : AEStronglyMeasurable h μ :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).comp_aestronglyMeasurable hψ
  have hgb : ∀ᵐ x ∂μ, |g x| ≤ Real.exp (c / 2) := by
    filter_upwards [hc] with x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hx).2])
  have hAbsBound : ∀ᵐ x ∂μ, |h x| ≤ Real.exp (c / 2) := by
    filter_upwards [hc] with x hx
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hx).1])
  have hMemLpMap : ∀ {u : Y → Hyperbolic2.ComplexVec n}, MemLp u 2 μ →
      MemLp (fun x => (WithLp.toLp 2 (u x) : EuclideanSpace ℂ (Fin n))) 2 μ := fun hu =>
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap.comp_memLp' hu
  have hG : ∀ {u : Y → Hyperbolic2.ComplexVec n}, MemLp u 2 μ →
      MemLp (fun x => g x • (WithLp.toLp 2 (u x) : EuclideanSpace ℂ (Fin n))) 2 μ :=
    fun hu => memLp_two_bounded_smul hgm hgb (hMemLpMap hu)
  have hH : ∀ {u : Y → Hyperbolic2.ComplexVec n}, MemLp u 2 μ →
      MemLp (fun x => h x • (WithLp.toLp 2 (u x) : EuclideanSpace ℂ (Fin n))) 2 μ :=
    fun hu => memLp_two_bounded_smul hMeas hAbsBound (hMemLpMap hu)
  have hgh : ∀ x, g x * h x = 1 := fun x => by
    simp only [g, h, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  let T' : Set (Lp (EuclideanSpace ℂ (Fin n)) 2 μ) := {F | ∃ t ∈ T,
    (F : Y → EuclideanSpace ℂ (Fin n)) =ᵐ[μ] fun x => g x • WithLp.toLp 2 (t x)}
  let K : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 μ) := (Submodule.span ℂ T')ᗮ
  obtain ⟨y, hy, z, hz, hyz⟩ := K.exists_add_mem_mem_orthogonal ((hG ha).toLp _)
  have hMemLpOfLp : MemLp (fun x => ((y : Y → EuclideanSpace ℂ (Fin n)) x).ofLp) 2 μ :=
    (EuclideanSpace.equiv (Fin n) ℂ).toContinuousLinearMap.comp_memLp' (Lp.memLp y)
  have hg2 : ∀ x, g x ^ 2 = Real.exp (ψ x) := fun x => by
    show Real.exp (ψ x / 2) ^ 2 = _
    rw [pow_two, ← Real.exp_add]
    ring_nf
  refine ⟨fun x => g x • ((y : Y → EuclideanSpace ℂ (Fin n)) x).ofLp,
    memLp_two_bounded_smul hgm hgb hMemLpOfLp, ?_, ?_, ?_⟩
  · intro t ht
    have hF : (hG (hT t ht)).toLp _ ∈ T' := ⟨t, ht, (hG (hT t ht)).coeFn_toLp⟩
    have h0 := Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hF) hy
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [(hG (hT t ht)).coeFn_toLp] with x hx
    rw [hx]
    exact pair_smul_left_eq_inner _ _ _
  · have hp : ‖(y : Lp (EuclideanSpace ℂ (Fin n)) 2 μ)‖ ^ 2 ≤ ‖(hG ha).toLp _‖ ^ 2 := by
      rw [hyz]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _
        (Submodule.inner_right_of_mem_orthogonal hy hz)
      nlinarith [norm_nonneg z]
    rw [lp_norm_sq_eq_integral_norm_sq, lp_norm_sq_eq_integral_norm_sq] at hp
    convert hp using 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [normSq_eq_euclidean_norm_sq]
      have : (WithLp.toLp 2 (g x • ((y : Y → EuclideanSpace ℂ (Fin n)) x).ofLp) :
          EuclideanSpace ℂ (Fin n)) = g x • (y : Y → EuclideanSpace ℂ (Fin n)) x := rfl
      rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have he : g x ^ 2 * Real.exp (-ψ x) = 1 := by
        rw [hg2, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_right_comm, he, one_mul]
    · refine integral_congr_ae ?_
      filter_upwards [(hG ha).coeFn_toLp] with x hx
      rw [hx, normSq_eq_euclidean_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hg2]
      ring
  · intro v hv hvProp
    have hV : (hH hv).toLp _ ∈ K := by
      have hO := (Submodule.isOrtho_span (𝕜 := ℂ) (s := T')
        (t := {(hH hv).toLp _})).2 ?_
      · exact hO.symm (Submodule.subset_span rfl)
      intro F hF V hV'
      rw [Set.mem_singleton_iff] at hV'
      subst hV'
      obtain ⟨t, ht, htEq⟩ := hF
      rw [MeasureTheory.L2.inner_def, ← hvProp t ht]
      refine integral_congr_ae ?_
      filter_upwards [htEq, (hH hv).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      exact inner_smul_smul_eq_pair _ _ (hgh x) _ _
    have hInnerZero := Submodule.inner_left_of_mem_orthogonal hV hz
    have hA : ⟪(hG ha).toLp _, (hH hv).toLp _⟫_ℂ = ⟪y, (hH hv).toLp _⟫_ℂ := by
      rw [hyz, inner_add_left, hInnerZero, add_zero]
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hA
    have e1 : ∫ x, pair2 (v x) (a x) ∂μ = ∫ x, ⟪((hG ha).toLp _ : Y → EuclideanSpace ℂ (Fin n)) x,
        ((hH hv).toLp _ : Y → EuclideanSpace ℂ (Fin n)) x⟫_ℂ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hG ha).coeFn_toLp, (hH hv).coeFn_toLp] with x h1 h2
      rw [h1, h2]
      exact (inner_smul_smul_eq_pair _ _ (hgh x) _ _).symm
    rw [e1, hA]
    refine integral_congr_ae ?_
    filter_upwards [(hH hv).coeFn_toLp] with x h2
    rw [h2, smul_smul]
    have he : Real.exp (-ψ x) * g x = h x := by
      simp only [g, h, ← Real.exp_add]; ring_nf
    rw [he]
    exact (pair_smul_right_eq_inner _ _ _).symm

end weighted_projection_identity

theorem weighted_projection_identity : weightedL2Solvability := by
  exact weighted_projection_identity.weighted_l2_estimate

end ArithmeticCore.MilnorWood2.TensorValuationExtension
