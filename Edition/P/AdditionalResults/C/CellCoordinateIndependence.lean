/- Reading edition
Proves topological facts about the upper half plane and density of algebraically closed
subfields, showing j-images of nonconstant coordinates are open and infinite and deducing
independence of coordinates.
-/

import Mathlib
import P.AdditionalResults.C.CountingToAnalyticArcInterfaces
import P.AdditionalResults.Q.QExpansionBranchAnalysis
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.M.ModularPolynomialFromNorms
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.E.DegreeBounds5

open Metric

noncomputable section

theorem upperHalf_isOpen : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im

theorem upperHalf_isPreconnected : IsPreconnected upperHalf := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem I_mem_upperHalf : Complex.I ∈ upperHalf := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem indep_empty {n : ℕ} (P : UpperHalfPlaneParametrization n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I I_mem_upperHalf
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def energy {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem eval_eval2_X {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem eval_bivariateToMv {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (energy Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold energy
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, eval_eval2_X]

def ratio_scalar_descends {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem eval_dual_comm {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (ratio_scalar_descends ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold ratio_scalar_descends
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem aeval_toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem I_mem_range_algebraMap (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Complex.I ∈ Set.range (algebraMap K ℂ) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have h : (algebraMap K ℂ t) ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have h2 : (algebraMap K ℂ t - Complex.I) * (algebraMap K ℂ t + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨t, sub_eq_zero.1 h3⟩
  · refine ⟨-t, ?_⟩
    rw [map_neg]
    linear_combination -h3

theorem range_algebraMap_dense (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := I_mem_range_algebraMap K
  let g : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hgs : Function.Surjective g := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hd : DenseRange (g ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hgs.denseRange.comp hq hg
  apply Dense.mono _ hd
  rintro _ ⟨q, rfl⟩
  refine ⟨(q.1 : K) + (q.2 : K) * ι, ?_⟩
  simp [g, map_add, map_mul, map_ratCast, hι]

theorem open_inter_dense_infinite {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem jFunction_isOpenMap2 (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (hJ2 : ModularUnlikelyIntersections.P.hLambdaBounds) : ∀ s ⊆ upperHalf, IsOpen s → IsOpen (jComplex '' s) := by
  have han : AnalyticOnNhd ℂ jComplex upperHalf := hJ1.1.1.analyticOnNhd upperHalf_isOpen
  rcases han.is_constant_or_isOpen upperHalf_isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [jComplex_coe, hτ] at this
    simp at this
  · exact h

theorem differentiable_expTwoPiI : Differentiable ℂ hIdem4 := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem coordinate_image_open_infinite {n : ℕ} (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (hJ2 : ModularUnlikelyIntersections.P.hLambdaBounds) (C : AlgebraicCurveData n) (P : UpperHalfPlaneParametrization n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => jComplex (P.β u k)) '' upperHalf) ∧ ((fun u => jComplex (P.β u k)) '' upperHalf).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) upperHalf :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (hIdem4 u)) upperHalf :=
    (P.diff k).comp differentiable_expTwoPiI.differentiableOn
      (fun _ hu => ModularUnlikelyIntersections.P.SectorCovers.exp_two_pi_i_mem_unit_ball2 hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) upperHalf := h1.add h2
  rcases (hd.analyticOnNhd upperHalf_isOpen).is_constant_or_isOpen upperHalf_isPreconnected with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' upperHalf) := ho upperHalf subset_rfl upperHalf_isOpen
  have hVs : (fun u => P.β u k) '' upperHalf ⊆ upperHalf := by
    rintro _ ⟨u, hu, rfl⟩
    exact ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu k
  have hVn : ((fun u => P.β u k) '' upperHalf).Nonempty := ⟨_, Complex.I, I_mem_upperHalf, rfl⟩
  have heq : (fun u => jComplex (P.β u k)) '' upperHalf = jComplex '' ((fun u => P.β u k) '' upperHalf) :=
    (Set.image_image jComplex (fun u => P.β u k) upperHalf).symm
  rw [heq]
  exact ⟨jFunction_isOpenMap2 hJ1 hJ2 _ hVs hV, ModularUnlikelyIntersections.P.SectorCovers.jInvariant_image_open_infinite hJ1 hV hVs hVn⟩

theorem indep_inter_of_curve_dimension_le_one {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (hUniformization11 : ModularUnlikelyIntersections.I.AnalyticUniformization) (hRelationPoly : ModularUnlikelyIntersections.J.ModularPolynomialExists) (map_mem3 : ModularUnlikelyIntersections.J.IsogenyRelatedOfMobius) (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (hJ2 : ModularUnlikelyIntersections.P.hLambdaBounds)
    (hPlaneInput : ShearLeading) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (hGenericPoint4 : IsModularlyGeneric T p) (C : AlgebraicCurveData n) (hZeroLocus2 : C.V = complexZeroLocus p) (P : UpperHalfPlaneParametrization n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | hNonzero
  · rw [h0]
    exact indep_empty P
  rcases hUniformization11 n C P (C.S ∩ T) hP hNonzero Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have hIMem : i ∈ T := (Finset.mem_inter.1 hi).2
  have hKMem : k ∈ T := (Finset.mem_inter.1 hk).2
  have hKS : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ upperHalf, IsModularRelated N (jComplex (P.β u k)) (jComplex (P.β u i)) :=
    ⟨_, fun u hu => map_mem3 g _ _ (ModularUnlikelyIntersections.P.SectorCovers.sector_mem_upper P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    not_isModularRelated_zero _ _ (h0 ▸ hrel Complex.I I_mem_upperHalf))
  obtain ⟨Φ, -, hΦ⟩ := hRelationPoly N hN
  obtain ⟨y, hy, hny⟩ := hGenericPoint4.2 k hKMem i hIMem N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have hEvalEq : ∀ z : Fin n → K, MvPolynomial.eval z (ratio_scalar_descends ℓ (energy Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [eval_dual_comm, eval_bivariateToMv]
    rfl
  have hNotMem : ratio_scalar_descends ℓ (energy Φ k i) ∉ p := fun h => hℓ (by rw [← hEvalEq]; exact hy _ h)
  have hfin := (hPlaneInput K n p hp hdim _ hNotMem).1
  obtain ⟨hJLeft, hJRight⟩ := coordinate_image_open_infinite hJ1 hJ2 C P hP k hKS
  apply open_inter_dense_infinite hJLeft hJRight (range_algebraMap_dense K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : jMap (P.β u) ∈ complexZeroLocus p := hZeroLocus2 ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply hJRight
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (hZeroLocus2 ▸ hP.1 u' hu' : jMap (P.β u') ∈ complexZeroLocus p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : jMap (P.β u) ∈ hypersurfaceSection p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (hPlaneInput K n p hp hdim _ hnp).2 _ hx0
  refine ⟨jMap (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = jComplex (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = jComplex (P.β u i) := (congrFun hxy i).symm
  rw [hxy, aeval_toC, hEvalEq, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end ModularUnlikelyIntersections.E.DegreeBounds5

namespace ModularUnlikelyIntersections.E

theorem independence_step_holds : IndependenceStep := by
  intro hUniformization11 hRelationPoly hAuxLemma _ hJ1 hJ2 hPlaneInput K _ _ _ n p hp hdim T hGenericPoint4 C hZeroLocus2 P hP
  exact DegreeBounds5.indep_inter_of_curve_dimension_le_one hUniformization11 hRelationPoly hAuxLemma.1 hJ1 hJ2 hPlaneInput p hp hdim T hGenericPoint4 C hZeroLocus2 P hP

theorem independence_of_inputs (hUniformization11 : ModularUnlikelyIntersections.I.AnalyticUniformization) (hPlaneInput : ShearLeading) : EuclideanPlane :=
  independence_step_holds hUniformization11 ModularUnlikelyIntersections.J.modular_polynomial_exists_spec ModularUnlikelyIntersections.J.isogeny_mobius_correspondence_spec ModularUnlikelyIntersections.J.isogeny_relation_properties_spec ModularUnlikelyIntersections.J.complex_structure_of_siegel_point
    ModularUnlikelyIntersections.J.siegel_action_properties hPlaneInput

end ModularUnlikelyIntersections.E
