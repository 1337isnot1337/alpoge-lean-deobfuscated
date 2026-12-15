/- Reading edition
Shows rings of germs are closed under sums, determinants and adjugates, that polynomials
over K stay nonzero at algebraically independent points, and builds simultaneous analytic
solutions to defining polynomial equations.
-/

import Mathlib
import P.MixedShimura.A.AlgebraicAnalyticUniformizationConditions
import P.Siegel.M.MatrixDerivativeFunctionals
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial rename)

section
variable {X ι n : Type} {𝒩 : Subring (X → ℂ)}
theorem hSum9 (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) : (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem eval_mem4 [Fintype ι] {K : Subfield ℂ} (hK : ∀ t ∈ K, (fun _ => t) ∈ 𝒩) {φ : X → ι → ℂ}
    (h : ∀ i, (fun w => φ w i) ∈ 𝒩) {R : MvPolynomial ι ℂ} (hR : Over K R) : (fun w => eval (φ w) R) ∈ 𝒩 := by
  simp only [MvPolynomial.eval_eq']
  refine hSum9 _ fun α => 𝒩.mul_mem (hK _ (hR α)) ?_
  have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (h i) (α i)
  rwa [Finset.prod_fn] at h1
theorem det_and_adjugate_mem [Fintype n] [DecidableEq n] {N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => N x i j) ∈ 𝒩) :
    (fun x => (N x).det) ∈ 𝒩 ∧ ∀ i j, (fun x => (N x).adjugate i j) ∈ 𝒩 := by
  let N' : Matrix n n 𝒩 := of fun i j => ⟨_, h i j⟩
  let φ : X → 𝒩 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒩.subtype
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert (N'.adjugate i j).2 using 1
    exact funext fun x => (congrFun (congrFun ((φ x).map_adjugate N') i) j).symm
end

theorem eval_ne_zero_of_algebraicIndependent {d : Type} {K : Subfield ℂ} {a : d → ℂ} (ha : AlgebraicIndependent K a) {h : MvPolynomial d ℂ}
    (hK : Over K h) (h0 : h ≠ 0) : eval a h ≠ 0 := fun e => by
  have e1 : MvPolynomial.map (algebraMap K ℂ) (∑ α ∈ h.support, monomial α (⟨_, hK α⟩ : K)) = h := by
    simp only [map_sum, MvPolynomial.map_monomial]
    exact h.as_sum.symm
  rw [← e1, MvPolynomial.eval_map] at e
  rw [algebraicIndependent_iff.1 ha _ e, map_zero] at e1
  exact h0 e1.symm

theorem algebraic_over_extend_inl {d1 d2 : Type} {K : Subfield ℂ} {a : d1 ⊕ d2 → ℂ} {t : ℂ} (h : hasPolynomialRelation K (a ∘ .inl) t) : hasPolynomialRelation K a t := by
  obtain ⟨P, h0, h1, h2⟩ := h
  refine ⟨P.map (rename (R := ℂ) Sum.inl).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 h0, fun k α => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    change (rename Sum.inl (P.coeff k)).coeff α ∈ K
    by_cases e : (rename Sum.inl (P.coeff k)).coeff α = 0
    · rw [e]; exact K.zero_mem
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact h1 k u
  · rw [← h2, polyEvalAt, polyEvalAt, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun R => MvPolynomial.eval_rename _ _ R

theorem isAlgebraicAnalyticAt_congr {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ} {ψ ψ' : (d → ℂ) → ℂ} (h : isAlgebraicAnalyticAt K a ψ)
    (e : ∀ᶠ w in 𝓝 a, ψ w = ψ' w) : isAlgebraicAnalyticAt K a ψ' :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ hw => hw.2 ▸ hw.1⟩

theorem exists_simultaneous_defining_data (c0 : Siegel2.AnalyticUniformization.ArithmeticComputability) (polynomial_bezout_preparation : PolynomialBezoutPreparation) {d ι : Type} [Fintype d] [Fintype ι] {K : Subfield ℂ} {a : d → ℂ}
    (ha : AlgebraicIndependent K a) (t : ι → ℂ) (ht : ∀ j, hasPolynomialRelation K a (t j)) :
    ∃ (Q : DefiningMatrices d ι) (φ : (d → ℂ) → ι → ℂ), eval a Q.h ≠ 0 ∧ φ a = t ∧ ∀ j, coefficientsOver K (Q.P j) ∧
      isAlgebraicAnalyticAt K a (fun w => φ w j) ∧ ∀ᶠ w in 𝓝 a, polyEvalAt (Q.P j) w (φ w j) = 0 := by
  choose P h0 h1 h2 using ht
  obtain ⟨Q, hQSpec31, hQDeg6⟩ := polynomial_bezout_preparation d ι K P fun j => ⟨h0 j, h1 j⟩
  have theta_structure_properties := eval_ne_zero_of_algebraicIndependent ha hQSpec31 Q.ne
  have r1 : ∀ j, polyEvalAt (Q.P j) a (t j) = 0 := fun j => by
    obtain ⟨n, -, R, e⟩ := (hQDeg6 j).2.1
    have e1 := congrArg (fun S => polyEvalAt S a (t j)) e
    have e2 : (Polynomial.map (eval a) (P j)).eval (t j) = 0 := h2 j
    simp only [polyEvalAt, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, e2,
      zero_mul] at e1
    exact pow_eq_zero_iff'.1 e1 |>.1
  have r2 : ∀ j, polyEvalAt (Polynomial.derivative (Q.P j)) a (t j) ≠ 0 := fun j e => by
    obtain ⟨u, v, e0⟩ := Q.sep j
    have e1 := congrArg (fun S => polyEvalAt S a (t j)) e0
    have e2 := r1 j
    unfold polyEvalAt at e e1 e2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, e, e2, mul_zero,
      add_zero, Polynomial.map_C, Polynomial.eval_C] at e1
    exact theta_structure_properties e1.symm
  choose φ p1 p2 hStep16 _ using fun j => c0 d _ a _ (r1 j) (r2 j)
  exact ⟨Q, fun w j => φ j w, theta_structure_properties, funext p2, fun j => ⟨(hQDeg6 j).1, ⟨p1 j, _, fun e => r2 j (by simp [e, polyEvalAt]), (hQDeg6 j).1,
    hStep16 j⟩, hStep16 j⟩⟩

theorem algebraic_analytic_assembly_proof : LocalParametrizationReduction := by
  intro u1 hLeMul c0 hPeriod hFrame polynomial_bezout_preparation hAnalyticRing exists_fraction_subring_extension G m d1 d2 _ _ _ _ _ U v1 C K 𝒢 a σ y v hV sep full fin hValuationCriterion hAuxCondition ha hσ hx hy hDetAux flag
  obtain ⟨𝒩, hN, hK, hX, h⟩ := hAnalyticRing _ K a ha
  have hAnalytic2 : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have flat : ∀ ψ ∈ 𝒩, hasPolynomialRelation K (a ∘ .inl) (ψ a) → ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ ψ a z = 0 := by
    intro ψ hψ ⟨P, p0, p1, p2⟩
    have h1 : (fun w : d1 ⊕ d2 → ℂ => polyEvalAt P (fun i => w (.inl i)) (ψ w)) ∈ 𝒩 := by
      simp only [polyEvalAt, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact hSum9 _ fun k => 𝒩.mul_mem (eval_mem4 hK (fun i => hX _) (p1 k)) (𝒩.pow_mem hψ k)
    obtain ⟨D, d1, d2, d3⟩ := _root_.eventually_nhds_iff.1
      (((h _ h1).2.2.1 p2).and (hAnalytic2 ψ hψ).eventually_analyticAt)
    exact hPeriod.2 _ _ D ψ d2 (fun w hw => (d1 w hw).2) ⟨P, p0, fun w hw => (d1 w hw).1⟩ a d3
  obtain ⟨Q, φ, hQSpec31, hQDeg6, theta_structure_properties⟩ := exists_simultaneous_defining_data c0 polynomial_bezout_preparation ha (Sum.elim (U.x v) fun x : hNLeMul3 G × hNLeMul3 G => y x.1 x.2)
    (by rintro (j | j); exacts [algebraic_over_extend_inl (hx j), hy _ _])
  obtain ⟨Q', τ, -, t2, hTauProperties⟩ := exists_simultaneous_defining_data c0 polynomial_bezout_preparation ha σ fun p => algebraic_over_extend_inl (hσ p)
  have hTauCoordMem : ∀ p, (fun w => τ w p) ∈ 𝒩 := fun p => (hN _).2 (hTauProperties p).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d1 ⊕ d2 → ℂ) → m → ℂ, ∀ w j, ξ w j = φ w (.inl j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨matrixPart, hgm⟩ : ∃ matrixPart : (d1 ⊕ d2 → ℂ) → MatrixFamily G ℂ, ∀ w i j, matrixPart w i j = φ w (.inr (i, j)) :=
    ⟨fun w => of fun i j => φ w (.inr (i, j)), fun _ _ _ => rfl⟩
  have hXiCoordMem : ∀ j, (fun w => ξ w j) ∈ 𝒩 := fun j => by simp only [hξ]; exact (hN _).2 (theta_structure_properties _).2.1
  have hMatrixEntryMem : ∀ i j, (fun w => matrixPart w i j) ∈ 𝒩 := fun i j => by simp only [hgm]; exact (hN _).2 (theta_structure_properties _).2.1
  have hXiAtA : ξ a = U.x v := funext fun j => by rw [hξ, hQDeg6]; rfl
  have ga : matrixPart a = y := Matrix.ext fun i j => by rw [hgm, hQDeg6]; rfl
  obtain ⟨hW, hμ⟩ := full.all
  obtain ⟨ψ, l1, hPsiAtBase, hPsiLocal⟩ := exists_fraction_subring_extension G m U C.f sep v hV (C.chart2 v (hW ▸ hV))
  rw [← hXiAtA] at l1 hPsiAtBase hPsiLocal
  have hXiAnalytic : AnalyticAt ℂ ξ a := analyticAt_pi_iff.2 fun j => hAnalytic2 _ (hXiCoordMem j)
  have hXiAnalytic2 : AnalyticAt ℂ (fun w => ξ w ∘ C.f) a := analyticAt_pi_iff.2 fun p => hAnalytic2 _ (hXiCoordMem (C.f p))
  obtain ⟨s, hs⟩ : ∃ s : (d1 ⊕ d2 → ℂ) → Point3 G, s = ψ ∘ fun w => ξ w ∘ C.f := ⟨_, rfl⟩
  have as : AnalyticAt ℂ s a := hs ▸ l1.comp (f := fun w => ξ w ∘ C.f) hXiAnalytic2
  have hSAtA : s a = v := by rw [hs]; exact hPsiAtBase
  have hImageIffVanishes : ∀ z, z ∈ U.x '' U.Ω ↔ ∀ P ∈ 𝒢, eval z P = 0 := fun z => by
    rw [← hAuxCondition.2, MvPolynomial.zeroLocus_span]; rfl
  have e1 : ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w := by
    filter_upwards [hXiAnalytic.continuousAt.eventually hPsiLocal, fin.eventually_all.2 fun P hP =>
      (h _ (eval_mem4 hK hXiCoordMem (hValuationCriterion P hP))).2.2.1 ((hImageIffVanishes _).1 ⟨v, hV, hXiAtA.symm⟩ P hP)] with w k1_2 k2
    rw [hs]
    exact k1_2 ((hImageIffVanishes _).2 k2)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w ∧ s w ∈ U.Ω ∧
      AnalyticAt ℂ s w ∧ (∀ x : hNLeMul3 G × hNLeMul3 G, AnalyticAt ℂ (fun w => matrixPart w x.1 x.2) w) ∧ eval w Q.h ≠ 0 ∧
      (matrixPart w).det ≠ 0 ∧ ∀ j, polyEvalAt (Q.P j) w (φ w j) = 0 from
    e1.and ((as.continuousAt.eventually (U.isOpen.mem_nhds (hSAtA ▸ hV))).and (as.eventually_analyticAt.and
      ((eventually_all.2 fun x : hNLeMul3 G × hNLeMul3 G => (hAnalytic2 _ (hMatrixEntryMem x.1 x.2)).eventually_analyticAt).and
        (((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hQSpec31).and
          (((hAnalytic2 _ (det_and_adjugate_mem hMatrixEntryMem).1).continuousAt.eventually_ne (ga ▸ hDetAux)).and (eventually_all.2 fun j => (theta_structure_properties j).2.2)))))))
  choose n hn using full.projective_chart_result_of_embedding
  obtain ⟨E, hE⟩ : ∃ E : (d1 ⊕ d2 → ℂ) → (d1 ⊕ d2 → ℂ) → MatrixFamily G ℂ, ∀ w z, E w z = hNoPrimeFactor ℂ matrixPart w z -
    matrixPart w * ∑ k, fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : MatrixFamily G ℂ) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ w ∈ ball a ε, (∀ z, hNoPrimeFactor ℂ (fun w => matrixPart w * (C.baseForm (s w))⁻¹) w z = E w z * (C.baseForm (s w))⁻¹) ∧
      ∀ i, logDeriv2 (fun w => matrixPart w * (C.baseForm (s w))⁻¹) i w = E w (Pi.single i 1) * (matrixPart w)⁻¹ := by
    intro w hw
    obtain ⟨k1_2, k2, hLocalCondition, hLocalRelation, -⟩ := hb w hw
    have hChartNeZero := (C.ne _ (hW ▸ k2)).2
    have u := isUnit_iff_ne_zero.2 hChartNeZero
    have g1 : matrixAnalyticOn ℂ (fun w => C.baseForm (s w)) {w} := fun i j x hx => by
      rw [hx]
      exact AnalyticAt.comp (g := fun v => C.baseForm v i j) (f := s) (C.entryAnalytic i j _ k2) hLocalCondition
    have g2 : matrixAnalyticOn ℂ matrixPart {w} := fun i j x hx => by rw [hx]; exact hLocalRelation (i, j)
    have hDerivMulInv : ∀ z, hNoPrimeFactor ℂ (fun w => matrixPart w * (C.baseForm (s w))⁻¹) w z = E w z * (C.baseForm (s w))⁻¹ := fun z => by
      have c1 := C.conn _ (hW ▸ k2) (fderiv ℂ s w z)
      simp only [hμ, Pi.one_apply, inv_one, one_smul] at c1
      have c2 : ∀ k, fderiv ℂ (fun y => U.x y (C.f k)) (s w) (fderiv ℂ s w z) • C.B k (s w) =
          fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : MatrixFamily G ℂ) := fun k => by
        have hXiCoordEventuallyEq : (fun w => ξ w (C.f k)) =ᶠ[𝓝 w] (fun y => U.x y (C.f k)) ∘ s :=
          (isOpen_ball.eventually_mem hw).mono fun x hx => (congrFun (hb x hx).1 _).symm
        rw [hXiCoordEventuallyEq.fderiv_eq, fderiv_comp w (analyticAt_pi_iff.1 (U.hAnalytic2 _ k2) _).differentiableAt hLocalCondition.differentiableAt]
        congr 1
        exact Matrix.ext fun i j => by rw [hn k i j _ k2, k1_2]; rfl
      rw [((u1 ℂ _ {w}).1 _ _ _ _ _ g2 (((u1 ℂ _ {w}).2.2 _ _ g1).2.2 fun x hx => by rw [hx]; exact hChartNeZero)).2 w rfl,
        (hLeMul ℂ _ _ _ w z g1 hChartNeZero).1, matrixFderiv_comp (f := C.baseForm) (fun i j => (C.entryAnalytic i j _ k2).differentiableAt)
          hLocalCondition.differentiableAt, c1, Matrix.nonsing_inv_mul_cancel_left _ _ u, hE, Matrix.sub_mul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.mul_assoc]
      simp only [c2]
    exact ⟨hDerivMulInv, fun i => by
      rw [logDeriv2, hDerivMulInv, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ u]⟩
  have hXiDerivVanishes : ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → ∀ j, fderiv ℂ (fun w => ξ w j) a z = 0 :=
    fun z hz j => flat _ (hXiCoordMem j) (by simpa only [hXiAtA] using hx j) z hz
  have hKeyAtA := key a (mem_ball_self hε)
  refine ⟨Q, ball a ε, s, matrixPart, ⟨⟨isOpen_ball, convex_ball a ε, mem_ball_self hε⟩,
    ⟨fun w hw => (hb w hw).2.2.1, fun i j w hw => (hb w hw).2.2.2.1 (i, j)⟩, fun w hw => ?_, ?_⟩, hSAtA, ga,
    fun j => (theta_structure_properties j).1, fun j => isAlgebraicAnalyticAt_congr ((hN _).1 (hXiCoordMem j)) (e1.mono fun w hw => (congrFun hw j).symm),
    fun z hz => ?_, fun i p q => ?_, fun i => ?_, fun δ hδ e => ?_⟩
  · obtain ⟨k1_2, k2, -, -, hBallAux, hBallRelation, hBallConclusion⟩ := hb w hw
    refine ⟨⟨hBallAux, k2, ?_⟩, hBallRelation⟩
    rintro (j | j)
    · rw [← hBallConclusion (.inl j), ← hξ, ← k1_2]; rfl
    · rw [← hBallConclusion (.inr j), ← hgm]; rfl
  · rw [ga, hSAtA, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hDetAux)]
  · have h1 : fderiv ℂ (fun w => ξ w ∘ C.f) a z = 0 := by
      rw [show (fun w => ξ w ∘ C.f) = fun w p => ξ w (C.f p) from rfl,
        fderiv_pi fun p => (hAnalytic2 _ (hXiCoordMem (C.f p))).differentiableAt]
      exact funext fun p => hXiDerivVanishes z hz _
    rw [hs, fderiv_comp a l1.differentiableAt hXiAnalytic2.differentiableAt, ContinuousLinearMap.comp_apply, h1, map_zero]
  · refine isAlgebraicAnalyticAt_congr (ψ := fun w => (E w (Pi.single i 1) * (matrixPart w)⁻¹) p q) ((hN _).1 ?_)
      (Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => congrFun (congrFun ((key w hw).2 i).symm p) q)
    simp only [hE, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv, smul_eq_mul, of_apply, hNoPrimeFactor]
    exact hSum9 _ fun l => 𝒩.mul_mem (𝒩.sub_mem ((h _ (hMatrixEntryMem p l)).1 i) (hSum9 _ fun l' => 𝒩.mul_mem (hMatrixEntryMem p l')
      (hSum9 _ fun k => 𝒩.mul_mem ((h _ (hXiCoordMem _)).1 i) (hXiCoordMem _))))
      (𝒩.mul_mem ((h _ (det_and_adjugate_mem hMatrixEntryMem).1).2.1 (ga ▸ hDetAux)) ((det_and_adjugate_mem hMatrixEntryMem).2 l q))
  · have hz : ∀ j, (Pi.single (.inr i) 1 : d1 ⊕ d2 → ℂ) (.inl j) = 0 := fun j => Pi.single_eq_of_ne Sum.inl_ne_inr 1
    have hSymTauEntryMem : ∀ p q, (fun w => sym (τ w) p q) ∈ 𝒩 := fun p q => by
      by_cases e : p ≤ q
      · simp only [sym, of_apply, dif_pos e]; exact hTauCoordMem _
      · simp only [sym, of_apply, dif_neg e]; exact hTauCoordMem _
    rw [hKeyAtA.2, hE, ← t2]
    simp only [hXiDerivVanishes _ hz, zero_smul, Finset.sum_const_zero, Matrix.mul_zero, sub_zero]
    refine hFrame G _ matrixPart τ a _ (fun p q x hx => by rw [hx]; exact hAnalytic2 _ (hMatrixEntryMem p q))
      (analyticAt_pi_iff.2 fun p => hAnalytic2 _ (hTauCoordMem p)) ?_ (ga ▸ hDetAux) ?_
    · refine (eventually_all.2 fun x : Fin G × Fin G => (h _ (𝒩.sub_mem (hMatrixEntryMem (.inl x.1) (.inr x.2))
        (hSum9 Finset.univ fun l => 𝒩.mul_mem (hSymTauEntryMem x.1 l) (hMatrixEntryMem (.inr l) (.inr x.2))))).2.2.1 ?_).mono fun w hw =>
          Matrix.ext fun p q => sub_eq_zero.1 (hw (p, q))
      rw [← ga, ← t2] at flag
      exact sub_eq_zero.2 (congrFun (congrFun flag x.1) x.2)
    · rw [fderiv_pi fun p => (hAnalytic2 _ (hTauCoordMem p)).differentiableAt]
      exact funext fun p => flat _ (hTauCoordMem p) (by simpa only [t2] using hσ p) _ hz
  · have h1 : hNoPrimeFactor ℂ matrixPart a (fun i => δ (a i)) = y.map δ :=
      Matrix.ext fun i j => ((h _ (hMatrixEntryMem i j)).2.2.2 δ hδ).symm.trans (by rw [← ga]; rfl)
    have h2 : ∀ k, fderiv ℂ (fun w => ξ w (C.f k)) a (fun i => δ (a i)) • (of fun i j => ξ a (n k i j) : MatrixFamily G ℂ) =
        δ (U.x v (C.f k)) • C.B k v := fun k => by
      rw [← (h _ (hXiCoordMem (C.f k))).2.2.2 δ hδ, hXiAtA]
      congr 1
      exact Matrix.ext fun i j => (hn k i j v hV).symm
    rw [hKeyAtA.1, hE, h1, ga]
    simp only [h2]
    rw [← e, sub_self, Matrix.zero_mul]

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
