/- Reading edition
Introduces an analytic implicit graph lemma, entrywise analytic matrix families and a
Cayley type relative matrix transform, proving the transform inverts the expected relation
and is analytic near the base point.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.T.TracePairingAlongGeodesics

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.CayleyChart
open Matrix Filter Topology PureShimura2.L ContractibleTraceBalls
open NormedSpace (exp)

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  [DecidableEq κ] {f : E → Matrix κ κ ℝ} {u : E → κ → ℝ} {x : E}
theorem analytic_implicit_graph [CompleteSpace E] [FiniteDimensional ℝ F] {f : E × F → F} (hAnalytic2 : AnalyticAt ℝ f (x, 0)) (l : F →ₗ[ℝ] F)
    (i : Function.Injective l) (e : ∀ᶠ v in 𝓝 0, f (x, v) = l v) :
    ∃ ψ : E → F, Tendsto ψ (𝓝 x) (𝓝 0) ∧ ∀ᶠ p in 𝓝 (x, 0), f p = 0 ↔ ψ p.1 = p.2 := by
  have := FiniteDimensional.complete ℝ F
  have d := hAnalytic2.hasStrictFDerivAt
  have hInvertible : (fderiv ℝ f (x, 0) ∘L .inr ℝ E F).IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun ((d.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      (l.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq e)) v).symm⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain hInvertible, (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInvertible).mono
    fun p k => by rwa [e.self_of_nhds, map_zero] at k⟩
def matchesActivity (f : E → Matrix κ κ ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem matchesActivity.det (h : matchesActivity f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem matchesActivity.inv2 (h : matchesActivity f x) (d : (f x).det ≠ 0) : matchesActivity (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℝ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (matchesActivity.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℝ) b)).congr (.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
omit [DecidableEq κ] in
theorem matchesActivity.analyticAt_mulVec (h : matchesActivity f x) (k : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => f y *ᵥ u y) x :=
  analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun j _ => (h i j).mul (analyticAt_pi_iff.1 k j)
omit [DecidableEq κ] [Fintype κ] in
theorem matchesActivity.ratio_scalar_descends [FiniteDimensional ℝ E] (A : Matrix κ κ ℝ) (l : E →ₗ[ℝ] Matrix κ κ ℝ) : matchesActivity (fun y => A + l y) x := fun i j =>
  analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticAt x)
end

variable {D : Datum2} {c : Vec2 D.n ℝ}
theorem eventually_mem_domain_of_mem_periods (h : c ∈ D.X) : ∀ᶠ y in 𝓝 c, y ∈ periodPoints2 D.L → y ∈ D.X := by
  have h0 := mem_periods_of_mem_domain h
  have cp : Continuous (traceForm6 D.L c) := by unfold traceForm6 twistMatrix; fun_prop
  have ce := (N.MatrixExponential.exp_properties.2 D).1
  have K : IsCompact {Y | Y ⬝ᵥ extendModuli D.L c *ᵥ Y ≤ 1} := hCompact2 (hodgeMetric_posDef2 h0) 1 (isClosed_le (by fun_prop) continuous_const) fun _ => id
  have hOpenSet : IsOpen {p : Vec2 D.n ℝ × Vec2 D.n ℝ | traceForm6 D.L c p.1 < D.n + p.2 ⬝ᵥ extendModuli D.L c *ᵥ p.2} :=
    isOpen_lt (cp.comp continuous_fst) (by fun_prop)
  have c2 : Continuous fun p : Vec2 D.n ℝ × Vec2 D.n ℝ => exp (ad D.L ℝ (-p.2)) *ᵥ p.1 :=
    (ce.comp' continuous_snd.neg).matrix_mulVec continuous_fst
  have hOpenDet := IsOpen.preimage c2 (isOpen_ne_fun (f := fun z => (4 + (ad D.L ℝ c - ad D.L ℝ z) ^ 2).det) (by fun_prop)
    (continuous_const (y := 0)))
  have o := hOpenSet.union hOpenDet
  generalize hO : (_ ∪ _ : Set (Vec2 D.n ℝ × Vec2 D.n ℝ)) = O at o
  filter_upwards [(cp.tendsto c).eventually_le_const ((pairing_self_eq_dim h0).trans_lt (lt_add_one _)),
    K.eventually_forall_of_forall_eventually (x₀ := c) (P := fun y Y => (y, Y) ∈ O) fun Y _ => o.mem_nhds (hO.le <| by
      by_cases z : Y = 0
      · exact .inr (by simpa [z, ad_zero] using (PosDef.ofNat 4).det_pos.ne')
      · exact .inl ((pairing_self_eq_dim h0).trans_lt (lt_add_of_pos_right _ ((hodgeMetric_posDef2 h0).dotProduct_mulVec_pos z))))] with y a b m
  obtain ⟨Y, p, z, k, t, rfl⟩ := isActiveSlot h0 m
  have := low h0 p
  rw [traceForm6, upperTail, p.exists_lattice_matrix_factorization h0 rfl, ← p.exists_lattice_matrix_factorization h0 t] at this
  have d := (hO.ge (b Y (le_of_add_le_add_left (this.trans a)))).resolve_left this.not_gt
  rw [Set.mem_preimage, mulVec_mulVec, ad_neg, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec] at d
  rw [target_matches h0 k t d]
  exact exp_ad_mem_hermitianDomain Y h

theorem liftArgumentPerm {n : ℕ} {A : SquareMatrix n ℝ} {v : Vec2 n ℝ} {t : ℝ} (p : A *ᵥ A *ᵥ v = -v) (e : exp (t • A) *ᵥ v = v)
    (e' : exp (t • A) *ᵥ A *ᵥ v = A *ᵥ v) (z : Complex.exp (t * Complex.I) ≠ 1) : v = 0 := by
  have k : Real.cos t • v - Real.sin t • A *ᵥ v = v := dotProduct_eq _ _ fun u => by
    have d := fun t => (((Real.hasDerivAt_cos t).fun_mul (EntrywiseAnalyticAt.G.hasDerivAt_bilinear_exp_smul A u v t)).fun_sub ((Real.hasDerivAt_sin t).fun_mul
      (EntrywiseAnalyticAt.G.hasDerivAt_bilinear_exp_smul A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [p, mulVec_neg, dotProduct_neg]; ring)
    simpa [e, e', dotProduct_comm _ u, -mulVec_mulVec] using
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have k' := congrArg (A *ᵥ ·) k
  simp only [mulVec_sub, mulVec_smul, p] at k'
  have s := Real.sin_sq_add_cos_sq t
  refine (smul_eq_zero.1 (show ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • v = 0 by
    linear_combination (norm := module) (Real.cos t - 1) • k + Real.sin t • k')).resolve_left fun q => z ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show Real.cos t = 1 by nlinarith,
    show Real.sin t = 0 by nlinarith]
  simp

variable (c) in
def cayleyDenominator (y : Vec2 D.n ℝ) : SquareMatrix D.n ℝ := (1 + ad D.L ℝ c ^ 2 - ad D.L ℝ c) + ad D.L ℝ y * ad D.L ℝ c ^ 2
variable (c) in
def cayleyCoordinate (y : Vec2 D.n ℝ) : Vec2 D.n ℝ := (cayleyDenominator c y)⁻¹ *ᵥ (y - c)
theorem cayleyCoordinate_eq {b y : Vec2 D.n ℝ} (p : weightAt D.L c b) (e : (1 - ad D.L ℝ b) *ᵥ y = (1 + ad D.L ℝ b) *ᵥ c) (d : (cayleyDenominator c y).det ≠ 0) :
    cayleyCoordinate c y = b := by
  rw [cayleyCoordinate, show y - c = cayleyDenominator c y *ᵥ b from ?_, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  simp only [cayleyDenominator, add_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, isOdd_iff_ad_sq.1 p, mulVec_neg, ad_mul_vec_antisymm b] at e ⊢
  linear_combination (norm := module) e

theorem perm_apply_eq_of_fixes_torsion : CommutationCriterion := fun D c h t z => by
  have h0 := mem_periods_of_mem_domain h
  have am : matchesActivity (cayleyDenominator c) c := matchesActivity.ratio_scalar_descends _ (LinearMap.mulRight ℝ _ ∘ₗ adLinear D.L ℝ)
  have d0 : (cayleyDenominator c c).det ≠ 0 := by
    rw [show cayleyDenominator c c = (1 - ad D.L ℝ c) * (1 - ad D.L ℝ c) by
      rw [cayleyDenominator]; linear_combination (norm := noncomm_ring) h0.1, det_mul]
    exact mul_self_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2)).symm.trans_ne (by
      rw [show (1 - ad D.L ℝ c) * (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2) = 1 + 1 by
        linear_combination (norm := noncomm_ring) -h0.1]
      exact (PosDef.one.add PosDef.one).det_pos.ne')))
  have d1 := am.det.continuousAt.eventually_ne d0
  have hAnalytic : AnalyticAt ℝ (cayleyCoordinate c) c := (am.inv2 d0).analyticAt_mulVec (analyticAt_id.sub analyticAt_const)
  have ap : AnalyticAt ℝ (twistedBlock D.L c) 0 := (((matchesActivity.ratio_scalar_descends 1 (-adLinear D.L ℝ)).inv2 (by simp)).analyticAt_mulVec ((matchesActivity.ratio_scalar_descends 1 (adLinear D.L ℝ)).analyticAt_mulVec
    (analyticAt_const (v := c)))).congr (.of_forall fun b => by simp only [twistedBlock, mulVec_mulVec, sub_eq_add_neg]; rfl)
  have hm := exp_ad_intertwines_ad (L := D.L) (t • c)
  have g1 : exp (ad D.L ℝ (t • c)) *ᵥ c = c := ((N.MatrixExponential.exp_properties.1 _ _).1 0 c (by
    rw [ad_smul, smul_mulVec, ad_mulVec_self, smul_zero, zero_smul])).trans (by simp)
  have g2 := hm.monoElt c
  have hEigAux := fun v p e e' => liftArgumentPerm (A := ad D.L ℝ c) (v := v) p e e' z
  rw [g1] at g2
  rw [← ad_smul] at hEigAux
  generalize exp (ad D.L ℝ (t • c)) = g₀ at hm g1 g2 hEigAux
  obtain ⟨π, p1, p2⟩ : ∃ π : Vec2 D.n ℝ →L[ℝ] Vec2 D.n ℝ, (∀ v, weightAt D.L c (π v)) ∧ ∀ v, weightAt D.L c v → π v = v :=
    ⟨LinearMap.toContinuousLinearMap ((ad D.L ℝ c).mulVecLin ∘ₗ (-(ad D.L ℝ c).mulVecLin)), fun v => isOdd_ad_self h0 _,
      fun v p => (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (isOdd_iff_ad_sq.1 p))⟩
  have hMemG : ∀ v, weightAt D.L c (g₀ *ᵥ π v) := fun v => isOdd_iff_ad_sq.2 (by rw [← g2, ← g2, isOdd_iff_ad_sq.1 (p1 v), mulVec_neg])
  have a1 : AnalyticAt ℝ (fun v => twistedBlock D.L c (π v)) 0 := ap.comp_of_eq (π.analyticAt 0) (map_zero π)
  have e1 : twistedBlock D.L c (π 0) = c := by rw [map_zero]; exact (zero_mem_and_eq h0).2.symm
  have a2 : AnalyticAt ℝ (fun p : (Fin D.n → Fin D.n → ℝ) × Vec2 D.n ℝ => of p.1 *ᵥ twistedBlock D.L c (π p.2)) (g₀, 0) :=
    matchesActivity.analyticAt_mulVec (fun i j => show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × Vec2 D.n ℝ => y.1 i j) _ from
      analyticAt_pi_iff.1 (show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × Vec2 D.n ℝ => y.1 i) _ from
        analyticAt_pi_iff.1 analyticAt_fst i) j) (a1.comp_of_eq analyticAt_snd rfl)
  have e2 : g₀ *ᵥ twistedBlock D.L c (π 0) = c := by rw [e1, g1]
  have d2 := (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 e2).le).eventually (d1.and (eventually_mem_domain_of_mem_periods h))
  have hEventMem : ∀ᶠ v in 𝓝 0, π v ∈ L.shiftedVertexProduct D.L c := ((π.continuous.tendsto' 0 0 (map_zero π)).eventually
    (anti_fixed_ball_mem_nhds h0 (zero_mem_and_eq h0).1)).mono fun v k => k (p1 v)
  obtain ⟨ψ, s1, s2⟩ := analytic_implicit_graph (E := Fin D.n → Fin D.n → ℝ) (f := fun p : (Fin D.n → Fin D.n → ℝ) × Vec2 D.n ℝ => cayleyCoordinate c (of p.1 *ᵥ twistedBlock D.L c (π p.2)) - p.2) (x := g₀)
    ((hAnalytic.comp_of_eq a2 e2).sub analyticAt_snd) (g₀.mulVecLin ∘ₗ π.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).2 fun v k => by
      have k : g₀ *ᵥ π v = v := sub_eq_zero.1 k
      have p := k ▸ hMemG v
      rw [p2 v p] at k
      exact hEigAux v (isOdd_iff_ad_sq.1 p) k (by rw [g2, k]))
    ((hEventMem.and ((Continuous.prodMk_right g₀).continuousAt.eventually d2)).mono fun v k => congrArg (· - v) (cayleyCoordinate_eq (hMemG v) (by
      have := congrArg (g₀ *ᵥ ·) ((cayley_eq_iff (z := c) k.1).1 rfl)
      simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, hm.monoElt, g1] at this ⊢
      exact this) k.2.1))
  obtain ⟨A, u1, B, hBSpec, hProdSpec⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := g₀) (y := (0 : Vec2 D.n ℝ))).ge (s2.and d2))
  have hInverse : ∀ y ∈ D.X, (cayleyDenominator c y).det ≠ 0 → twistedBlock D.L c (π (cayleyCoordinate c y)) = y := fun y m d => by
    obtain ⟨b, q, rfl⟩ := (hermitianDomain_complexModel_eq_image h0).1.le ((component_eq_domain h).ge m)
    rw [cayleyCoordinate_eq q.1 ((cayley_eq_iff q).1 rfl) d, p2 b q.1]
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (d1.and ((hAnalytic.continuousAt.tendsto.mono_right (congrArg 𝓝
    (show cayleyCoordinate c c = 0 by rw [cayleyCoordinate, sub_self, mulVec_zero])).le).eventually hBSpec))), fun O o => ?_⟩
  have hMemX : ∀ v, π v ∈ L.shiftedVertexProduct D.L c → twistedBlock D.L c (π v) ∈ D.X := fun v k => (component_eq_domain h).le ((hermitianDomain_complexModel_eq_image h0).1.ge ⟨_, k, rfl⟩)
  filter_upwards [u1, s1.eventually (hBSpec.and (hEventMem.and ((tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e1).le, hEventMem.mono hMemX⟩).eventually o)))] with g k1_2 k2 a
  obtain ⟨v1, v2, v3⟩ := hProdSpec k1_2 k2.1
  refine ⟨_, k2.2.2, (hInverse _ (v3 (harm.periodPoints2 a.2 (mul_nonsing_inv g a.1) (mem_periods_of_mem_domain (hMemX _ k2.2.1)))) v2).symm.trans
    (congrArg (fun v => twistedBlock D.L c (π v)) (sub_eq_zero.1 (v1.2 rfl))), fun q m e => (hInverse q m.1 m.2.1).symm.trans
    (congrArg (fun v => twistedBlock D.L c (π v)) ((hProdSpec k1_2 m.2.2).1.1 (sub_eq_zero.2 ?_)).symm)⟩
  exact congrArg (cayleyCoordinate c) ((congrArg (g *ᵥ ·) (hInverse q m.1 m.2.1)).trans e)

end PureShimura2.scaleFactor5.CayleyChart
