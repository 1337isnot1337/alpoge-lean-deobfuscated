/- Reading edition
Shows exponential growth is preserved by finite linear combinations, builds the continuous
linear equivalence given by left multiplication with an invertible matrix on flattened
matrices, and derives a Lie envelope reduction.
-/

import Mathlib
import P.MixedShimura.A.AlgebraicAnalyticUniformizationConditions
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
import P.Siegel.F.FrameChartAndUniformizationAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exp_poly_linear_combination {κ : Type} [Fintype κ] (t : κ → ℂ) (F : κ → ℂ → ℂ) (h : ∀ k, ExpGrowthBounded (F k)) :
    ExpGrowthBounded fun u => ∑ k, t k * F k u := by
  choose C hC using h
  refine ⟨∑ k, (‖t k‖ + 1) * |C k|, fun u h1 h2 => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : |C k| ≤ ∑ k, (‖t k‖ + 1) * |C k| :=
    (le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans
      (Finset.single_le_sum (f := fun k => (‖t k‖ + 1) * |C k|) (fun k _ => by positivity) (Finset.mem_univ k))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (by simp) ((hC k u h1 h2).trans ?_) (norm_nonneg _) (by positivity)
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) (by linarith))) (Real.exp_pos _).le (abs_nonneg _)

theorem IsAdmissibleUniformization.lift {g r : ℕ} {m : Type} [Fintype m] {U : Uniform2 (g + r) m} (hU : IsAdmissibleUniformization U) {β : ℂ → Point3 (g + r)}
    (hβ : IsAdmissibleCurve2 U β) : ∃ C : ℝ, ∀ u ∈ upperHalf, ∀ i j, |(hSignSq (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
  obtain ⟨C, hC⟩ := hU.tagCoordMap
  obtain ⟨-, hm, C', hC'⟩ := hβ
  refine ⟨|C| * (2 + |C'|), fun u hu i j => (hC _ (hm hu) i j).trans ?_⟩
  have hy : 0 < u.im := hu
  have h0 := norm_nonneg (U.x (β u))
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_self (show 0 ≤ 2 + |C'| by positivity)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (by nlinarith) (Real.log_nonneg (by linarith)) (abs_nonneg _)

def leftMulFlattenEquiv {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    (n × n → ℂ) ≃L[ℂ] (n × n → ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y x => (A * of fun i j => y (i, j)) x.1 x.2
    map_add' := fun y y' => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c y => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
        mul_left_comm]
    invFun := fun y x => (A⁻¹ * of fun i j => y (i, j)) x.1 x.2
    left_inv := fun y => by
      funext x
      exact congrFun (congrFun (nonsing_inv_mul_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2
    right_inv := fun y => by
      funext x
      exact congrFun (congrFun (mul_nonsing_inv_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2 }

theorem lie_envelope_reduction : LieEnvelopeReduction := by
  intro _ c1 hAnalyticInput hTagCapacity t1 cover_of_family root hConnCover fix hProjMono hAngleMono exists_bounded_extension_datum top g r m d _ _ _ U v1 C Q D a s castIntegralMatrix A hU hF hS c H hdn hIndependent hom
  obtain ⟨⟨hErrorDef, hDAux, ha⟩, ⟨hs, hg⟩, hSolution, hHouseOneLe⟩ := hS
  have hD : ∀ᶠ w in 𝓝 a, w ∈ D := hErrorDef.mem_nhds ha
  have hW : ∀ w ∈ D, s w ∈ C.W := fun w hw => hF.all.1 ▸ (hSolution w hw).1.2.1
  have hDetNe : ∀ w ∈ D, (C.baseForm (s w)).det ≠ 0 := fun w hw => (C.ne _ (hW w hw)).2
  have hA : A.det ≠ 0 := fun h0 => hDetNe a ha (by rw [← hHouseOneLe, det_mul, h0, zero_mul])
  have hG : C.G = C.baseForm := funext fun v => by simp [LocalChartModel.G, hF.all.2]
  have hAnalyticMat : matrixAnalyticOn ℂ (fun w => A * castIntegralMatrix w) D := fun i j w hw =>
    analyticAt_matrix_mul_entry (f := fun _ => A) (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) i j
  have hc : matrixAnalyticOn ℂ c D := fun i j w hw => analyticAt_matrix_mul_entry (fun i j => hAnalyticMat i j w hw)
    (analyticAt_inv_entry2 (fun i j => AnalyticAt.comp (g := fun v => C.baseForm v i j) (C.entryAnalytic i j _ (C.sub (hW w hw))) (hs w hw))
      (hDetNe w hw)) i j
  have hcd : ∀ w ∈ D, (c w).det ≠ 0 := fun w hw => by
    simp only [c, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero hA (hSolution w hw).2) (inv_ne_zero (hDetNe w hw))
  have hc1 : c a = 1 := by
    simp only [c, hHouseOneLe]
    exact mul_nonsing_inv _ (hDetNe a ha).isUnit
  have hCapApplied := hTagCapacity d _ c D H hErrorDef hDAux hc hcd hom ⟨a, ha, hc1⟩
  let σ : (d → ℂ) → StepFiber (g + r) (hNLeMul3 (g + r) × hNLeMul3 (g + r)) := fun w => (s w, fun e => castIntegralMatrix w e.1 e.2)
  have hσ : ∀ w ∈ D, AnalyticAt ℂ σ w := fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun e => hg e.1 e.2 w hw)
  have hGraphMem : ∀ w ∈ D, (w, σ w) ∈ exists_two_coordinate_family U Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (hErrorDef.mem_nhds hw) fun y hy => (hSolution y hy).1⟩
  obtain ⟨Γ, hΓ, hGammaSpec⟩ := hAnalyticInput _ _ _ Q.h _ U.Γ (c1 _ m _ _ U Q) (a, σ a) (hGraphMem _ ha)
  set S0 := connectedComponentIn (exists_two_coordinate_family U Q) (a, σ a) with hS0
  have hgr : ∀ w ∈ D, (w, σ w) ∈ S0 := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' D) := hDAux.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a, σ a)) ⟨_, ha, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hGraphMem w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have hPairProp : ∀ p ∈ S0, MatchedBasic U Q p.1 p.2 := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    exact h2 ▸ h3.self_of_nhds
  set L := leftMulFlattenEquiv A hA.isUnit with hL
  have hcov := cover_of_family _ _ _ Q.h S0 Γ L hGammaSpec
  set S := (fun p : ParameterFiberPair (g + r) d (hNLeMul3 (g + r) × hNLeMul3 (g + r)) => (p.1, p.2.1, L p.2.2)) '' S0 with hSd
  have hconn : IsConnected S := (isConnected_connectedComponentIn_iff.2 (hGraphMem _ ha)).image _ (by fun_prop)
  have hOmegaMem : ∀ p ∈ S, p.2.1 ∈ U.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hPairProp p hp).2.1
  have hTripleMem : ∀ w ∈ D, (w, s w, fun x : hNLeMul3 (g + r) × hNLeMul3 (g + r) => (A * castIntegralMatrix w) x.1 x.2) ∈ S := fun w hw =>
    ⟨_, hgr w hw, rfl⟩
  have hlift : ∀ β, Lift Q.h S β → IsAdmissibleCurve2 U (fun u => (β u).2.1) ∧ ∀ x, ExpGrowthBounded fun u => (β u).2.2 x := fun β hβ => by
    have h0 := root _ m d _ U Q S0 (fun u => ((β u).1, (β u).2.1, L.symm (β u).2.2)) hPairProp
      ⟨fun u hu => (analyticAt_fst.comp (hβ.hAnalytic2 u hu)).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp (hβ.hAnalytic2 u hu))).prod
          ((L.symm.analyticAt _).comp (analyticAt_snd.comp (analyticAt_snd.comp (hβ.hAnalytic2 u hu))))), fun u hu => by
        obtain ⟨p, hp, h⟩ := hβ.mem u hu
        simpa only [← h, ContinuousLinearEquiv.symm_apply_apply] using hp, hβ.pairModel_property⟩
    refine ⟨h0.1, fun x => ?_⟩
    have := exp_poly_linear_combination (fun k => A x.1 k) _ fun k => h0.2 (k, x.2)
    convert this using 2 with u
    exact congrFun (L.apply_symm_apply (β u).2.2).symm x
  have hM : AdmissibleMixedFamily Q.h S Γ := ⟨hcov, hconn, fun γ hγ => (hU.hFixes γ (hΓ hγ)).1, fun p hp => hU.mem _ (hOmegaMem p hp),
    fun β hβ => hU.lift (hlift β hβ).1⟩
  obtain ⟨𝔩, 𝔫, hn⟩ := hConnCover g r d _ Q.h S Γ hM
  have hT : sym (s a) ∈ (fun p : ParameterFiberPair (g + r) d (hNLeMul3 (g + r) × hNLeMul3 (g + r)) => sym p.2.1) '' S := ⟨_, hTripleMem a ha, rfl⟩
  have hRestrict : ∀ {F : (d → ℂ) → MatrixFamily (g + r) ℂ}, matrixAnalyticOn ℂ F D → matrixAnalyticOn ℂ F {a} := fun h i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact h i j a ha
  have hT1Applied := t1 _ m d U v1 C Q.h S Γ H s (fun w => A * castIntegralMatrix w) a hcov hconn.isPreconnected hΓ hOmegaMem
    (hs a ha).continuousAt (hRestrict hAnalyticMat) (by rw [hG]; exact hHouseOneLe)
    (hD.mono fun w hw => ⟨hTripleMem w hw, hW w hw, by rw [hG]; exact hCapApplied w hw⟩)
  have hcst := hProjMono _ d Q.h S Γ C.baseForm s (fun w => A * castIntegralMatrix w) a hcov hconn.isPreconnected
    (fun p hp => ⟨fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact C.entryAnalytic i j _ (hOmegaMem p hp), fun γ hγ =>
      (hF.sign γ (hΓ hγ)).imp fun ε h => ⟨h.1, h.2 _ (hOmegaMem p hp)⟩⟩)
    (fun β hβ i j => ⟨hF.pairModel_property i j _ (hlift β hβ).1, (hlift β hβ).2 _⟩) (hs a ha) (hRestrict hAnalyticMat) hHouseOneLe
    (by rw [hHouseOneLe]; exact hDetNe a ha) (hD.mono hTripleMem) hdn
  have hExtension := exists_bounded_extension_datum g r d 𝔫 c a (hRestrict hc) hc1 (hD.mono fun w hw => by
    have := hAngleMono g r Γ _ 𝔫 _ hcst (hn.left_combined_of_linear_input _ hT).2.2.1.1
      (fun γ hγ => ⟨hM.hFixes γ hγ, fix g r _ Γ 𝔩 𝔫 hn ⟨_, hT⟩ γ hγ (hU.hFixes γ (hΓ hγ)).2⟩) _ ⟨_, hTripleMem w hw, rfl⟩ (hDetNe w hw)
    convert this using 1
    simp only [c, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
    rfl)
  refine ⟨S, Γ, 𝔩, 𝔫, hM, hn, hTripleMem, fun E hE => Submodule.finrank_mono (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨x, hx, h⟩ := top g r _ Γ 𝔩 𝔫 H hn hIndependent hT1Applied hExtension _ hT B hB
  exact (show ev _ (MixedShimura2.toC B) ∈ E from h ▸ hE x hx)

end MixedShimura2.AnalyticUniformization
