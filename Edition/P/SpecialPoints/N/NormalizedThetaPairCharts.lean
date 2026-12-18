/- Reading edition
Builds charts from two normalized theta vectors and reciprocal polynomial values, proving
analyticity and norm estimates needed for the chart construction.
-/

import P.SpecialPoints.T.ThetaSetupBoundCalculus
import P.PureShimura.L.LocalChartAnalyticity
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup.FieldInequalityAt
open Matrix MvPolynomial PureShimura2 PureShimura2.Datum2 HeightSizeComparisons Filter Topology
open Siegel2 (NonzeroScalarProportional)
variable {D : Datum2} {r r' s b b' M : ℕ} {ζ : V s}

def hProd5 (i : Fin r) (x : V r) : V r := (x i)⁻¹ • x
theorem normalize_coord_self {i : Fin r} {x : V r} (h : x i ≠ 0) : hProd5 i x i = 1 := inv_mul_cancel₀ h
theorem normalize_eq_of_proportional {i : Fin r} {x x' : V r} (h : NonzeroScalarProportional x x') : hProd5 i x' = hProd5 i x ∧ (x i ≠ 0 → x' i ≠ 0) := by
  obtain ⟨t, t0, rfl⟩ := h
  exact ⟨by rw [hProd5, hProd5, smul_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right₀ t0], mul_ne_zero t0⟩
theorem normalize_eq_smul_of_coord_one {i : Fin r} {x : V r} {t : ℂ} (h : (t • x) i = 1) : hProd5 i x = t • x ∧ x i ≠ 0 :=
  ⟨congrArg (· • x) (eq_inv_of_mul_eq_one_left h).symm, right_ne_zero_of_mul_eq_one h⟩
theorem analytic_normalized_theta_coords (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (c : FunctionalTranscendence.ThetaCoordinateChange D) {θ : Vec2 D.n ℝ → V r} (m : ∀ l, (θ · l) ∈ D.polynomialGrowthFunctions) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) :
    (∀ᶠ v in 𝓝 (c.cd y), θ (c.pt v) i ≠ 0) ∧ ∀ l, AnalyticAt ℂ (fun v => hProd5 i (θ (c.pt v)) l) (c.cd y) := by
  have a := fun l => ((hFinMod D c).choose_spec.2.2.2 _).1 (m l).1 _ (c.bij.2 y u).1
  rw [← (c.bij.2 y u).2.1] at h
  exact ⟨(a i).continuousAt.eventually_ne h, fun l => ((a i).inv h).mul (a l)⟩
theorem linear_bound_le_growth {x w : ℝ} {c : ℕ} (l : c ≤ b) (b1 : 1 ≤ b) (x0 : 0 ≤ x) (h : w ≤ c * (1 + x)) : w ≤ scale2 b x :=
  have : (1 : ℝ) ≤ b := Nat.one_le_cast.2 b1
  (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))).trans (le_self_pow₀ (by nlinarith) (by omega))

variable (θ : Vec2 D.n ℝ → V r) (θ' : Vec2 D.n ℝ → V r') (i : Fin r) (i' : Fin r') (h : Fin 2 → MvPolynomial (Fin r) ℂ)
def CoordPolynomial : Set (Vec2 D.n ℝ) := {y ∈ D.X | θ y i ≠ 0 ∧ θ' y i' ≠ 0 ∧ ∀ m, eval (hProd5 i (θ y)) (h m) ≠ 0}
def ψ (y : Vec2 D.n ℝ) : V (2 + (r + r')) :=
  Fin.append (fun m => (eval (hProd5 i (θ y)) (h m))⁻¹) (Fin.append (hProd5 i (θ y)) (hProd5 i' (θ' y)))
variable {θ θ' i i' h}
theorem chart_reciprocal_coord (y m) : ψ θ θ' i i' h y (Fin.castAdd _ m) = (eval (hProd5 i (θ y)) (h m))⁻¹ := Fin.append_left ..
theorem chart_theta_pair_coords (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 l) = Fin.append (hProd5 i (θ y)) (hProd5 i' (θ' y)) l := Fin.append_right _ _ l
theorem chart_first_theta_coord (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.castAdd _ l)) = hProd5 i (θ y) l := (Fin.append_right ..).trans (Fin.append_left ..)
theorem chart_second_theta_coord (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.natAdd _ l)) = hProd5 i' (θ' y) l := (Fin.append_right ..).trans (Fin.append_right ..)

theorem ac (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (lv : PureShimura2.F.CanonicalHeights2) (c : FunctionalTranscendence.ThetaCoordinateChange D) {𝒯 blockFamily2} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' blockFamily2) (hCubeMul : 3 ∣ M) (l : 2 + (r + r') ≤ b')
    (l' : b + 1 + 1 + 1 ≤ b') (z : ∀ m, isDefinable ζ (b + 1) (h m)) (g : DeterminedByBoundedVanishing ζ b {p | ∃ u u', scaledThetaPairs D.X θ θ' (u, u') ∧ p = Fin.append u u'})
    (n : ∀ y ∈ CoordPolynomial θ θ' i i' h, ∃ γ ∈ D.level2 M, ‖act2 γ y‖ ≤ scale2 b' ‖ψ θ θ' i i' h y‖) : IsBoundedArithmeticChart D M θ' ζ b' (CoordPolynomial θ θ' i i' h) (ψ θ θ' i i' h) := by
  refine ⟨⟨l, fun y ⟨u, v, v', w⟩ => ?_⟩, fun γ a y ⟨u, v, v', w⟩ => ?_, ⟨fun k => Fin.natAdd 2 (Fin.natAdd _ k), fun y u =>
    ⟨_, u.2.2.1, fun k => by rw [chart_second_theta_coord]; exact (mul_inv_cancel_left₀ u.2.2.1 _).symm⟩⟩, fun y ⟨u, v, v', w⟩ p e => ?_, n⟩
  · obtain ⟨a1, a2⟩ := analytic_normalized_theta_coords hFinMod c B.holomorphic u v
    obtain ⟨a3, hBound⟩ := analytic_normalized_theta_coords hFinMod c B'.holomorphic u v'
    have hAnalyticEval : ∀ m, AnalyticAt ℂ (fun x => eval (hProd5 i (θ (c.pt x))) (h m)) (c.cd y) := fun m => .aeval_mvPolynomial a2 _
    rw [← (c.bij.2 y u).2.1] at w
    refine ⟨u, Eventually.and self_mem_nhdsWithin ((scaleFactor5.Ab.eventually_nhdsWithin_iff_chart c u).2 (a1.and (a3.and (eventually_all.2 fun m =>
      (hAnalyticEval m).continuousAt.eventually_ne (w m))))), fun k => (scaleFactor5.Ab.chart_analytic_iff_analyticAt_pt c u).2 ?_⟩
    refine Fin.addCases (fun m => ?_) (Fin.addCases (fun k => ?_) fun k => ?_) k
    · simp only [chart_reciprocal_coord]; exact (hAnalyticEval m).inv (w m)
    · simp only [chart_first_theta_coord]; exact a2 k
    · simp only [chart_second_theta_coord]; exact hBound k
  · have m : act2 γ y ∈ D.X := (((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩
    obtain ⟨e, f⟩ := normalize_eq_of_proportional (i := i) ((B.sep y u _ m).2 ⟨γ, LinearGroup.roundedWeight_le_scaled hCubeMul a, rfl⟩)
    obtain ⟨e', f'⟩ := normalize_eq_of_proportional (i := i') ((B'.sep y u _ m).2 ⟨γ, a, rfl⟩)
    exact ⟨⟨m, f v, f' v', e ▸ w⟩, by rw [ψ, ψ, e, e']⟩
  have k : ∀ j P, isDefinable ζ (b + 1) P → ψ θ θ' i i' h y j * eval (ψ θ θ' i i' h y) P = 1 → p j * eval p P = 1 := fun j P a => by
    simpa only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] using (e _ (parameter_poly_bound_mono (parameter_poly_bound_sub (parameter_poly_bound_X_mul j a) parameter_poly_bound_one) l')).1
  have k1_2 : ∀ j, ψ θ θ' i i' h y j = 1 → p j = 1 := fun j => by
    simpa only [map_one, mul_one] using k j 1 (parameter_poly_bound_mono parameter_poly_bound_one (by omega))
  obtain ⟨_, _, ⟨x, m, t, t', -, -, ⟨⟩⟩, q⟩ := g (ψ θ θ' i i' h y ∘ Fin.natAdd 2)
    ⟨_, _, ⟨y, u, _, _, inv_ne_zero v, inv_ne_zero v', rfl⟩, _root_.funext (chart_theta_pair_coords y)⟩ (p ∘ Fin.natAdd 2) fun Q a => by
      simpa only [eval_rename] using e _ (parameter_poly_bound_mono (parameter_poly_bound_rename (Fin.natAdd_injective _ 2) a) (by omega))
  have hLeftEq : ∀ j, p (Fin.natAdd 2 (Fin.castAdd _ j)) = (t • θ x) j := fun j => (congrFun q _).trans (Fin.append_left ..)
  have hRightEq : ∀ j, p (Fin.natAdd 2 (Fin.natAdd _ j)) = (t' • θ' x) j := fun j => (congrFun q _).trans (Fin.append_right ..)
  obtain ⟨e1, f1⟩ := normalize_eq_smul_of_coord_one ((hLeftEq i).symm.trans (k1_2 _ ((chart_first_theta_coord y i).trans (normalize_coord_self v))))
  obtain ⟨e2, f2⟩ := normalize_eq_smul_of_coord_one ((hRightEq i').symm.trans (k1_2 _ ((chart_second_theta_coord y i').trans (normalize_coord_self v'))))
  have hProdOne : ∀ j, p (Fin.castAdd _ j) * eval (hProd5 i (θ x)) (h j) = 1 := fun j => by
    have := k (Fin.castAdd _ j) _ (parameter_poly_bound_rename (f := fun l => Fin.natAdd 2 (Fin.castAdd r' l))
      ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective r r')) (z j))
    rw [eval_rename, eval_rename, show p ∘ _ = _ from _root_.funext hLeftEq, show ψ θ θ' i i' h y ∘ _ = _ from _root_.funext (chart_first_theta_coord y), chart_reciprocal_coord, ← e1] at this
    exact this (inv_mul_cancel₀ (w j))
  refine ⟨x, ⟨m, f1, f2, fun j => right_ne_zero_of_mul_eq_one (hProdOne j)⟩, _root_.funext (Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) fun j => ?_))⟩
  · rw [chart_reciprocal_coord]; exact (eq_inv_of_mul_eq_one_left (hProdOne j)).symm
  · rw [chart_first_theta_coord, hLeftEq, e1]
  · rw [chart_second_theta_coord, hRightEq, e2]

theorem norm2 {y} (u : y ∈ CoordPolynomial θ θ' i i' h) : ‖hProd5 i (θ y)‖ ≤ ‖ψ θ θ' i i' h y‖ ∧ 1 ≤ ‖hProd5 i (θ y)‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => chart_first_theta_coord (θ' := θ') (i' := i') (h := h) y l ▸ norm_le_pi_norm _ _,
    (norm_one.symm.trans (congrArg _ (normalize_coord_self u.2.1).symm)).trans_le (norm_le_pi_norm _ i)⟩
theorem dependsOn {y 𝒯} {T : Finset (Fin r)} (m : T ∈ 𝒯) (l : r ≤ b) (e : h 1 = ∏ l ∈ T, X l) (u : y ∈ CoordPolynomial θ θ' i i' h) :
    Real.exp (-((b + 1 : ℕ) * ‖ψ θ θ' i i' h y‖)) ≤ H.thetaMonomialSum D θ 𝒯 y := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ l ∈ T, ‖θ y l‖ / ‖θ y‖) (fun _ _ => by positivity) m)
  obtain ⟨n1, hn1⟩ := norm2 u
  have hNormLe := (chart_reciprocal_coord y 1).symm ▸ norm_le_pi_norm (ψ θ θ' i i' h y) (Fin.castAdd _ 1)
  have hNormPos := norm_pos_iff.2 (u.2.2.2 1)
  have q : ∀ l, ‖θ y l‖ / ‖θ y‖ = ‖hProd5 i (θ y) l‖ / ‖hProd5 i (θ y)‖ := fun l => by
    rw [hProd5, Pi.smul_apply, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (inv_ne_zero u.2.1))]
  simp only [chart_reciprocal_coord, e, map_prod, eval_X, norm_inv, norm_prod] at hNormLe hNormPos
  simp only [q, Finset.prod_div_distrib, Finset.prod_const]
  generalize ‖ψ θ θ' i i' h y‖ = x at *
  have x1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.exp_nat_mul, pow_succ', mul_inv, div_eq_mul_inv]
  exact mul_le_mul (inv_le_of_inv_le₀ hNormPos (hNormLe.trans x1)) (inv_anti₀ (by positivity) ((pow_le_pow_right₀ hn1
    ((Finset.card_le_univ T).trans ((Fintype.card_fin r).trans_le l))).trans (pow_le_pow_left₀ (norm_nonneg _) (n1.trans x1) b)))
    (by positivity) hNormPos.le

theorem uniform_flag_bound_of_step (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (lv : PureShimura2.F.CanonicalHeights2) (wz : LinearGroup.WronskianNonvanishing) (fr : AnalyticFrameCoordinates) (hbStep : DensePeriodSubspaceIsTop) : ChartsFromBoundedThetaData := by
  rintro D C K M s ζ b b' ⟨⟨B, hScaleChain, ⟨M0, hCubeMul, -⟩, r1, r2, hAckermannGrowth⟩, ⟨k, k1_2, wt, t, Q, t1, hQ⟩, ⟨nu, hZeroAddShift⟩, co, hGraphSubgroup⟩ l
  classical
  have hBaseThree := (C.base 3 three_pos dvd_rfl).1
  have TwistedWronskianAutomorphy := (C.base M M0 hCubeMul).1
  have c : ∀ {a j}, a ≤ 65536 → a ≤ A j b := Setup6.constantLift B
  have b1 : 1 ≤ b := le_trans (by decide) B
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t1
  have hNLeB : K.N ≤ b := le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective (f := K.B.mulVecLin) K.op.2.2.2.1) hScaleChain.1
  have W : ∀ J, ∀ y ∈ D.X, C.θ 3 y (J 0) ≠ 0 → thetaWronskianPower K.toThetaCoordinateChange (C.θ 3) k y J =
      t * (C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) * eval (hProd5 (J 0) (C.θ 3 y)) (Q J)) := fun J y u v => by
    rw [← MixedShimura2.toFiltration_smul2 (hQ J).1, hProd5, smul_inv_smul₀ v, (hQ J).2.2 y u]
  refine ⟨(Finset.univ ×ˢ C.𝒯 3 ×ˢ Finset.univ).image fun a : (Fin (K.N + 1) → _) × _ => CoordPolynomial (C.θ 3) (C.θ M) (a.1 0) a.2.2 ![Q a.1, ∏ l ∈ a.2.1, X l],
    Finset.card_image_le.trans (le_trans ?_ l), fun y u => ?_, Finset.forall_mem_image.2 fun ⟨J, T, i⟩ m => ?_⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact Setup6.segmentProfile B (Setup6.scale2 B (Setup6.standardProductBasis r1) (Setup6.ad (j := 0) B hNLeB b1)) (Setup6.segmentProfile B ((Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact Setup6.scale2 (j := 0) B (c (by decide)) r1)) (Setup6.standardProductBasis r2))
  · obtain ⟨I, w⟩ := (wz D 3 _ _ _ three_pos dvd_rfl hBaseThree K.toThetaCoordinateChange y u).2
    obtain ⟨j, v⟩ := not_forall.1 fun a => w (det_eq_zero_of_column_eq_zero 0 a)
    obtain ⟨T, m, x⟩ := hBaseThree.model.ratIndicator y u
    obtain ⟨i, i0⟩ := Function.ne_iff.1 (TwistedWronskianAutomorphy.model.ne y u)
    have v : C.θ 3 y ((I ∘ Equiv.swap 0 j) 0) ≠ 0 := by rwa [Function.comp, Equiv.swap_apply_left]
    refine ⟨_, Finset.mem_image_of_mem _ (a := (I ∘ Equiv.swap 0 j, T, i)) (by simpa using m), u, v, i0, Fin.forall_fin_two.2 ⟨fun a => ?_, ?_⟩⟩
    · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) w ((det_permute (Equiv.swap 0 j) _).symm.trans
        (eq_zero_of_pow_eq_zero ((W _ y u v).trans ?_)))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ a)
    · change eval _ (∏ l ∈ T, X l) ≠ 0
      simp only [map_prod, eval_X]
      exact Finset.prod_ne_zero_iff.2 fun l a => mul_ne_zero (inv_ne_zero v) (Finset.prod_ne_zero_iff.1 x l a)
  replace m := (Finset.mem_product.1 (Finset.mem_product.1 m).2).1
  have a := ac (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) hFinMod lv K.toThetaCoordinateChange hBaseThree TwistedWronskianAutomorphy hCubeMul
    ((Setup6.ad B (c (by decide)) (Setup6.ad B (Setup6.standardProductBasis r1) (Setup6.standardProductBasis r2))).trans l) ((Setup6.ad (b := 3) B (Setup6.standardProductBasis le_rfl) (c (by decide))).trans l)
    (Fin.forall_fin_two.2 ⟨parameter_poly_bound_mono (hQ J).2.1 b.le_succ, parameter_poly_bound_mono (parameter_poly_bound_prod_X T) (Nat.succ_le_succ
      ((Finset.card_le_univ T).trans ((Fintype.card_fin _).trans_le r1)))⟩) hGraphSubgroup fun y u => by
    obtain ⟨γ, g1, g2⟩ := hZeroAddShift y u.1 _ (by positivity) (dependsOn m r1 rfl u)
    obtain ⟨τ, hTauMem, hTauSpec⟩ := co γ g1
    refine ⟨_, hTauSpec, linear_bound_le_growth ((Setup6.segmentProfile B (Setup6.segmentProfile B (Setup6.standardProductBasis hScaleChain.1) (Setup6.standardProductBasis le_rfl)) (Setup6.segmentProfile B (Setup6.standardProductBasis le_rfl) (Setup6.ad (j := 0) (a := b) B le_rfl b1))).trans l)
      ((c (by decide)).trans l) (norm_nonneg _) ?_⟩
    rw [PrimeFiltrationFamily.arithmeticAction_mul_apply, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc]
    refine (norm_arithmetic_action_le (cellAssignment_inv hTauMem) _).trans ?_
    gcongr
    refine g2.trans ?_
    rw [mul_add ((b + 1 : ℕ) : ℝ), mul_one]
    gcongr
    exact_mod_cast b.succ_pos
  obtain ⟨-, q, G, G', S₀, S₁, f⟩ := fr D K 3 b k _ (C.θ 3) J B hScaleChain hAckermannGrowth wt.1 k1_2 r1
    (fun i => by simpa only [mul_one] using (wt.2 1 (C.θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩)
    (fun j f => (wt.2 j f).1) nu
  refine ⟨_, q, _, G, G', S₀, S₁, a, hbStep D 3 M _ _ _ q _ _ _ _ G G' S₀ S₁
    (Fin.cons (MvPolynomial.C t⁻¹ * X (Fin.castAdd _ 0)) fun l => X (Fin.natAdd 2 (Fin.castAdd _ l))) (Setup6.hundred_le_lam B) hCubeMul
    (by exact fun y u => ⟨u.1, u.2.1, ne_zero_pow wt.1.ne' ((W J y u.1 u.2.1).trans_ne
      (mul_ne_zero t0 (mul_ne_zero (pow_ne_zero _ u.2.1) (u.2.2.2 0))))⟩) f
    (Fin.cases ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; exact c (by decide)))
      fun l => (totalDegree_X _).trans_le (c (by decide))) (fun y u => ?_) b' (Setup6.A_comp_eq_add.trans_le ((Setup6.ack_iterate_mono_index (by decide)).trans l))⟩
  have e0 : C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) / thetaWronskianPower K.toThetaCoordinateChange (C.θ 3) k y J =
      t⁻¹ * ψ (C.θ 3) (C.θ M) (J 0) i ![Q J, ∏ l ∈ T, X l] y (Fin.castAdd _ 0) := by
    rw [W J y u.1 u.2.1, chart_reciprocal_coord, mul_left_comm, div_mul_cancel_left₀ (pow_ne_zero _ u.2.1), mul_inv]; rfl
  have e1 := fun l => (div_eq_inv_mul (C.θ 3 y l) _).trans (chart_first_theta_coord (θ' := C.θ M) (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) y l).symm
  have p : (1 : ℝ) ≤ b := Nat.one_le_cast.2 b1
  refine ⟨u.1, (a.op.2 y u).2.2, Fin.cases (e0.trans (by simp)) fun l => (e1 l).trans (eval_X _).symm,
    linear_bound_le_growth (Setup6.standardProductBasis le_rfl) (c (by decide)) (by positivity) (le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.cases ?_ fun l => ?_)) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg y)).trans
        (le_add_of_nonneg_left zero_le_one)) b.cast_nonneg))⟩
  · refine (congrArg _ e0).trans_le ((norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) b.cast_nonneg))
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 t0)).2 t1
  · exact (congrArg _ (e1 l)).trans_le ((norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) p))

end PureShimuraBounds2.ThetaChartSetup.FieldInequalityAt
