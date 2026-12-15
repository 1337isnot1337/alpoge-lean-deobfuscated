/- Reading edition
Defines a logarithmic distance weight to finitely many points, proves elementary bounds on
it, and shows it is a difference of bounded functions, giving a twist at points step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore
import P.GeometricBounds.V.VanishingFromWeightedBound
import P.GeometricBounds.V.VanishingConditionCount
import P.GeometricBounds.G.GlobalWeightedVanishingBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Core
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X]

private def logDistanceWeight {N r : ℕ} (U : BranchedDomain X N) (ξ : Fin r → ComplexVec N) (e : Fin r → X → ℂ) (x : X) : ℝ :=
  ∑ j, (Real.log (normSq2 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) - Real.log (1 + normSq2 (U.p x) + ‖1 - e j x‖ ^ 2))

private lemma sum_norm_sq_nonneg3 {N : ℕ} (v : ComplexVec N) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma normSq_sub_le {N : ℕ} (v ξ : ComplexVec N) : normSq2 (v - ξ) ≤ 2 * normSq2 v + 2 * normSq2 ξ := by
  unfold normSq2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := norm_sub_le (v k) (ξ k)
  have h2 := norm_nonneg (v k - ξ k)
  simp only [Pi.sub_apply]
  have h3 : ‖v k - ξ k‖ ^ 2 ≤ (‖v k‖ + ‖ξ k‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖v k‖ - ‖ξ k‖)]

private lemma distance_ratio_nonneg {N : ℕ} (v ξ : ComplexVec N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (normSq2 (v - ξ) + t) / (1 + normSq2 v + t) := by
  have := sum_norm_sq_nonneg3 (v - ξ); have := sum_norm_sq_nonneg3 v
  positivity

private lemma distance_ratio_le_self {N : ℕ} (v ξ : ComplexVec N) {t : ℝ} (ht : 0 ≤ t) :
    (normSq2 (v - ξ) + t) / (1 + normSq2 v + t) ≤ normSq2 (v - ξ) + t := by
  have := sum_norm_sq_nonneg3 (v - ξ); have := sum_norm_sq_nonneg3 v
  exact div_le_self (by positivity) (by linarith)

private lemma norm_sq_sub_ratio_le {N : ℕ} (v ξ : ComplexVec N) {t : ℝ} (ht : 0 ≤ t) :
    (normSq2 (v - ξ) + t) / (1 + normSq2 v + t) ≤ 2 + 2 * normSq2 ξ := by
  have h0 := sum_norm_sq_nonneg3 v; have h1 := sum_norm_sq_nonneg3 ξ; have h2 := normSq_sub_le v ξ
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h1 h0, mul_nonneg h1 ht]

omit [TopologicalSpace X] in
private lemma exp_mul_logWeight_eq_prod {N r : ℕ} (U : BranchedDomain X N) (ξ : Fin r → ComplexVec N) (e : Fin r → X → ℂ)
    (μ : ℕ) {w : X} (hpos : ∀ j, 0 < normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) :
    Real.exp (μ * logDistanceWeight U ξ e w) =
      ∏ j, ((normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + normSq2 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ := by
  unfold logDistanceWeight
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have ha := hpos j
  have hb : 0 < 1 + normSq2 (U.p w) + ‖1 - e j w‖ ^ 2 := by have := sum_norm_sq_nonneg3 (U.p w); positivity
  rw [← Real.log_div ha.ne' hb.ne', Real.exp_nat_mul, Real.exp_log (div_pos ha hb)]

private lemma exists_function_separating_fibre_point (hl : BoxEstimates) (hc : GeometricInputs2) {N : ℕ} {U : BranchedDomain X N} (hU : U.IsFiniteCover) {x₀ : X}
    (hx : x₀ ∈ U.Ω) : ∃ e : X → ℂ, U.IsRegularFunction e ∧ e x₀ = 1 ∧ ∀ x ∈ U.stableLead (U.p x₀), x ≠ x₀ → e x = 0 := by
  obtain ⟨c, hc'⟩ := hc.separation N X U hU
  obtain ⟨f, hf, hf1, hfSpec⟩ := hc' x₀ hx
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.hData27 N X U hU
  have hNearCusp : U.IsAdmissibleFunction ((c : ℝ) • U.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  obtain ⟨-, -, hRegularMono, -⟩ := (hl.chartAux N X U hU).2 _ hNearCusp
  exact ⟨f, hRegularMono f (Or.inr hf), hf1, hfSpec⟩

private lemma regular_one_sub (hl : BoxEstimates) {N : ℕ} {U : BranchedDomain X N} (hU : U.IsFiniteCover) {f : X → ℂ}
    (hf : U.IsRegularFunction f) : U.IsRegularFunction fun x => 1 - f x := by
  obtain ⟨hConstRegular, hClosed, -⟩ := hl.hData27 N X U hU
  have h := (hClosed _ _ (hConstRegular (MvPolynomial.C 1)) ((hClosed _ _ (hConstRegular (MvPolynomial.C (-1))) hf).2)).1
  convert h using 1
  funext x
  simp; ring

private lemma regular_coord_sub_const (hl : BoxEstimates) {N : ℕ} {U : BranchedDomain X N} (hU : U.IsFiniteCover) (k : Fin N) (c : ℂ) :
    U.IsRegularFunction fun x => U.p x k - c := by
  obtain ⟨hConstRegular, -⟩ := hl.hData27 N X U hU
  convert hConstRegular (MvPolynomial.X k - MvPolynomial.C c) using 1
  funext x; simp

private lemma regular_one2 (hl : BoxEstimates) {N : ℕ} {U : BranchedDomain X N} (hU : U.IsFiniteCover) :
    U.IsRegularFunction fun _ => (1 : ℂ) := by
  obtain ⟨hConstRegular, -⟩ := hl.hData27 N X U hU
  simpa using hConstRegular (MvPolynomial.C 1)

omit [TopologicalSpace X] in
private lemma sumNormSq_cons_eq {N : ℕ} (U : BranchedDomain X N) (ξ : ComplexVec N) (e : X → ℂ) (x : X) :
    exists_lattice_matrix_factorization (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k - ξ k) : Fin (N + 1) → X → ℂ) x =
      normSq2 (U.p x - ξ) + ‖1 - e x‖ ^ 2 := by
  unfold exists_lattice_matrix_factorization normSq2
  rw [Fin.sum_univ_succ]
  simp [add_comm]

omit [TopologicalSpace X] in
private lemma sumNormSq_cons_cons_eq {N : ℕ} (U : BranchedDomain X N) (e : X → ℂ) (x : X) :
    exists_lattice_matrix_factorization (Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e x) (fun k x => U.p x k)) : Fin (N + 2) → X → ℂ) x =
      1 + normSq2 (U.p x) + ‖1 - e x‖ ^ 2 := by
  unfold exists_lattice_matrix_factorization normSq2
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp; ring

private lemma logWeight_difference_bounded (hl : BoxEstimates) {N r : ℕ} {U V : BranchedDomain X N} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hUV : U.IsLeadingScaledAuto V J) (ξ : Fin r → ComplexVec N) (e : Fin r → X → ℂ) (he : ∀ j, U.IsRegularFunction (e j))
    (hpos : ∀ j, ∀ x ∈ V.Ω, 0 < normSq2 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2) : V.IsDifferenceOfLogWeights (logDistanceWeight U ξ e) := by
  have hV : V.IsFiniteCover := hUV.1
  have hRegularMono : ∀ f, U.IsRegularFunction f → V.IsRegularFunction f := hUV.2.2.2.1
  obtain ⟨-, -, -, -, -, h0, -, hRegAux, -⟩ := hl.hData27 N X V hV
  have hsum : ∀ B : Fin r → X → ℝ, (∀ j, V.IsLogSumOfSquares (B j)) → V.IsLogSumOfSquares fun x => ∑ j, B j x := by
    intro B hB
    have : (fun x => ∑ j, B j x) = ∑ j, B j := by funext x; simp [Finset.sum_apply]
    rw [this]
    exact Finset.sum_induction _ V.IsLogSumOfSquares (fun a b ha hb => hRegAux a b ha hb) h0 fun j _ => hB j
  refine ⟨fun x => ∑ j, Real.log (normSq2 (U.p x - ξ j) + ‖1 - e j x‖ ^ 2),
    fun x => ∑ j, Real.log (1 + normSq2 (U.p x) + ‖1 - e j x‖ ^ 2), hsum _ fun j => ?_, hsum _ fun j => ?_, ?_⟩
  · refine ⟨N + 1, Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k - ξ j k), fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simpa using hRegularMono _ (regular_one_sub hl hU.1 (he j))
      · simpa using hRegularMono _ (regular_coord_sub_const hl hU.1 k (ξ j k))
    · rw [sumNormSq_cons_eq]; exact ⟨hpos j x hx, rfl⟩
  · refine ⟨N + 2, Fin.cons (fun _ => 1) (Fin.cons (fun x => 1 - e j x) (fun k x => U.p x k)),
      fun i => ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => ?_) i) i
      · simpa using hRegularMono _ (regular_one2 hl hU.1)
      · simpa using hRegularMono _ (regular_one_sub hl hU.1 (he j))
      · simpa using hRegularMono _ (regular_coord_sub_const hl hU.1 k 0)
    · rw [sumNormSq_cons_cons_eq]; exact ⟨by have := sum_norm_sq_nonneg3 (U.p x); positivity, rfl⟩
  · funext x
    simp [logDistanceWeight, Finset.sum_sub_distrib]

private lemma X_sub_C_ne_zero2 {n : ℕ} (k : Fin n) (c : ℂ) : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

private lemma exists_leading_scaled_auto_avoiding_points (hl : BoxEstimates) {n r : ℕ} {U : BranchedDomain X (n + 1)} (hU : U.IsConnectedFiniteCover) (x : Fin r → X) :
    ∃ V : BranchedDomain X (n + 1), U.IsLeadingScaledAuto V 1 ∧ V.p = U.p ∧ ∀ i, x i ∉ V.Ω := by
  set P : MvPolynomial (Fin (n + 1)) ℂ := ∏ i, (MvPolynomial.X 0 - MvPolynomial.C (U.p (x i) 0)) with hP
  obtain ⟨hConstRegular, -⟩ := hl.hData27 (n + 1) X U hU.1
  have hPNeZero : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero2 0 _
  have hDeltaMulNe : U.Δ * P ≠ 0 := mul_ne_zero hU.1.1 hPNeZero
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (U.Δ * P) ≠ 0 := by
    by_contra h
    push Not at h
    exact hDeltaMulNe (MvPolynomial.funext fun ξ => by simpa using h ξ)
  rw [MvPolynomial.eval_mul, mul_ne_zero_iff] at hξ
  have hS := hl.hAddition3 (n + 1) X U hU.1
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hIndexPos : 0 < U.indexWeight := by
    rw [← hS.2.1 _ (hU.1.2.1 x₀ hx₀)]
    exact Set.ncard_pos (hU.1.2.2.2 _) |>.mpr ⟨x₀, hx₀, rfl⟩
  obtain ⟨w, hw⟩ : (U.stableLead ξ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hS.2.1 ξ hξ.1]; omega
  have hg : U.IsRegularFunction fun y => MvPolynomial.eval (U.p y) P := hConstRegular P
  obtain ⟨⟨V, hUV, hp, hV⟩, -⟩ := hl.extensionBound2 (n + 1) X U _ hU hg ⟨w, hw.1, by rw [hw.2]; exact hξ.2⟩
  refine ⟨V, hUV, hp, fun i hi => hV _ hi ?_⟩
  rw [hP, MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)


private lemma is_affine_pair_cover_id_one3 {m : ℕ} (U : BranchedDomain X m) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

theorem twist_at_points_step : TwistAtPointsStep := by
  intro hl hc hT n r X _ U x hU hx hxU
  choose e he using fun i => exists_function_separating_fibre_point hl hc hU.1 (hxU i)
  obtain ⟨V, hUV, hp, hxV⟩ := exists_leading_scaled_auto_avoiding_points hl hU x
  set ξ : Fin r → ComplexVec (n + 1) := fun i => U.p (x i) with hξ
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, hPos22, _⟩, _⟩ := hUV
    rw [hPos22]; exact fun w hw => hw.1
  have hpos : ∀ j, ∀ w ∈ V.Ω, 0 < normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2 := by
    intro j w hw
    by_contra hle
    push Not at hle
    have h0 := sum_norm_sq_nonneg3 (U.p w - ξ j)
    have hSqNonneg := sq_nonneg ‖1 - e j w‖
    have h1 : normSq2 (U.p w - ξ j) = 0 := by linarith
    have h2 : ‖1 - e j w‖ ^ 2 = 0 := by linarith
    have hPEqXi : U.p w = ξ j := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(U.p w - ξ j) i‖)).1 h1
      funext i
      have h4 := h3 i (Finset.mem_univ i)
      rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h4
    have hEOne : e j w = 1 := by
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h2
      exact h2.symm
    by_cases hwx : w = x j
    · exact hxV j (hwx ▸ hw)
    · have h5 := (he j).2.2 w ⟨hVU hw, hPEqXi⟩ hwx
      rw [hEOne] at h5
      exact one_ne_zero h5
  have hML := (hl.hData27 _ _ U hU.1).2.2.2.2.2.2.2.2
  have hChange := hl.change _ _ U V 1 hU hUV
  have hint := logWeight_difference_bounded hl hU hUV ξ e (fun j => (he j).1) hpos
  refine ⟨V, logDistanceWeight U ξ e, hUV, hp, hint, ?_, ?_⟩
  · intro Λ μ hΛ f hf
    obtain ⟨hfhol, hfz, C, hC⟩ := hf
    have hLambdaCont : ContinuousOn Λ U.Ω := (hML Λ hΛ).1
    have hq : ∀ w ∈ V.Ω, ‖f w‖ ^ 2 ≤ max C 0 * (Real.exp (Λ w) * ∏ j, ((normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + normSq2 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ) := by
      intro w hw
      have h1 := hC w hw
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add,
        exp_mul_logWeight_eq_prod U ξ e μ (fun j => hpos j w hw)] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ =>
        pow_nonneg (distance_ratio_nonneg _ _ (sq_nonneg _)) _)
    have hK : ∀ w, ∏ j, ((normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + normSq2 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤
        ∏ j, (2 + 2 * normSq2 (ξ j)) ^ μ := fun w =>
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (distance_ratio_nonneg _ _ (sq_nonneg _)) _)
        (fun j _ => pow_le_pow_left₀ (distance_ratio_nonneg _ _ (sq_nonneg _)) (norm_sq_sub_ratio_le _ _ (sq_nonneg _)) _)
    have hfMem : f ∈ (V.pull id).boundedStepPoints (Λ ∘ id) := by
      refine ⟨hfhol, hfz, max C 0 * ∏ j, (2 + 2 * normSq2 (ξ j)) ^ μ, fun w hw => (hq w hw).trans ?_⟩
      rw [mul_comm (Real.exp _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK w) (le_max_right _ _)) (Real.exp_pos _).le
    obtain ⟨-, -, -, -, hcont⟩ := hChange.2.2.2 X id 1 (is_affine_pair_cover_id_one3 U)
    obtain ⟨-, hExtend, -, -⟩ := hcont (Λ ∘ id) hLambdaCont
    obtain ⟨g, hg, hgf⟩ := hExtend f hfMem
    refine ⟨g, hg, hgf, fun i => ?_⟩
    obtain ⟨-, hVSub, ⟨h, hh, hPos22, -⟩, -⟩ := hUV
    have hD : U.Ω ⊆ closure V.Ω := by
      have hS := hl.hAddition3 _ _ U hU.1
      obtain ⟨w, hw⟩ := hVSub
      have hw' := hw
      rw [hPos22] at hw'
      rw [hPos22]
      exact (hS.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨w, hw'.1, hw'.2⟩).1
    set K : ℝ := ∏ j ∈ Finset.univ.erase i, (2 + 2 * normSq2 (ξ j)) ^ μ
    refine VanishingFromBound.vanishes_at_of_weighted_bound hl.hAddition3 hU.1 hD hVU (hxU i) hg.1 (he i).1.1 (he i).2.1 hLambdaCont
      (C := max C 0 * K) μ fun w hw => ?_
    rw [hgf hw]
    refine (hq w hw).trans ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hnn : ∀ j, 0 ≤ ((normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + normSq2 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ :=
      fun j => pow_nonneg (distance_ratio_nonneg _ _ (sq_nonneg _)) _
    have h1 : ((normSq2 (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) / (1 + normSq2 (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ ≤
        (normSq2 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ :=
      pow_le_pow_left₀ (distance_ratio_nonneg _ _ (sq_nonneg _)) (distance_ratio_le_self _ _ (sq_nonneg _)) _
    have h2 : ∏ j ∈ Finset.univ.erase i, ((normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) /
        (1 + normSq2 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ ≤ K :=
      Finset.prod_le_prod₀ (fun j _ => hnn j)
        (fun j _ => pow_le_pow_left₀ (distance_ratio_nonneg _ _ (sq_nonneg _)) (norm_sq_sub_ratio_le _ _ (sq_nonneg _)) _)
    have hK0 : 0 ≤ K := Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [sum_norm_sq_nonneg3 (ξ j)]) _
    calc max C 0 * (Real.exp (Λ w) * (((normSq2 (U.p w - ξ i) + ‖1 - e i w‖ ^ 2) /
          (1 + normSq2 (U.p w) + ‖1 - e i w‖ ^ 2)) ^ μ * ∏ j ∈ Finset.univ.erase i,
          ((normSq2 (U.p w - ξ j) + ‖1 - e j w‖ ^ 2) / (1 + normSq2 (U.p w) + ‖1 - e j w‖ ^ 2)) ^ μ))
        ≤ max C 0 * (Real.exp (Λ w) * ((normSq2 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ * K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2
            (Finset.prod_nonneg fun j _ => hnn j) (pow_nonneg ?_ _)) (Real.exp_pos _).le) (le_max_right _ _)
          exact add_nonneg (sum_norm_sq_nonneg3 _) (sq_nonneg _)
      _ = max C 0 * K * Real.exp (Λ w) * (normSq2 (U.p w - U.p (x i)) + ‖1 - e i w‖ ^ 2) ^ μ := by ring
  · intro X' _ π d μ L hπ hL
    have hVProp : V.IsFiniteCover := hUV.1
    have hVPi : V.IsCoveringOfDegree π d := (hChange.2.2.2 X' π d hπ).1
    have hCoverV := hl.cover _ _ _ V π d hVProp hVPi
    have hCoverU := hl.cover _ _ _ U π d hU.1 hπ
    have hNearCusp : V.IsAdmissibleFunction (L + (μ : ℝ) • logDistanceWeight U ξ e) := by
      refine Submodule.add_mem _ (hChange.2.2.1 L hL) (Submodule.smul_mem _ _ ?_)
      obtain ⟨B, B', hB, hB', hBEq⟩ := hint
      rw [hBEq]
      exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
    refine VanishingConditionCount.dim_le_add_vanishing_conditions hl hT hU hUV x hxU π d μ hπ hL (hCoverV.2.2.2.2.2.1 _ hNearCusp) ?_
    intro f hf hfAux
    obtain ⟨-, -, C₀, hC₀⟩ := hf
    have hPullSpec := (hl.hData27 _ _ (U.pull π) hCoverU.1).2.2.2.2.2.2.2.2
    have hsep : ∀ j w, π w ∈ U.stableLead (ξ j) → e j (π w) = 1 → π w = x j := by
      intro j w hw h1
      by_contra hNonzero
      rw [(he j).2.2 (π w) hw hNonzero] at h1
      exact zero_ne_one h1
    obtain ⟨C, hCBound2⟩ := WeightedVanishingBound.global_weighted_vanishing_bound hl.hAddition3 hCoverU.1 ξ (fun j => e j ∘ π)
      (fun j => hU.1.2.1 _ (hxU j)) (fun j => hCoverU.2.2.1 _ (he j).1.1)
      (fun j w hw => by
        by_cases h : π w = x j
        · right; simp only [Function.comp_apply, h]; exact (he j).2.1
        · left; exact (he j).2.2 (π w) ⟨hw.1, hw.2⟩ h)
      (fun j k w hwj hj hwk hk => hx ((hsep j w ⟨hwj.1, hwj.2⟩ hj).symm.trans (hsep k w ⟨hwk.1, hwk.2⟩ hk)))
      (hPullSpec _ (hCoverU.2.2.2.2.2.1 L hL)).1 hC₀ μ
      (fun j w hw h1 => hfAux j w (hsep j w ⟨hw.1, hw.2⟩ h1))
    refine ⟨C, fun w hw => (hCBound2 w (hVU hw)).trans_eq ?_⟩
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add]
    rw [exp_mul_logWeight_eq_prod U ξ e μ (fun j => hpos j (π w) hw)]
    rfl

end ArithmeticCore.MilnorWood2.Core
