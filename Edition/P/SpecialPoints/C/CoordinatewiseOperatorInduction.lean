/- Reading edition
Applies a one-variable differential operator along single coordinates of analytic
functions on a half-plane product, tracking weighted growth on boxes and showing span
membership is preserved coordinate by coordinate.
-/

import P.SpecialPoints.P.PuncturedPolydiscAndPolynomialCalculus

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.FrameGraph
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a n q m N K d R : ℕ} {p : ℕ → Polynomial ℂ} {ι : Type} {e : V a → ℂ} {z : V a} {j l : Fin a} {S : Finset (Fin a)} {C κ : ℝ} {ξ : ℂ}

abbrev U (a : ℕ) := shiftedUpperHalfSpace (3 / 4) a
def certificateBoxes (e : V a → ℂ) (z : V a) (j : Fin a) (ξ : ℂ) : ℂ := e (update z j ξ)
def coordDeriv2 (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := fderiv ℂ e z (Pi.single j 1)
def operatorAlongCoord (N : ℕ) (p : ℕ → Polynomial ℂ) (j : Fin a) (e : V a → ℂ) (z : V a) : ℂ := diffOperatorSum N p (certificateBoxes e z j) (z j)
theorem upper_triangular (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : update z j ξ ∈ U a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using x, by simpa [c] using h l]
theorem eventually_im_gt_neg_three_quarters (x : -(3 / 4) < ξ.im) : ∀ᶠ η in 𝓝 ξ, -(3 / 4) < η.im := (isOpen_lt continuous_const continuous_im).mem_nhds x
theorem analyticAt_slice (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : AnalyticAt ℂ (certificateBoxes e z j) ξ :=
  (o _ (upper_triangular h j x)).comp (analyticAt_update z j ξ)
theorem hasDerivAt_slice (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) (j : Fin a) (x : -(3 / 4) < ξ.im) : HasDerivAt (certificateBoxes e z j) (certificateBoxes (coordDeriv2 j e) z j ξ) ξ :=
  (o _ (upper_triangular h j x)).differentiableAt.hasFDerivAt.comp_hasDerivAt ξ (hasDerivAt_update z j ξ)
theorem analyticOn_partial_deriv (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (coordDeriv2 j e) (U a) := fun z h =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : V a)).analyticAt _).comp (o z h).fderiv
theorem analytic_and_iterated_deriv_coord_slice (i : ℕ) (o : AnalyticOnNhd ℂ e (U a)) :
    AnalyticOnNhd ℂ ((coordDeriv2 j)^[i] e) (U a) ∧ ∀ z ∈ U a, iteratedDeriv i (certificateBoxes e z j) (z j) = (coordDeriv2 j)^[i] e z := by
  induction i generalizing e with
  | zero => exact ⟨o, fun z _ => by simp [certificateBoxes]⟩
  | succ i h =>
    refine ⟨(h (analyticOn_partial_deriv o)).1, fun z c => ?_⟩
    rw [iteratedDeriv_succ', iterate_succ_apply, ← (h (analyticOn_partial_deriv o)).2 z c]
    exact EventuallyEq.iteratedDeriv_eq i ((eventually_im_gt_neg_three_quarters (c j)).mono fun η x => (hasDerivAt_slice o c j x).deriv)
theorem operator_eq_sum_partials (o : AnalyticOnNhd ℂ e (U a)) (h : z ∈ U a) : operatorAlongCoord N p j e z = ∑ i ∈ range N, (p i).eval (z j) * (coordDeriv2 j)^[i] e z := by
  unfold operatorAlongCoord diffOperatorSum; exact sum_congr rfl fun i _ => by rw [(analytic_and_iterated_deriv_coord_slice i o).2 z h]
theorem analyticOn_operator (o : AnalyticOnNhd ℂ e (U a)) : AnalyticOnNhd ℂ (operatorAlongCoord N p j e) (U a) :=
  AnalyticOnNhd.congr isOpen_shiftedUpperHalfPlanes (fun z h => Finset.analyticAt_fun_sum _ fun i _ =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z).aeval_polynomial (p i)).mul ((analytic_and_iterated_deriv_coord_slice i o).1 z h)) fun z h => (operator_eq_sum_partials o h).symm
theorem operator_linear_comb (s : Finset ι) (c : ι → ℂ) {g : ℂ → ℂ} {h : ι → ℂ → ℂ} (o : ∀ t ∈ s, AnalyticAt ℂ (h t) ξ)
    (u : ∀ᶠ η in 𝓝 ξ, g η = ∑ t ∈ s, c t * h t η) : diffOperatorSum N p g ξ = ∑ t ∈ s, c t * diffOperatorSum N p (h t) ξ := by
  simp only [diffOperatorSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EventuallyEq.iteratedDeriv_eq i u, iteratedDeriv_fun_sum fun t x => (analyticAt_const.fun_mul (o t x)).contDiffAt, mul_sum]
  exact sum_congr rfl fun t _ => by rw [iteratedDeriv_const_mul_field]; ring
theorem operator_sub {g h : ℂ → ℂ} (o : AnalyticAt ℂ g ξ) (o' : AnalyticAt ℂ h ξ) : diffOperatorSum N p (g - h) ξ = diffOperatorSum N p g ξ - diffOperatorSum N p h ξ := by
  simp only [diffOperatorSum, ← sum_sub_distrib, ← mul_sub, iteratedDeriv_sub o.contDiffAt o'.contDiffAt]
theorem slice_operator_eq : certificateBoxes (operatorAlongCoord N p j e) z j = diffOperatorSum N p (certificateBoxes e z j) := funext fun ξ => by
  unfold certificateBoxes operatorAlongCoord certificateBoxes; simp only [update_idem, update_self]
theorem operator_update_other_coord (c : l ≠ j) : operatorAlongCoord N p l e (update z j ξ) = diffOperatorSum N p (certificateBoxes e (update z j ξ) l) (z l) := by rw [operatorAlongCoord, update_of_ne c]

theorem third_fwdDiff_expand (g : ℂ → ℂ) (ξ : ℂ) : (fwdDiff 1)^[3] g ξ = ∑ k : Fin 4, (![-1, 3, -3, 1] : Fin 4 → ℂ) k * g (ξ + (k : ℕ)) := by
  simp [fwdDiff, Fin.sum_univ_four, add_assoc]; ring_nf
def restrictedStrip (S : Finset (Fin a)) : Set (V a) :=
  {z | ∀ l, (-(1 / 2) < (z l).im ∧ |(z l).re| ≤ 5) ∧ (l ∈ S → -(1 / 4) < (z l).im ∧ |(z l).re| < 1)}
def wt (K : ℕ) (S : Finset (Fin a)) (z : V a) : ℝ := Real.exp (2 * π * K * ∑ l ∈ Sᶜ, (z l).im)
theorem mem_domain_of_mem_box (h : z ∈ restrictedStrip S) : z ∈ U a := fun l => lt_trans (by norm_num) (h l).1.1
theorem update_mem_box {S' : Finset (Fin a)} (h : z ∈ restrictedStrip S) (u : S' ⊆ S) (x : -(1 / 2) < ξ.im) (y : |ξ.re| ≤ 5) (w : j ∈ S' → -(1 / 4) < ξ.im ∧ |ξ.re| < 1) :
    update z j ξ ∈ restrictedStrip S' := fun l => by
  by_cases c : l = j
  · subst c; rw [update_self]; exact ⟨⟨x, y⟩, w⟩
  · rw [update_of_ne c]; exact ⟨(h l).1, fun t => (h l).2 (u t)⟩
theorem weight_update_insert (c : l ∉ S) : wt K S (update z l ξ) = wt K (insert l S) z * Real.exp (2 * π * K * ξ.im) := by
  rw [wt, wt, ← Real.exp_add, ← mul_add, compl_insert, ← sum_erase_add _ _ (mem_compl.2 c), update_self]
  congr 3
  exact sum_congr rfl fun t x => by rw [update_of_ne (ne_of_mem_erase x)]
structure WeightedAnalyticError (K : ℕ) (S : Finset (Fin a)) (C : ℝ) (e : V a → ℂ) : Prop where
  hAnalytic2 : AnalyticOnNhd ℂ e (U a)
  hFwdDiffZero : ∀ j ∉ S, ∀ z ∈ U a, ∀ ξ : ℂ, -(3 / 4) < ξ.im → (fwdDiff 1)^[3] (certificateBoxes e z j) ξ = 0
  hNormBound42 : ∀ z ∈ restrictedStrip S, ‖e z‖ ≤ C * wt K S z
  exists_lipschitz_bound : ∀ j ∈ S, ∀ z ∈ restrictedStrip S, ∀ ξ : ℂ, (z j).im ≤ ξ.im → |ξ.re| < 1 →
    ‖e (update z j ξ) - e z‖ ≤ C * wt K S z * Real.exp (-π * (z j).im) * ‖ξ - z j‖
theorem WeightedAnalyticError.congr (h : WeightedAnalyticError K S C e) {e' : V a → ℂ} (u : ∀ z ∈ U a, e z = e' z) : WeightedAnalyticError K S C e' where
  hAnalytic2 := h.hAnalytic2.congr isOpen_shiftedUpperHalfPlanes u
  hFwdDiffZero j x z c ξ y := by
    rw [← h.hFwdDiffZero j x z c ξ y, third_fwdDiff_expand, third_fwdDiff_expand]
    exact sum_congr rfl fun k _ => by rw [certificateBoxes, certificateBoxes, u _ (upper_triangular c j (by simpa using y))]
  hNormBound42 z c := u z (mem_domain_of_mem_box c) ▸ h.hNormBound42 z c
  exists_lipschitz_bound j x z c ξ y w := by rw [← u z (mem_domain_of_mem_box c), ← u _ (upper_triangular (mem_domain_of_mem_box c) j ((mem_domain_of_mem_box c j).trans_le y))]; exact h.exists_lipschitz_bound j x z c ξ y w
def One (K N : ℕ) (p : ℕ → Polynomial ℂ) (κ : ℝ) : Prop := ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
  (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[3] g z = 0) →
  (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ 5 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
  ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖diffOperatorSum N p g z‖ ≤ κ * B ∧ ‖deriv (diffOperatorSum N p g) z‖ ≤ κ * B * Real.exp (-π * z.im)
theorem hThreeLtFour (x : -(1 / 2) < ξ.im) : -(3 / 4) < ξ.im := lt_trans (by norm_num) x
theorem WeightedAnalyticError.exists_power_series_correction (o : One K N p κ) (h : WeightedAnalyticError K S C e) (c : l ∉ S) : WeightedAnalyticError K (insert l S) (κ * C) (operatorAlongCoord N p l e) := by
  have key : ∀ z ∈ restrictedStrip (insert l S), _ := fun z x => o (certificateBoxes e z l) (C * wt K (insert l S) z) (fun _ y => analyticAt_slice h.hAnalytic2 (mem_domain_of_mem_box x) l (hThreeLtFour y))
    (fun _ y => h.hFwdDiffZero l c z (mem_domain_of_mem_box x) _ (hThreeLtFour y)) fun ξ y w => by
      rw [mul_assoc, ← weight_update_insert c]; exact h.hNormBound42 _ (update_mem_box x (subset_insert _ _) y w fun t => (c t).elim)
  have hInsertMem : ∀ z ∈ restrictedStrip (insert l S), _ := fun z x => (x l).2 (mem_insert_self l S)
  refine ⟨analyticOn_operator h.hAnalytic2, fun j x z u ξ y => ?_, fun z x => by rw [mul_assoc]; exact (key z x _ (hInsertMem z x).1 (hInsertMem z x).2).1, fun j x z u ξ y w => ?_⟩
  · have n : l ≠ j := fun t => x (t ▸ mem_insert_self _ _)
    rw [third_fwdDiff_expand]
    simp only [certificateBoxes, operator_update_other_coord n]
    rw [← operator_linear_comb (g := fun _ => 0) univ _ (fun k _ => analyticAt_slice h.hAnalytic2 (upper_triangular u j (by simpa using y)) l (u l)) ((eventually_im_gt_neg_three_quarters (u l)).mono fun η t => by
      rw [← h.hFwdDiffZero j (fun t => x (mem_insert_of_mem t)) _ (upper_triangular u l t) ξ y, third_fwdDiff_expand]
      exact sum_congr rfl fun k _ => by rw [certificateBoxes, certificateBoxes, update_comm n])]
    simpa using operator_linear_comb (N := N) (p := p) (g := fun _ => 0) (ξ := z l) (∅ : Finset Unit) 0 (h := 0) (by simp) (by simp)
  by_cases n : l = j
  · subst n
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := certificateBoxes (operatorAlongCoord N p l e) z l) (C := κ * (C * wt K (insert l S) z) * Real.exp (-π * (z l).im))
      (s := {η : ℂ | (z l).im ≤ η.im} ∩ ({η : ℂ | -1 < η.re} ∩ {η : ℂ | η.re < 1})) (x := z l) (y := ξ)
      (fun η t => (analyticAt_slice (analyticOn_operator h.hAnalytic2) (mem_domain_of_mem_box u) l ((mem_domain_of_mem_box u l).trans_le t.1)).differentiableAt) (fun η t => by
        obtain ⟨hAdjoint, hKAddTwo⟩ := key z u η ((hInsertMem z u).1.trans_le t.1) (abs_lt.2 t.2)
        rw [slice_operator_eq]
        exact hKAddTwo.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, show (z l).im ≤ η.im from t.1]))
          ((norm_nonneg _).trans hAdjoint)))
      ((convex_halfSpace_im_ge _).inter ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))) ⟨le_refl (z l).im, abs_lt.1 (hInsertMem z u).2⟩ ⟨y, abs_lt.1 w⟩
    simpa only [certificateBoxes, update_eq_self, mul_assoc] using this
  have hjS : j ∈ S := (mem_insert.1 x).resolve_left (Ne.symm n)
  have v := upper_triangular (mem_domain_of_mem_box u) j ((mem_domain_of_mem_box u j).trans_le y)
  rw [operator_update_other_coord n, operatorAlongCoord, ← operator_sub (analyticAt_slice h.hAnalytic2 v l (mem_domain_of_mem_box u l)) (analyticAt_slice h.hAnalytic2 (mem_domain_of_mem_box u) l (mem_domain_of_mem_box u l))]
  refine (o _ (C * wt K (insert l S) z * Real.exp (-π * (z j).im) * ‖ξ - z j‖) (fun _ t => (analyticAt_slice h.hAnalytic2 v l (hThreeLtFour t)).sub (analyticAt_slice h.hAnalytic2 (mem_domain_of_mem_box u) l (hThreeLtFour t)))
    (fun η t => ?_) (fun η t r => ?_) _ (hInsertMem z u).1 (hInsertMem z u).2).1.trans_eq (by ring)
  · have a1 := h.hFwdDiffZero l c _ v η (hThreeLtFour t)
    have a2 := h.hFwdDiffZero l c _ (mem_domain_of_mem_box u) η (hThreeLtFour t)
    rw [third_fwdDiff_expand] at a1 a2 ⊢
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, a1, a2, sub_zero]
  · have := h.exists_lipschitz_bound j hjS _ (update_mem_box u (subset_insert _ _) t r (j := l) fun t => (c t).elim) ξ (by rwa [update_of_ne (Ne.symm n)]) w
    rw [update_of_ne (Ne.symm n), weight_update_insert c, update_comm n] at this
    exact this.trans_eq (by ring)
theorem WeightedAnalyticError.fin (h : WeightedAnalyticError K univ C e) (x : z ∈ BoundedWittIndex a) : ‖e z‖ ≤ C ∧ ∀ j, ‖coordDeriv2 j e z‖ ≤ C * Real.exp (-π * (z j).im) := by
  have u : z ∈ restrictedStrip univ := fun l => ⟨⟨lt_trans (by norm_num) (x l).2, (x l).1.le.trans (by norm_num)⟩, fun _ => (x l).symm⟩
  have w : wt K univ z = 1 := by simp [wt]
  have b : ‖e z‖ ≤ C := by simpa [w] using h.hNormBound42 z u
  refine ⟨b, fun j => ?_⟩
  have d : HasDerivAt (fun ξ => certificateBoxes e z j (z j + ξ)) (coordDeriv2 j e z) ((0 : ℝ) : ℂ) := by
    have := hasDerivAt_slice h.hAnalytic2 (mem_domain_of_mem_box u) j (mem_domain_of_mem_box u j)
    rw [certificateBoxes, update_eq_self] at this
    exact HasDerivAt.comp_const_add _ _ (by rwa [ofReal_zero, add_zero])
  refine d.comp_ofReal.le_of_lip' (mul_nonneg ((norm_nonneg _).trans b) (Real.exp_pos _).le) ?_
  have : ∀ᶠ t : ℝ in 𝓝 0, |(z j).re + t| < 1 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using (x j).1)
  filter_upwards [this] with t r
  simpa [certificateBoxes, w] using h.exists_lipschitz_bound j (mem_univ j) z u (z j + t) (by simp) (by simpa using r)

variable {f : V a → V m} {G : V a → scaleFactor7 n q} {v : Fin n → V a → ℂ}
def HasBoundedColumnExpansion (f : V a → V m) (G : V a → scaleFactor7 n q) (d : ℕ) (v : Fin n → V a → ℂ) : Prop :=
  ∃ A : Fin q → V a → ℂ, (∀ t, Place2 d (U a) f (A t)) ∧ ∀ i, ∀ z ∈ U a, v i z = ∑ t, G z i t * A t z
variable (g : ∀ i k, AnalyticOnNhd ℂ (G · i k) (U a)) (hfPrimrec : bigN R (U a) f) (hScheme4 : Scheme2 R f G)
include g hfPrimrec
theorem HasBoundedColumnExpansion.hAnalytic2 (h : HasBoundedColumnExpansion f G d v) (i : Fin n) : AnalyticOnNhd ℂ (v i) (U a) := h.elim fun _ h =>
  AnalyticOnNhd.congr isOpen_shiftedUpperHalfPlanes (fun z c => Finset.analyticAt_fun_sum _ fun t _ => (g i t z c).mul ((h.1 t).hAnalytic2 isOpen_shiftedUpperHalfPlanes hfPrimrec.1 z c)) fun z c => (h.2 i z c).symm
include hScheme4
theorem HasBoundedColumnExpansion.coord_deriv (h : HasBoundedColumnExpansion f G d v) : HasBoundedColumnExpansion f G (d + R) fun i => coordDeriv2 j (v i) := by
  obtain ⟨A, s, u⟩ := h
  obtain ⟨Ω, o, w⟩ := hScheme4 j
  refine ⟨_, fun t => (Place2.sum2 univ fun k _ => (s k).mul (o t k)).add ((s t).shiftDerivation isOpen_shiftedUpperHalfPlanes hfPrimrec j), fun i z c => ?_⟩
  show fderiv ℂ (v i) z (Pi.single j 1) = _
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_shiftedUpperHalfPlanes.mem_nhds c) (u i)), (HasFDerivAt.fun_sum fun t _ =>
    (g i t z c).differentiableAt.hasFDerivAt.fun_mul ((s t).hAnalytic2 isOpen_shiftedUpperHalfPlanes hfPrimrec.1 z c).differentiableAt.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, w z c, Matrix.mul_apply,
    mul_add, sum_add_distrib, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem HasBoundedColumnExpansion.generalPosition_apply (h : HasBoundedColumnExpansion f G d v) (dp : ∀ i, (p i).natDegree ≤ 3) (hRankDist2 : Place2 R (U a) f (· j)) : HasBoundedColumnExpansion f G (d + (N + 3) * R) fun i => operatorAlongCoord N p j (v i) := by
  have : ∀ k, HasBoundedColumnExpansion f G (d + k * R) fun i => (coordDeriv2 j)^[k] (v i) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k u => simpa only [iterate_succ_apply', add_mul, one_mul, add_assoc] using u.coord_deriv g hfPrimrec hScheme4 (j := j)
  choose A s u using this
  refine ⟨_, fun t => Place2.sum2 (range N) fun k x => ((hRankDist2.polynomial_eval2 (dp k)).mul (s k t)).mono (by nlinarith [mem_range.1 x]), fun i z c => ?_⟩
  simp only [operator_eq_sum_partials (h.hAnalytic2 g hfPrimrec i) c, u _ i z c, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem exists_approximation_zeroed_coords (o : One K N p κ) (dp : ∀ i, (p i).natDegree ≤ 3) (hPolyReproduce : ∀ u : Polynomial ℂ, u.natDegree < 3 → ∀ ξ, diffOperatorSum N p u.eval ξ = u.eval 0)
    (hRankDist2 : ∀ j, Place2 R (U a) f (· j)) (h : HasBoundedColumnExpansion f G d v) {θ : Fin n → V a → ℂ} (t : ∀ i z j, ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ certificateBoxes (θ i) z j = u.eval)
    (b : ∀ i, WeightedAnalyticError K ∅ C fun z => v i z - θ i z) (S : Finset (Fin a)) :
    ∃ v, HasBoundedColumnExpansion f G (d + S.card * ((N + 3) * R)) v ∧ ∀ i, WeightedAnalyticError K S (κ ^ S.card * C) fun z => v i z - θ i (S.piecewise 0 z) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨v, by simpa using h, by simpa using b⟩
  | insert l S c u =>
    obtain ⟨v, h, b⟩ := u
    rw [card_insert_of_notMem c, add_mul, one_mul, ← add_assoc, pow_succ', mul_assoc]
    refine ⟨_, h.generalPosition_apply g hfPrimrec hScheme4 dp (hRankDist2 l), fun i => ((b i).exists_power_series_correction o c).congr fun z x => ?_⟩
    obtain ⟨u, u1, huEval⟩ := t i (S.piecewise 0 z) l
    have : certificateBoxes (fun z => v i z - θ i (S.piecewise 0 z)) z l = certificateBoxes (v i) z l - u.eval := funext fun ξ => by
      rw [← huEval]; simp only [certificateBoxes, Pi.sub_apply, update_piecewise_of_notMem _ _ _ c]
    rw [operatorAlongCoord, this, operator_sub (h := u.eval) (analyticAt_slice (h.hAnalytic2 g hfPrimrec i) x l (x l)) (analyticAt_id.aeval_polynomial u), hPolyReproduce u u1, piecewise_insert, ← congrFun huEval 0]
    rfl

end PureShimuraBounds2.HeightSizeComparisons.FrameGraph
