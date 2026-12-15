/- Reading edition
Develops unipotent translations, complexified automorphisms and their action on frames,
proves analyticity and invariance properties, and defines spaces of forms with weights and
characters used to cut out closed sets.
-/

import P.Shimura.T.ThreeStepGradingProjectors
import P.Shimura.M.MixedShimuraInputPackages
import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.productCoeff
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S Set Filter Topology
open MixedShimura2 (hIdem4 local_rules)

theorem summable_and_tendsto_count_ones {ι : Type} {z : ι → ℂ} (hz : Summable fun i => ‖z i‖) (b : ∀ i, ‖z i‖ ≤ 1) :
    (∀ j N, Summable fun i => z i ^ (j + 1) * ((1 + z i) / 2) ^ N) ∧ Tendsto (fun N => ∑' i, z i ^ (0 + 1) * ((1 + z i) / 2) ^ N)
      atTop (𝓝 (∑' i, ((if z i = 1 then 1 else 0 : ℝ) : ℂ))) := by
  have c : ∀ i, z i ≠ 1 → ‖(1 + z i) / 2‖ < 1 := fun i e => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (b i) e.symm one_half_pos one_half_pos (add_halves 1)
    rwa [show (1 + z i) / 2 = (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • z i by simp; ring]
  have k : ∀ j N i, ‖z i ^ (j + 1) * ((1 + z i) / 2) ^ N‖ ≤ ‖z i‖ := fun j N i => by
    rw [norm_mul, norm_pow, norm_pow, pow_succ', mul_assoc]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (b i)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ?_))
    by_cases e : z i = 1
    · simp [e]
    · exact (c i e).le
  refine ⟨fun j N => hz.of_norm_bounded (k j N), tendsto_tsum_of_dominated_convergence hz (fun i => ?_) (.of_forall (k 0))⟩
  split_ifs with e
  · simp [e]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c i e)).const_mul (z i)
theorem finite_setOf_ge_of_summable {ι : Type} {z : ι → ℝ} (hz : Summable z) {r : ℝ} (h : 0 < r) : {i | r ≤ z i}.Finite :=
  Set.Finite.subset (hz.tendsto_cofinite_zero.eventually_lt_const h) fun i (u : r ≤ z i) (v : z i < r) => v.not_ge u
theorem eq_zero_of_powerSums_eq_of_max {ι κ : Type} {z : ι → ℂ} {z' : κ → ℂ} (hz : Summable fun i => ‖z i‖) (hz' : Summable fun i => ‖z' i‖)
    (h : ∀ j, ∑' i, z i ^ (j + 1) = ∑' i, z' i ^ (j + 1)) (i : ι) (hi : ∀ k, ‖z' k‖ < ‖z i‖) : z i = 0 := by_contra fun c => by
  obtain ⟨m, m1, rho_inv_mul_rho⟩ := exists_max_image _ (fun i => ‖z i‖) (finite_setOf_ge_of_summable hz (norm_pos_iff.2 c)) ⟨i, le_refl ‖z i‖⟩
  have p := (norm_pos_iff.2 c).trans_le m1
  have s : ∀ {ι : Type} {w : ι → ℂ}, (Summable fun i => ‖w i‖) → Summable fun i => ‖w i / z m‖ := fun u => by
    simpa only [norm_div] using u.div_const _
  have b : ∀ k, ‖z' k / z m‖ < 1 := fun k => by rw [norm_div, div_lt_one p]; exact (hi k).trans_le m1
  obtain ⟨a1, a2⟩ := summable_and_tendsto_count_ones (s hz) fun k => by
    rw [norm_div, div_le_one p]; exact (le_total ‖z i‖ ‖z k‖).elim (rho_inv_mul_rho k) fun u => u.trans m1
  obtain ⟨hS, b2⟩ := summable_and_tendsto_count_ones (s hz') fun k => (b k).le
  have e : ∀ N j, ∑' i, (z i / z m) ^ (j + 1) * ((1 + z i / z m) / 2) ^ N = ∑' i, (z' i / z m) ^ (j + 1) * ((1 + z' i / z m) / 2) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one, div_pow, tsum_div_const, h]
    | succ N ih =>
      intro j
      have r : ∀ x : ℂ, x ^ (j + 1) * ((1 + x) / 2) ^ (N + 1) = (x ^ (j + 1) * ((1 + x) / 2) ^ N + x ^ (j + 1 + 1) * ((1 + x) / 2) ^ N) / 2 :=
        fun x => by ring
      simp only [r, tsum_div_const, (a1 j N).tsum_add (a1 (j + 1) N), (hS j N).tsum_add (hS (j + 1) N), ih]
  have := tendsto_nhds_unique (a2.congr fun N => e N 0) b2
  rw [tsum_congr fun k => congrArg ofReal (if_neg fun q : z' k / z m = 1 => (b k).ne (by rw [q, norm_one])), ← ofReal_tsum, ← ofReal_tsum,
    tsum_zero, ofReal_inj] at this
  refine (Summable.tsum_pos ((s hz).of_nonneg_of_le (fun _ => by positivity) fun k => ?_) (fun _ => by positivity) m ?_).ne' this
  · split_ifs with q
    · rw [q, norm_one]
    · exact norm_nonneg _
  · rw [if_pos (div_self (norm_pos_iff.1 p))]; exact one_pos
theorem exists_pow_mem_of_finite_translates {H : Type} [Group H] (Γ : Subgroup H) {T : Set H} (hT : T.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν : H, (∀ j : ℕ, ∃ t ∈ T, t⁻¹ * ν ^ j ∈ Γ) → ν ^ M ∈ Γ := by
  refine ⟨hT.toFinset.card.factorial, Nat.factorial_pos _, fun ν h => ?_⟩
  choose t t1 t2 using h
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hT.toFinset.card + 1))
    (t := hT.toFinset) (by simp) (f := t) fun j _ => hT.mem_toFinset.2 (t1 j)
  wlog l : i < j generalizing i j
  · exact this j v i u ne.symm e.symm (by omega)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) (show j - i ≤ hT.toFinset.card by have := Finset.mem_range.1 v; omega)
  rw [hc, pow_mul]
  refine pow_mem ?_ c
  have := mul_mem (inv_mem (t2 i)) (t2 j)
  rwa [e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at this

variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ}
theorem expTwoPiI_add (x y : ℂ) : hIdem4 (x + y) = hIdem4 x * hIdem4 y := by rw [hIdem4, mul_add, exp_add]; rfl
theorem expTwoPiI_ne_zero (x : ℂ) : hIdem4 x ≠ 0 := exp_ne_zero _
theorem norm_expTwoPiI (x : ℂ) : ‖hIdem4 x‖ = Real.exp (-(2 * Real.pi * x.im)) := by simp [hIdem4, norm_exp]
theorem ratCast_vec_add (χ χ' : Vec2 n ℚ) : splitting_map ℂ (χ + χ') = splitting_map ℂ χ + splitting_map ℂ χ' := funext fun _ => Rat.cast_add _ _
section
variable {R : Type} [Field R] [CharZero R] {s s' : Vec2 n R}
def nu2 (D : ActionCompatibilityData n) (s : Vec2 n R) : SquareMatrix n R := 1 + ad D.L R s
theorem ad_mulVec_mem_weightTwo (h : s ∈ G D R 2) (v : Vec2 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← exists_scaled_trace_projection (D := D) v, mulVec_add, mulVec_add, ad_grade_two_one_eq_zero h (proj_one_mul_vec_mem_grade_one v), ad_grade_two_two_eq_zero h (rho_inv_mul_rho v), add_zero, add_zero]; exact ad_mem_grade_add h (proj_zero_mul_vec_mem_grade_zero v)
theorem ad_mul_ad_eq_zero (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, ad_grade_two_two_eq_zero h (ad_mulVec_mem_weightTwo h' v), zero_mulVec]
theorem unipotent_mul (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : nu2 D s * nu2 D s' = nu2 D (s + s') := by
  simp only [nu2, ad_add, mul_add, add_mul, ad_mul_ad_eq_zero h h', one_mul, mul_one, add_zero, add_assoc]
theorem unipotent_zero : nu2 D (0 : Vec2 n R) = 1 := by rw [nu2, ad_zero, add_zero]
theorem unipotent_mul_neg (h : s ∈ G D R 2) : nu2 D s * nu2 D (-s) = 1 := by rw [unipotent_mul h (neg_mem h), add_neg_cancel, unipotent_zero]
theorem unipotent_det_ne_zero (h : s ∈ G D R 2) : (nu2 D s).det ≠ 0 := (isUnit_det_of_right_inverse (unipotent_mul_neg h)).ne_zero
theorem unipotent_preserves_lie (h : s ∈ G D R 2) : harm D.L (nu2 D s) := fun x => by
  rw [nu2, add_mulVec, one_mulVec, ad_add, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), ad_mul_ad_eq_zero (ad_mulVec_mem_weightTwo h x) h, ad_bracket_eq_commutator]
  noncomm_ring
end
theorem complexify_mul (a b : SquareMatrix n ℝ) : local_rules (a * b) = local_rules a * local_rules b := Matrix.map_mul (f := ofRealHom)
theorem complexify_one : local_rules (1 : SquareMatrix n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem complexify_unipotent (s : Vec2 n ℝ) : local_rules (nu2 D s) = nu2 D (permutationTags s) := by
  rw [nu2, nu2, ad_complexify, ← complexify_one]; exact Matrix.map_add _ ofReal_add _ _
theorem complexify_intMatrix (γ : IntGL n) : local_rules (hgZero2 ℝ γ) = hgZero2 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem eq_re_add_I_im (x : Vec2 n ℂ) : x = permutationTags (re ∘ x) + I • permutationTags (im ∘ x) := funext fun i => by simp [permutationTags, mul_comm I]
theorem preservesLie_complexify {m : ℕ} {L : LieLattice2 m} {a : SquareMatrix m ℝ} (h : harm L a) : harm L (local_rules a) := fun x => by
  have e : ∀ u, local_rules a * ad L ℂ (permutationTags u) = ad L ℂ (local_rules a *ᵥ permutationTags u) * local_rules a := fun u => by
    rw [local_rules, ← complexify_mulVec2, ad_complexify, ad_complexify]; exact (complexify_mul _ _).symm.trans ((congrArg local_rules (h u)).trans (complexify_mul _ _))
  rw [eq_re_add_I_im x, mulVec_add, mulVec_smul, ad_add, ad_add, ad_smul, ad_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem ofReal_mem_weightSpace {k : ℕ} {v : Vec2 n ℝ} (h : v ∈ G D ℝ k) : permutationTags v ∈ G D ℂ k := map_mem_grade ofRealHom h
variable {a b : SquareMatrix n ℝ} {s : Vec2 n ℂ} {B B₀ : Frame2 D μ₀} {g : SquareMatrix (complexDimension2 D μ₀) ℂ}
theorem aut_mulVec_fixes_weightTwo (h : IsAut2 D μ₀ a) (u : s ∈ G D ℂ 2) : local_rules a *ᵥ s = s := by
  rw [← (projections_of_mem_grade_two u).2.2, mulVec_mulVec, ← map_projTwo ofRealHom]
  exact congrArg (· *ᵥ s) ((complexify_mul _ _).symm.trans (congrArg local_rules (matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, h.2.2.1 _ (rho_inv_mul_rho v)])))
theorem aut_commutes_unipotent (h : IsAut2 D μ₀ a) (u : s ∈ G D ℂ 2) : local_rules a * nu2 D s = nu2 D s * local_rules a := by
  rw [nu2, mul_add, add_mul, preservesLie_complexify h.2.1, aut_mulVec_fixes_weightTwo h u, mul_one, one_mul]
theorem aut_complexify_det_ne_zero (h : IsAut2 D μ₀ a) : (local_rules a).det ≠ 0 := (ofRealHom.map_det a).symm.trans_ne (ofReal_ne_zero.2 h.1)
theorem aut_mulVec_mem_domain (h : IsAut2 D μ₀ a) (u : μ ∈ hermitianDomain2 D μ₀) : local_rules a *ᵥ μ ∈ hermitianDomain2 D μ₀ := h.2.2.2.le ⟨μ, u, rfl⟩
def modularAction (h : SquareMatrix n ℂ) (B : Frame2 D μ₀) : Frame2 D μ₀ := (hᵀ * of B :)
def frameRightMul (B : Frame2 D μ₀) (g : SquareMatrix (complexDimension2 D μ₀) ℂ) : Frame2 D μ₀ := (of B * g :)
def frameDomain (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) : Set (Frame2 D μ₀) := {B | ∃ μ, IsAdaptedFrame2 D μ₀ μ B}
def matrixSize (a : SquareMatrix n ℝ) : ℝ := 1 + ∑ i, ∑ j, |a i j|
theorem actOn_mul (h h' : SquareMatrix n ℂ) : modularAction h' (modularAction h B) = modularAction (h * h') B :=
  show h'ᵀ * (hᵀ * of B) = (h * h')ᵀ * of B by rw [transpose_mul, Matrix.mul_assoc]
theorem modular_action_one2 : modularAction 1 B = B := show (1 : SquareMatrix n ℂ)ᵀ * of B = of B by rw [transpose_one, Matrix.one_mul]
theorem modularAction_rightMul_comm (h : SquareMatrix n ℂ) : modularAction h (frameRightMul B g) = frameRightMul (modularAction h B) g := (Matrix.mul_assoc hᵀ (of B) g).symm
theorem isFrame_modularAction {h : SquareMatrix n ℂ} (m : harm D.L h) (d : h.det ≠ 0) (u : μ ∈ hermitianDomain2 D μ₀) (f : IsAdaptedFrame2 D μ₀ (h *ᵥ μ) B) : IsAdaptedFrame2 D μ₀ μ (modularAction h B) :=
  ⟨u, show _ * (hᵀ * of B) = -(hᵀ * of B) by
    rw [← Matrix.mul_assoc, ← transpose_mul, m, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg],
    (rank_mul_eq_right_of_isUnit_det hᵀ (of B) (by rw [det_transpose]; exact d.isUnit)).trans f.2.2⟩
theorem isFrame_rightMul (d : g.det ≠ 0) (f : IsAdaptedFrame2 D μ₀ μ B) : IsAdaptedFrame2 D μ₀ μ (frameRightMul B g) :=
  ⟨f.1, show _ * (of B * g) = -(of B * g) by rw [← Matrix.mul_assoc, f.2.1, Matrix.neg_mul],
    (rank_mul_eq_left_of_isUnit_det g (of B) d.isUnit).trans f.2.2⟩
theorem exists_preimage_isFrame_aut (h : IsAut2 D μ₀ a) (f : IsAdaptedFrame2 D μ₀ μ B) : ∃ μ', μ = local_rules a *ᵥ μ' ∧ IsAdaptedFrame2 D μ₀ μ' (modularAction (local_rules a) B) := by
  obtain ⟨μ', u, rfl⟩ := h.2.2.2.ge f.1
  exact ⟨μ', rfl, isFrame_modularAction (preservesLie_complexify h.2.1) (aut_complexify_det_ne_zero h) u f⟩
theorem modularAction_mem_frameDomain (h : IsAut2 D μ₀ a) (f : B ∈ frameDomain D μ₀) : modularAction (local_rules a) B ∈ frameDomain D μ₀ := let ⟨_, f⟩ := f; (exists_preimage_isFrame_aut h f).imp fun _ u => u.2
theorem analyticAt_entry (B : Frame2 D μ₀) (i j) : AnalyticAt ℂ (fun x : Frame2 D μ₀ => x i j) B :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := B)) i) j
theorem analyticAt_modularAction (h : SquareMatrix n ℂ) (B : Frame2 D μ₀) : AnalyticAt ℂ (modularAction h) B := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
  show AnalyticAt ℂ (fun x : Frame2 D μ₀ => ∑ k, h k i * x k j) B from Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAt_entry B k j)
theorem one_le_entryNorm (a : SquareMatrix n ℝ) : 1 ≤ matrixSize a := le_add_of_nonneg_right (by positivity)
theorem abs_entry_le_matrix_size (a : SquareMatrix n ℝ) (i j) : |a i j| ≤ matrixSize a := by
  have := (Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |a i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [matrixSize]; linarith
theorem matrix_size_mul_le (a b : SquareMatrix n ℝ) : matrixSize (a * b) ≤ matrixSize a * matrixSize b := by
  have : ∑ i, ∑ j, |(a * b) i j| ≤ (∑ i, ∑ k, |a i k|) * ∑ k, ∑ j, |b k j| := by
    simp only [Finset.sum_mul, mul_apply]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, |b k j|) (fun _ _ => by positivity) (Finset.mem_univ k))
      (abs_nonneg _)
  have p := one_le_entryNorm a
  have q := one_le_entryNorm b
  simp only [matrixSize] at *
  nlinarith

structure coefficientSpace (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (k : ℕ) (χ : Vec2 n ℚ) (f : Frame2 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f (frameDomain D μ₀)
  wt : ∀ B ∈ frameDomain D μ₀, ∀ g, g.det ≠ 0 → f (frameRightMul B g) * g.det ^ k = f B
  index : ∀ s ∈ G D ℂ 2, ∀ B ∈ frameDomain D μ₀, f (modularAction (nu2 D s) B) = hIdem4 (splitting_map ℂ χ ⬝ᵥ s) * f B
variable {k k' : ℕ} {χ χ' : Vec2 n ℚ} {f f' : Frame2 D μ₀ → ℂ} {Γ : Subgroup (IntGL n)}
theorem coeffSpace_of_strong (h : IsWeightedFrameForm D μ₀ k χ f) : coefficientSpace D μ₀ k χ f := ⟨h.holo, fun B ⟨μ, u⟩ => h.wt μ B u, fun s v B ⟨μ, u⟩ => h.index s v μ B u⟩
theorem strong_of_isForm (h : IsForm2 D μ₀ Γ k χ f) : IsWeightedFrameForm D μ₀ k χ f :=
  ⟨h.holo, h.wt, h.index, fun μ B u => (h.bdd μ B u).imp fun _ v => ⟨0, fun a w => by simpa using v a w⟩⟩
theorem coefficientSpace.c (z : ℂ) : coefficientSpace D μ₀ 0 0 fun _ => z := ⟨analyticOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [splitting_map, hIdem4, dotProduct]⟩
theorem coefficientSpace.mul (h : coefficientSpace D μ₀ k χ f) (h' : coefficientSpace D μ₀ k' χ' f') : coefficientSpace D μ₀ (k + k') (χ + χ') (f * f') :=
  ⟨h.holo.mul h'.holo, fun B u g v => by rw [Pi.mul_apply, Pi.mul_apply, ← h.wt B u g v, ← h'.wt B u g v]; ring, fun s v B u => by
    rw [Pi.mul_apply, Pi.mul_apply, h.index s v B u, h'.index s v B u, ratCast_vec_add, add_dotProduct, expTwoPiI_add]; ring⟩
theorem isForm_linear_comb (h : IsForm2 D μ₀ Γ k χ f) (h' : IsForm2 D μ₀ Γ k χ f') (c c' : ℂ) : IsForm2 D μ₀ Γ k χ (c • f + c' • f') := by
  refine ⟨(analyticOn_const.mul h.holo).add (analyticOn_const.mul h'.holo), fun μ B u g v => ?_, fun γ v μ B u => ?_, fun s v μ B u => ?_,
    fun μ B u => ?_⟩
  · show (c * f _ + c' * f' _) * _ = c * f B + c' * f' B
    rw [← h.wt μ B u g v, ← h'.wt μ B u g v]; ring
  · exact congrArg₂ (c * · + c' * ·) (h.inv γ v μ B u) (h'.inv γ v μ B u)
  · show c * f _ + c' * f' _ = _ * (c * f B + c' * f' B)
    rw [h.index s v μ B u, h'.index s v μ B u]; ring
  · obtain ⟨C, p⟩ := h.bdd μ B u
    obtain ⟨C', p'⟩ := h'.bdd μ B u
    refine ⟨‖c‖ * C + ‖c'‖ * C', fun a w => (norm_add_le (c * f _) (c' * f' _)).trans ?_⟩
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p a w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (p' a w) (norm_nonneg _))
def CharactersAgreeOn (D : ActionCompatibilityData n) (χ χ' : Vec2 n ℚ) : Prop := ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x
theorem mem_weightTwo_of_mem_span (u : s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (forall_mem_image.2 fun _ v => map_mem_grade (Rat.castHom ℂ) (D.low v)) u
theorem ratCast_dotProduct (χ x : Vec2 n ℚ) : splitting_map ℂ χ ⬝ᵥ splitting_map ℂ x = ((χ ⬝ᵥ x : ℚ) : ℂ) := by simp [splitting_map, dotProduct]
theorem CharactersAgreeOn.c (h : CharactersAgreeOn D χ χ') (u : s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ))) : splitting_map ℂ χ ⬝ᵥ s = splitting_map ℂ χ' ⬝ᵥ s :=
  LinearMap.eqOn_span' (f := dotProductBilin ℂ ℂ (splitting_map ℂ χ)) (g := dotProductBilin ℂ ℂ (splitting_map ℂ χ'))
    (forall_mem_image.2 fun x v => (ratCast_dotProduct χ x).trans ((congrArg _ (h x v)).trans (ratCast_dotProduct χ' x).symm)) u
def formSpan (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (Γ : Subgroup (IntGL n)) (k : ℕ) (χ : Vec2 n ℚ) : Submodule ℂ (Frame2 D μ₀ → ℂ) :=
  Submodule.span ℂ {F | ∃ χ', IsForm2 D μ₀ Γ k χ' F ∧ CharactersAgreeOn D χ' χ}
structure KernelTestBounds (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) : Prop where
  grp : ∀ a b, IsAut2 D μ₀ a → IsAut2 D μ₀ b → IsAut2 D μ₀ (a * b) ∧ IsAut2 D μ₀ a⁻¹
  domainStable : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ s ∈ G D ℂ 2, nu2 D s *ᵥ μ ∈ hermitianDomain2 D μ₀
  ex : ∀ μ ∈ hermitianDomain2 D μ₀, ∃ B, IsAdaptedFrame2 D μ₀ μ B
  two : ∀ μ B B', IsAdaptedFrame2 D μ₀ μ B → IsAdaptedFrame2 D μ₀ μ B' → ∃ g, g.det ≠ 0 ∧ B' = frameRightMul B g
variable (c : KernelTestBounds D μ₀)
include c
theorem KernelTestBounds.isFrame_unipotent_shift (u : s ∈ G D ℂ 2) (f : IsAdaptedFrame2 D μ₀ μ B) : IsAdaptedFrame2 D μ₀ (nu2 D (-s) *ᵥ μ) (modularAction (nu2 D s) B) :=
  isFrame_modularAction (unipotent_preserves_lie u) (unipotent_det_ne_zero u) (c.domainStable μ f.1 _ (neg_mem u)) (by rwa [mulVec_mulVec, unipotent_mul_neg u, one_mulVec])
theorem KernelTestBounds.isAut_unipotent_real {s : Vec2 n ℝ} (u : s ∈ G D ℝ 2) : IsAut2 D μ₀ (nu2 D s) := by
  refine ⟨unipotent_det_ne_zero u, unipotent_preserves_lie u, fun t v => by rw [nu2, add_mulVec, one_mulVec, ad_grade_two_two_eq_zero u v, add_zero], ?_⟩
  rw [show (nu2 D s).map ofReal = _ from complexify_unipotent s]
  exact Subset.antisymm (image_subset_iff.2 fun μ m => c.domainStable μ m _ (ofReal_mem_weightSpace u)) fun μ m =>
    ⟨_, c.domainStable μ m _ (neg_mem (ofReal_mem_weightSpace u)), by simp only [mulVec_mulVec, unipotent_mul_neg (ofReal_mem_weightSpace u), one_mulVec]⟩
theorem KernelTestBounds.forms2 {F} (h : F ∈ formSpan D μ₀ Γ k χ) : ∃ Φ ∈ forms2 D μ₀ Γ, ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (Vec2 n ℚ)) (f : Vec2 n ℚ → Frame2 D μ₀ → ℂ), (∀ χ' ∈ s, IsForm2 D μ₀ Γ k χ' (f χ') ∧ CharactersAgreeOn D χ' χ) ∧
      F = ∑ χ' ∈ s, f χ' := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨by simpa using isForm_linear_comb (p χ u).1 (p χ u).1 z 0, (p χ u).2⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
        simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      · exact ⟨by simpa using isForm_linear_comb (p χ v).1 (p' χ v').1 1 1, (p χ v).2⟩
      · exact p χ v
      · exact p' χ v'
      · exact ((Finset.mem_union.1 u).elim v v').elim
  have q : ∀ μ B, IsAdaptedFrame2 D μ₀ μ B → ((if ∀ B, IsAdaptedFrame2 D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := c.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).1.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, s, f, fun χ u => ⟨(p χ u).1, fun χ' u' x v => ((p χ u).2 x v).trans ((p χ' u').2 x v).symm⟩, q⟩,
    fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
theorem KernelTestBounds.hull2 (A : IsArithmeticSubgroup D μ₀ Γ) {W} (h : Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) W) : MixedShimura2.hull2 (Eqv D Γ) W = W := by
  obtain ⟨T, t, rfl⟩ := h
  refine Subset.antisymm ?_ fun μ u => ⟨μ, u, 1, one_mem _, 0, zero_mem _, by
    rw [show (1 : IntGL n).1.map _ = _ from cast_integral_matrix_one, ad_zero, add_zero, one_mul, one_mulVec]⟩
  rintro _ ⟨μ, u, γ, v, s, w, rfl⟩
  have a : IsAut2 D μ₀ (hgZero2 ℝ γ) := A.1 γ v
  have m := c.domainStable μ u.1 s (mem_weightTwo_of_mem_span w)
  have m' := aut_mulVec_mem_domain a m
  rw [← mulVec_mulVec, show γ.1.map _ = _ from (complexify_intMatrix γ).symm]
  refine ⟨m', fun F y => ?_⟩
  obtain ⟨k, σ, f, p, q⟩ := t y
  obtain ⟨B, z⟩ := c.ex _ m'
  have hMem := isFrame_modularAction (preservesLie_complexify a.2.1) (aut_complexify_det_ne_zero a) m z
  have := (q μ _ (isFrame_modularAction (unipotent_preserves_lie (mem_weightTwo_of_mem_span w)) (unipotent_det_ne_zero (mem_weightTwo_of_mem_span w)) u.1 hMem)).1 (u.2 F y)
  refine (q _ B z).2 ?_
  obtain rfl | ⟨χ₁, o⟩ := σ.eq_empty_or_nonempty
  · rfl
  rw [Finset.sum_congr rfl (g := fun χ => hIdem4 (splitting_map ℂ χ₁ ⬝ᵥ s) * f χ B) fun χ o' => by
    rw [(coeffSpace_of_strong (strong_of_isForm (p χ o').1)).index s (mem_weightTwo_of_mem_span w) _ ⟨_, hMem⟩, CharactersAgreeOn.c ((p χ o').2 χ₁ o) w, complexify_intMatrix]
    exact congrArg _ ((p χ o').1.inv γ v _ B z), ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (expTwoPiI_ne_zero _)
omit c in
theorem charactersAgree_of_exp_eq (h : ∀ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ)), hIdem4 (splitting_map ℂ χ ⬝ᵥ s) = hIdem4 (splitting_map ℂ χ' ⬝ᵥ s)) : CharactersAgreeOn D χ χ' :=
  fun x w => by_contra fun ne => by
    have d : ((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ) ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne ne)
    have := h ((2 * (((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ)))⁻¹ • splitting_map ℂ x) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, w, rfl⟩))
    rw [dotProduct_smul, dotProduct_smul, ratCast_dotProduct, ratCast_dotProduct, hIdem4, hIdem4, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← mul_sub,
      ← smul_sub, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ d, show 2 * Real.pi * I * 2⁻¹ = Real.pi * I by ring, exp_pi_mul_I] at this
    norm_num at this
theorem KernelTestBounds.split {W : Set (Vec2 n ℂ)} (w : W ⊆ hermitianDomain2 D μ₀) (e : MixedShimura2.hull2 (Eqv D Γ) W = W) {σ : Finset (Vec2 n ℚ)} {f : Vec2 n ℚ → Frame2 D μ₀ → ℂ}
    (p : ∀ χ ∈ σ, IsForm2 D μ₀ Γ k χ (f χ)) (y : IsAdaptedFrame2 D μ₀ μ B) (b2 : ∑ χ ∈ σ, f χ B ≠ 0)
    (first_index_card_le_two_pow_T : ∀ μ ∈ W, ∀ B, IsAdaptedFrame2 D μ₀ μ B → ∑ χ ∈ σ, f χ B = 0) : ∃ Φ ∈ MixedShimura3.forms2 D μ₀ Γ, Φ μ ≠ 0 ∧ ∀ μ ∈ W, Φ μ = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Vec2 n ℚ → Multiplicative (MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ))) →* ℂ, ∀ χ s, ψ χ s = hIdem4 (splitting_map ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => hIdem4 (splitting_map ℂ χ ⬝ᵥ s.toAdd.1), by simp [hIdem4]⟩, fun s t => by simp [expTwoPiI_add]⟩, fun _ _ => rfl⟩
  have hFiber := fun φ : Vec2 n ℚ → ℂ => Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ) φ
  rw [← hFiber] at b2
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero b2
  obtain ⟨χ₁, -, rfl⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, a1, a2⟩ := c.forms2 (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = ψ χ₁, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, charactersAgree_of_exp_eq fun s u => (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by
      rw [(Finset.mem_filter.1 v).2, hψ]; rfl)⟩)
  refine ⟨Φ, a1, mt (a2 μ B y).1 (by rwa [Finset.sum_apply]), fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' (w u')
  rw [a2 μ' B' y', Finset.sum_apply]
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B') (funext fun s => ?_) _ o
  have := first_index_card_le_two_pow_T _ (e.le ⟨μ', u', 1, one_mem _, _, neg_mem s.toAdd.2, by
    rw [show (1 : IntGL n).1.map _ = _ from cast_integral_matrix_one, one_mul, nu2]⟩) _ (c.isFrame_unipotent_shift (mem_weightTwo_of_mem_span s.toAdd.2) y')
  rw [← hFiber] at this
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ v => ?_
  rw [← (Finset.mem_filter.1 v).2, mul_comm, hψ]
  exact ((p χ (Finset.mem_filter.1 v).1).index _ (mem_weightTwo_of_mem_span s.toAdd.2) _ _ y').symm
theorem KernelTestBounds.closed_iff_bot_closed_and_hull (A : IsArithmeticSubgroup D μ₀ Γ) (W) : Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) W ↔
    Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) W ∧ MixedShimura2.hull2 (Eqv D Γ) W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, c.hull2 A h⟩, fun ⟨h, e⟩ => Siegel4.FiniteIndexZilberPink.closed_iff2.2 ⟨(Siegel4.FiniteIndexZilberPink.closed_iff2.1 h).1, fun μ u z => ?_⟩⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩, fun _ _ x v => by
      rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, b2, first_index_card_le_two_pow_T⟩ := (Siegel4.FiniteIndexZilberPink.closed_iff2.1 h).2 μ u z
  obtain ⟨B, y⟩ := c.ex μ u
  exact c.split (k := k) (σ := σ) (f := f) (Siegel4.FiniteIndexZilberPink.closed_iff2.1 h).1 e (fun χ o => ⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩) y
    (mt (q μ B y).2 b2) fun μ v B y => (q μ B y).1 (first_index_card_le_two_pow_T μ v)
end MixedShimura3.productCoeff
