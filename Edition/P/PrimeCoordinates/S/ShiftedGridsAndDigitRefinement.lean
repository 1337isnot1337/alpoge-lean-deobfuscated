/- Reading edition
Controls the valuation of coordinates near shifted grid boundaries and proves digit order
refinement and floor decomposition away from those boundaries.
-/

module

public import P.PrimeCoordinates.C.CompatibleProjectionDecompositions

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]

def exists_bounded_coeffs_det_ne_zero (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem shifted_grid_inter_Icc_finite {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (exists_bounded_coeffs_det_ne_zero Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, hWitness⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← hWitness]; gcongr
  · rw [← hWitness]; gcongr
  · simp only [← hWitness]; field_simp; ring

theorem exists_small_step_val_increments (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (ValuedLattice.val_mono (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have hStepFamily := CompleteValuedLattice.isGLB_val_iInf (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at hStepFamily
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := hStepFamily.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [ValuedLattice.val_mono (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem ProjectionDecomposition.val_E_finite_union_le (F : ProjectionDecomposition M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.E_eq_bot_of_forall_not_mem (by simp), CompleteValuedLattice.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.val_E_union_le _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def GaussianRayAgreement.le_ack_five_factorial_add {e : LocalModels.CellDecomposition M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : GaussianRayAgreement e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem exists_range_eq_approxClosure (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : LocalModels.CellDecomposition M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : GaussianRayAgreement e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.le_ack_five_factorial_add Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hDeltaAux, h⟩ := exists_small_step_val_increments (α.truncate2 ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (ValuedLattice.val_mono (ProjectionDecomposition.E_mono ?_)) ((C.val_E_finite_union_le h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.coeff_mem4 k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.val_E_inter_compl_of_subset (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (ValuedLattice.val_mono (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : Filtration2.IsOpposite α α')
theorem prime_pow_real_pos (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem rounded_step_eq_truncated_step (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (primePowerCell p h j θ ϱ).z.step u = (α.truncate2 ϱ).step ((u - θ) / p ^ j) := by
  have hp := prime_pow_real_pos p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [rounded_pair_z_eq_normalize_trunc, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, Filtration2.step_truncate, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace GaussianRayAgreement
variable {e : LocalModels.CellDecomposition M} {ϱ : ℕ} {Γ : Set ℝ} (C : GaussianRayAgreement e α α' ϱ Γ I)
theorem represents_shifted_floor (h₁ : Filtration2.CancelsOnSteps e.z e.z' α) (h₂ : Filtration2.CancelsOnSteps e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : exists_bounded_coeffs_det_ne_zero (p ^ j) θ ⊆ Γ) :
    C.DegreeCompatible (primePowerCell p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := prime_pow_real_pos p j
  refine C.represents_of_steps_and_invariance (fun u => ?_)
    (C.bounded_images_form_sublattice _ (cancels_on_rounded_pair h j θ ϱ e.of_equiv2 h₁ h₂).2 (cancels_on_steps_of_discretization h j θ ϱ).2)
  rw [rounded_step_eq_truncated_step h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem admissibleMultiplicityFamilies {S : M.Sub Unit} (hS : Filtration2.IsCellSplit e.z e.z' S) : C.IsFiberStable C.m S := fun n =>
  invariant_iff_maps_mem.1 (invariant_iff_map_le.2 (C.eval_pairing_cancels n S hS))
theorem represents_of_piecewise_gradings {c : LocalModels.CellDecomposition M} {cs : ℤ → LocalModels.CellDecomposition M} (hc : GluedAlongPieces e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.DegreeCompatible (cs (C.m k)) (f (C.m k))) : C.DegreeCompatible c fun k => f (C.m k) k := fun a =>
  ⟨C.eq_E_of_fiber_intersections (C.admissibleMultiplicityFamilies (hc.eval_pairing_cancels.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.gradedPiece_eq_image, (hc.eq _ a).1, (hf k a).1],
    C.eq_E_of_fiber_intersections (C.admissibleMultiplicityFamilies (hc.eval_pairing_cancels.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.gradedPiece_eq_image, (hc.eq _ a).2, (hf k a).2]⟩
end GaussianRayAgreement

def cappedFractFloor (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem floor_mul_add_eq_floor_fract (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem digit_nonneg_and_lt {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ cappedFractFloor r θ b ∧ cappedFractFloor r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem floor_eq_mul_add_digit_of_no_carry {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + cappedFractFloor r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [floor_mul_add_eq_floor_fract, cappedFractFloor, min_eq_left (by omega)]
theorem floor_eq_mul_add_digit_zero_shift {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + cappedFractFloor r 0 b :=
  floor_eq_mul_add_digit_of_no_carry (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem exists_grid_point_of_digit_lt {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : cappedFractFloor r θ b < cappedFractFloor r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < cappedFractFloor r θ b' := by unfold cappedFractFloor at h ⊢; omega
  have h₂ : cappedFractFloor r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(cappedFractFloor r θ b' - θ) / r, ?_, ?_, cappedFractFloor r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem fract_sub_le_of_digit_le {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : cappedFractFloor r θ b' ≤ cappedFractFloor r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ cappedFractFloor r θ b' := by
    rw [cappedFractFloor, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace GaussianRayAgreement
variable {e : LocalModels.CellDecomposition M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : GaussianRayAgreement e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem mem_boundary_of_fract_close (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.le_ack_five_factorial_add Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem digit_order_refines_off_boundary (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (hThetaCondition : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, exists_bounded_coeffs_det_ne_zero (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.le_ack_five_factorial_add Γ₀ δ, ∀ l, C.m l = C.m k →
      cappedFractFloor r' (θ' (C.m l)) (N * C.a l) ≤ cappedFractFloor r' (θ' (C.m k)) (N * C.a k) →
      cappedFractFloor r (θ (C.m l)) (N * C.a l) ≤ cappedFractFloor r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, hWitness⟩ := exists_grid_point_of_digit_lt hr lt
  refine C.mem_boundary_of_fract_close hN (le_trans (by positivity) hδ) h₁ (by linarith [fract_sub_le_of_digit_le hr' (hThetaCondition _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← hWitness]; field_simp; ring
theorem floor_eq_mul_add_digit_off_boundary (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : exists_bounded_coeffs_det_ne_zero N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.le_ack_five_factorial_add Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + cappedFractFloor r θ (N * C.a k) := by
  refine floor_eq_mul_add_digit_of_no_carry (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.mem_boundary_of_fract_close hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem abs_floor_prime_pow_mul_le (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := prime_pow_real_pos p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.coeff_mem4 k).1, (C.coeff_mem4 k).2]
theorem represents_prime_pow_digit_expansion (h₁ : Filtration2.CancelsOnSteps e.z e.z' α) (h₂ : Filtration2.CancelsOnSteps e.z e.z' α') (f i : ℕ)
    (hΓ : exists_bounded_coeffs_det_ne_zero (p ^ (f + i)) 0 ⊆ Γ) : C.DegreeCompatible (primePowerCell p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + cappedFractFloor (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.represents_shifted_floor h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← floor_eq_mul_add_digit_zero_shift (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end GaussianRayAgreement
theorem eventually_two_div_prime_pow_le (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem prime_pow_grid_subset (p f i : ℕ) : exists_bounded_coeffs_det_ne_zero (p ^ f) 0 ⊆ exists_bounded_coeffs_det_ne_zero (p ^ (f + i)) 0 := by
  rintro t ⟨v, hWitness⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← hWitness]; ring
end AuxiliaryTheory.PrimeCoordinates.FiltrationSplitting
