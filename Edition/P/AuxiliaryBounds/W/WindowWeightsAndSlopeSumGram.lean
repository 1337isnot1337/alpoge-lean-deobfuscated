/- Reading edition
Studies the integral inner product of window weights and the resulting sums of graded
points, proving additivity, nonnegativity, and Gram and distance identities scaled by 8m +
5.
-/

module
public import P.AuxiliaryBounds.S.ShiftedTriplesInWittGeometry
public import P.AuxiliaryBounds.W.WittDigitSystemAdmissibility
public import P.AuxiliaryBounds.C.CATZeroProjectiveLimitBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.TensorConstruction
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime]

section NumericalBounds2
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem log_inner_comm (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  simp only [weightInner, mul_comm]

theorem log_inner_zero_right (γ : ℝ → ℝ≥0) : weightInner p γ 0 = 0 := by
  simp [weightInner]

theorem log_inner_sum_right {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : SupportedWeight p γ)
    (hf : ∀ i ∈ s, SupportedWeight p (f i)) : weightInner p γ (∑ i ∈ s, f i) = ∑ i ∈ s, weightInner p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_inner_zero_right]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weightInner_add_right hf.1.1 (SupportedWeight.sum2 hf.2).1 hγ.1, ih hf.2]

abbrev windowBand (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • windowWeight η l

omit [Fact p.Prime] in
theorem half_le_lo (h : PrimeCoordinates.WindowBounds p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.one_le_l, h.hComponent9]

theorem log_inner_scheme_tensor_self (h : PrimeCoordinates.WindowBounds p η l) :
    weightInner p (windowBand η l) (windowBand η l) = lo η l ^ 2 * logWindowWidth η := by
  have hLoNonneg : 0 ≤ lo η l := le_trans (by linarith [h.one_le_l]) (half_le_lo h)
  have e : ∀ μ, (windowBand η l μ : ℝ) * windowBand η l μ = lo η l ^ 2 * (windowWeight η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, hμ, Real.coe_toNNReal _ hLoNonneg, sq]
  simp only [weightInner, e, MeasureTheory.integral_const_mul, h.integral_window_indicator.1]

theorem log_inner_scheme_tensor_eq_zero_of_hi_le_lo {l' : ℝ} (h : hi2 η l ≤ lo η l') : weightInner p (windowBand η l) (windowBand η l') = 0 := by
  have e : ∀ μ, (windowBand η l μ : ℝ) * windowBand η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ joinShiftedUnit η l
    · have : μ ∉ joinShiftedUnit η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [windowWeight, this]
    · simp [windowWeight, hμ]
  unfold weightInner
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem log_inner_sum_scheme_tensor_self {Λ : Finset ℝ} (h : ExpansionData2.SeparatedOrthogonalWindows p η Λ) (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleInterval p) :
    weightInner p (∑ l ∈ Λ, windowBand η l) (∑ l ∈ Λ, windowBand η l) =
      ∑ l ∈ Λ, weightInner p (windowBand η l) (windowBand η l) := by
  have pf : ∀ l ∈ Λ, SupportedWeight p (windowBand η l) := fun l hl => (supportedWeight_window (hI l hl)).smul _
  rw [log_inner_sum_right (SupportedWeight.sum2 pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [log_inner_comm, log_inner_sum_right (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [log_inner_comm]
    exact log_inner_scheme_tensor_eq_zero_of_hi_le_lo (h.hDisjoint7 l' hl' l hl lt)
  · exact log_inner_scheme_tensor_eq_zero_of_hi_le_lo (h.hDisjoint7 l hl l' hl' lt)

theorem scheme_tensor_le_of_window_subset {U : Set ℝ} (h : joinShiftedUnit η l ⊆ U) : windowBand η l ≤ indicatorWeight U := by
  intro μ
  by_cases hμ : μ ∈ joinShiftedUnit η l
  · simp [windowWeight, indicatorWeight, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowWeight, hμ]

theorem dyadic_error_bounds_of_eta_le_sq (h : PrimeCoordinates.WindowBounds p η l) {t : ℝ} (ht : 0 < t) (hOneLe41 : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * logWindowWidth η) ≤ 4 * t * weightInner p (windowBand η l) (windowBand η l) ∧
      2 * (η * l) ^ 2 * logWindowWidth η ≤ 8 * t * weightInner p (windowBand η l) (windowBand η l) := by
  rw [log_inner_scheme_tensor_self h]
  have hEtaPos := h.hEtaPos
  have hComponent9 := h.hComponent9
  have hCoeffAbsSum := h.one_le_l
  have hw : 2 * η / 3 ≤ logWindowWidth η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold logWindowWidth
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have hEtaMulLe : η * η ≤ t ^ 2 * η := mul_le_mul_of_nonneg_right hη hEtaPos.le
  have hDyadicScaleNonneg : 0 ≤ logWindowWidth η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * logWindowWidth η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * logWindowWidth η) * (2 * L ^ 2) * (2 * logWindowWidth η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * logWindowWidth η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this hDyadicScaleNonneg]
end NumericalBounds2

variable {W : ResidueClosureModel p} {D : WeightedSupportData W} [W.IsDense] (S : Scheme2 D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem box_interchange_of_flat_subcone {ℒ : Set W.M.F} (h : FlatSubcone ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.box_assoc2 ha hb (h.box _ hc _ hd), ← h.box_assoc2 hb hc hd, box_comm b c, h.box_assoc2 hc hb hd,
    ← h.box_assoc2 ha hc (h.box _ hb _ hd)]

theorem exists_renaming_transport {A B : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 A B)) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧
    (∀ {γ j}, SupportedWeight p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, SupportedWeight p γ → SupportedWeight p γ' → j ≤ n → j' ≤ n →
      pairing2 (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : Uniform2 fun ω α => ![A, B] α ω := by
    convert hE.comp (uniform_fibers_equiv (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, trace_zero_on_real_span⟩ := S.exists_flat_subcone_orthogonal_cones two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    trace_zero_on_real_span 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem box_levels_add_weight (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨hFiltered, hPairRight, -⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := exists_renaming_transport S hE
  rw [S.level_add hγ hγ' hj hFiltered, S.level_add hγ hγ' hj' hPairRight]
  exact box_interchange_of_flat_subcone flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem gram_level_nonneg_of_finite_coord_fixed (hγ : SupportedWeight p γ) {j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
    {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) : 0 ≤ pairing2 u (S.G γ n j E) := by
  rw [inner_comm]
  exact gram_nonneg_of_le_self (S.equivariant_polar_family_level hγ hj) (S.level_mono_weight_and_index hγ hγ le_rfl le_rfl hj) hE hu

variable {m : ℕ} {X Y : SampleDomain → ZMod (p ^ (m + 1))}

abbrev weightedProjectiveFamily (γ : ℝ → ℝ≥0) (X Y : SampleDomain → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  threePointSumConfig (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev levelContribution (γ : ℝ → ℝ≥0) (X Y : SampleDomain → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  threePointBoxConfig (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev gradedFiniteSlopeSum (γ : ℝ → ℝ≥0) (X Y : SampleDomain → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  shearedSum (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : Uniform2 (pair2 X Y))
include hE

omit [W.IsDense] in
private theorem nondegenerate_add_mul (c : ℕ) :
    Uniform2 (pair2 (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using ExpansionData2.nondegenerate_update_unimodular hE 1 c

omit [W.IsDense] in
theorem nondegenerate_pair_add_left : Uniform2 (pair2 (fun ω => X ω + Y ω) Y) := by
  simpa using nondegenerate_add_mul hE 1

theorem weighted_projective_family_add (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') (v) :
    weightedProjectiveFamily S (γ + γ') X Y v = weightedProjectiveFamily S γ X Y v ⊞₂ weightedProjectiveFamily S γ' X Y v := by
  obtain ⟨hNondegX, hNondegY, -⟩ := nondegenerate_pair_iff.1 hE
  simp only [weightedProjectiveFamily, threePointSumConfig]
  rw [box_levels_add_weight S hγ hγ' le_rfl m.le_succ (nondegenerate_pair_add_left hE), S.level_add hγ hγ' le_rfl hNondegX,
    S.level_add hγ hγ' le_rfl hNondegY, three_point_fun_box]

theorem level_contribution_add (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') (v) :
    levelContribution S (γ + γ') X Y v = levelContribution S γ X Y v ⊞₂ levelContribution S γ' X Y v := by
  obtain ⟨-, hNondegY, -⟩ := nondegenerate_pair_iff.1 hE
  simp only [levelContribution, threePointBoxConfig]
  rw [box_levels_add_weight S hγ hγ' le_rfl m.le_succ hE,
    S.level_add hγ hγ' le_rfl (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left hE)).1, S.level_add hγ hγ' le_rfl hNondegY, three_point_fun_box]

omit [W.IsDense] in
theorem projective_families_property_of_box {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, Uniform2 E → determinedBy E (pair2 X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (weightedProjectiveFamily S γ X Y v) ∧ P (levelContribution S γ X Y v) := by
  obtain ⟨hNondegX, hNondegY, -⟩ := nondegenerate_pair_iff.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y hNondegY fun _ _ e => congrArg Prod.snd e
  have tX := top X hNondegX fun _ _ e => congrArg Prod.fst e
  have hTopSnd := top Y hNondegY fun _ _ e => congrArg Prod.snd e
  have hTopPair := top _ (nondegenerate_pair_iff.1 (nondegenerate_pair_add_left hE)).1 fun _ _ e => by
    simp only [pair2, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨three_point_fun_property tX (box _ _ hTopPair low) hTopSnd v, three_point_fun_property (box _ _ tX low) hTopPair hTopSnd v⟩

theorem projective_families_fixed_by_pair (hγ : SupportedWeight p γ) (v) :
    Invariant2 (pair2 X Y) (weightedProjectiveFamily S γ X Y v) ∧ Invariant2 (pair2 X Y) (levelContribution S γ X Y v) :=
  projective_families_property_of_box S hE (P := fun x => Invariant2 (pair2 X Y) x) (fun _ _ hx hy => (stabilizer_fixed_closed_subcone _).1.box _ hx _ hy)
    (fun _ hj _ hRenamed f => ((S.equivariant_polar_family_level hγ hj).eqv.perm_apply_eq_of_fixes_torsion hRenamed).mono f) v

theorem gram_projective_families_nonneg (hγ : SupportedWeight p γ) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) (v) :
    0 ≤ pairing2 u (weightedProjectiveFamily S γ X Y v) ∧ 0 ≤ pairing2 u (levelContribution S γ X Y v) :=
  projective_families_property_of_box S hE (P := fun x => 0 ≤ pairing2 u x)
    (fun _ _ hx hy => (inner_nonneg_closed_subcone u).1.box _ hx _ hy)
    (fun _ hj _ hRenamed _ => gram_level_nonneg_of_finite_coord_fixed S hγ hj hRenamed hu) v

theorem norm_projective_limits_sq_le_gram_of_le (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') (le : γ ≤ γ') :
    norm2 (projectiveLimit p (threePoints p) (weightedProjectiveFamily S γ X Y)) ^ 2 ≤
      pairing2 (projectiveLimit p (threePoints p) (weightedProjectiveFamily S γ X Y)) (projectiveLimit p (threePoints p) (weightedProjectiveFamily S γ' X Y)) ∧
    norm2 (projectiveLimit p (threePoints p) (levelContribution S γ X Y)) ^ 2 ≤
      pairing2 (projectiveLimit p (threePoints p) (levelContribution S γ X Y)) (projectiveLimit p (threePoints p) (levelContribution S γ' X Y)) := by
  have hd := hγ'.sub2 hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨norm_projective_limit_sq_le_gram_of_box p (r := weightedProjectiveFamily S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    norm_projective_limit_sq_le_gram_of_box p (r := levelContribution S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← weighted_projective_family_add S hE hγ hd, sum]
  · rw [inner_comm]
    exact (gram_projective_families_nonneg S hE hd ((fixed_by_stabilizer_support_fiber_limit (fun v _ => (projective_families_fixed_by_pair S hE hγ v).1) s).fixed_by_finite_coord_stabilizer hE.1) v).1
  · rw [← level_contribution_add S hE hγ hd, sum]
  · rw [inner_comm]
    exact (gram_projective_families_nonneg S hE hd ((fixed_by_stabilizer_support_fiber_limit (fun v _ => (projective_families_fixed_by_pair S hE hγ v).2) s).fixed_by_finite_coord_stabilizer hE.1) v).2

private theorem slope_sum_expand (hγ : SupportedWeight p γ) (s : ZMod p) :
    gradedFiniteSlopeSum S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.tagged_slot_index_pow_mul (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [gradedFiniteSlopeSum, shearedSum]
  rw [← sh]

theorem gram_weighted_slope_sum (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') (s : ZMod p) :
    pairing2 (gradedFiniteSlopeSum S γ X Y s) (gradedFiniteSlopeSum S γ' X Y s) = (8 * m + 5) * weightInner p γ γ' := by
  obtain ⟨hFiltered, hNondegY, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_add_mul hE s.val)
  obtain ⟨ℒ, flat, mem, trace_zero_on_real_span⟩ := exists_renaming_transport S (nondegenerate_add_mul hE s.val)
  have hFourPoints : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      pairing2 (x ⊞₂ y) (z ⊞₂ w) = pairing2 x z + pairing2 x w + pairing2 y z + pairing2 y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), inner_comm _ z, inner_comm _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, inner_comm z, inner_comm z, inner_comm w, inner_comm w]
    ring
  obtain ⟨hMemLeft5, hMemUpper⟩ := mem hγ le_rfl
  obtain ⟨-, hMemSucc⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [slope_sum_expand S hE hγ, slope_sum_expand S hE hγ', hFourPoints (flat.box _ hMemLeft5 _ hMemUpper) (flat.box _ hMemLeft5 _ hMemSucc)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), hFourPoints hMemLeft5 hMemUpper ma' mb', hFourPoints hMemLeft5 hMemUpper ma' mc',
    hFourPoints hMemLeft5 hMemSucc ma' mb', hFourPoints hMemLeft5 hMemSucc ma' mc', inner_comm (S.G γ _ _ Y), inner_comm (S.G γ _ m Y),
    trace_zero_on_real_span hγ hγ' le_rfl le_rfl, trace_zero_on_real_span hγ hγ' le_rfl m.le_succ, trace_zero_on_real_span hγ' hγ le_rfl le_rfl,
    trace_zero_on_real_span hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (hRenamed : Uniform2 E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' hRenamed
  simp only [Scheme2.G, g le_rfl le_rfl hFiltered, g le_rfl le_rfl hNondegY, g le_rfl m.le_succ hNondegY,
    g m.le_succ le_rfl hNondegY, g m.le_succ m.le_succ hNondegY, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem norm_weighted_slope_sum_sq (hγ : SupportedWeight p γ) (s : ZMod p) : norm2 (gradedFiniteSlopeSum S γ X Y s) ^ 2 = (8 * m + 5) * weightInner p γ γ := by
  rw [← inner_self, gram_weighted_slope_sum S hE hγ hγ s]

theorem dist_weighted_slope_sum_sq (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') (s : ZMod p) :
    dist (gradedFiniteSlopeSum S γ X Y s) (gradedFiniteSlopeSum S γ' X Y s) ^ 2 = (8 * m + 5) * weightDistSq p γ γ' := by
  have e := gram_weighted_slope_sum S hE hγ hγ' s
  have n1 := norm_weighted_slope_sum_sq S hE hγ s
  have hAtS := norm_weighted_slope_sum_sq S hE hγ' s
  rw [pairing2] at e
  rw [weightDistSq_eq_inner hγ.1 hγ'.1]
  linarith

theorem weighted_slope_sum_add (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') (s : ZMod p) :
    gradedFiniteSlopeSum S (γ + γ') X Y s = gradedFiniteSlopeSum S γ X Y s ⊞₂ gradedFiniteSlopeSum S γ' X Y s := by
  obtain ⟨hFiltered, hNondegY, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_add_mul hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := exists_renaming_transport S (nondegenerate_add_mul hE s.val)
  obtain ⟨hMemLeft5, hMemUpper⟩ := mem hγ le_rfl
  obtain ⟨-, hMemSucc⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [slope_sum_expand S hE (hγ.add hγ'), slope_sum_expand S hE hγ, slope_sum_expand S hE hγ', S.level_add hγ hγ' le_rfl hFiltered,
    S.level_add hγ hγ' le_rfl hNondegY, S.level_add (n := m + 1) hγ hγ' m.le_succ hNondegY,
    box_interchange_of_flat_subcone flat hMemLeft5 ma' hMemUpper mb', box_interchange_of_flat_subcone flat hMemLeft5 ma' hMemSucc mc']
  exact box_interchange_of_flat_subcone flat (flat.box _ hMemLeft5 _ hMemUpper) (flat.box _ ma' _ mb') (flat.box _ hMemLeft5 _ hMemSucc)
    (flat.box _ ma' _ mc')

theorem sum_gram_le_gram_weighted_slope_sum {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, SupportedWeight p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, pairing2 u (gradedFiniteSlopeSum S (f i) X Y s) ≤ pairing2 u (gradedFiniteSlopeSum S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := norm_weighted_slope_sum_sq S hE SupportedWeight.topPath s
    rw [log_inner_zero_right, mul_zero, sq_eq_zero_iff, norm2, dist_eq_zero] at this
    simp [this, pairing2, norm2]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weighted_slope_sum_add S hE hf.1 (SupportedWeight.sum2 hf.2)]
    linarith [ih hf.2, inner_box_left_of_compatible u (gradedFiniteSlopeSum S (f a) X Y s) (gradedFiniteSlopeSum S (∑ i ∈ t, f i) X Y s)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.TensorConstruction
