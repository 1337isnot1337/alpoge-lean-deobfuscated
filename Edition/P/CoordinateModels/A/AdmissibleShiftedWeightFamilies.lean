/- Reading edition
Shows that a joint box law survives shifting by admissible integer families. Combines
these shifts with weighted sums of Witt-geometry points to prove additivity, vanishing and
valuation invariance.
-/

module

public import P.Auxiliary.H.HeightModelLevelPointEstimates
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraintsPart2
import P.CoordinateModels.P.PartialShearsAndLogSquaredScales

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm PairedCoordinateShears2

def branchGrowthSequence (R : GrowthScale) (τ : Fin 7 → ℝ≥0) : IsPlaneNorm R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.slot * R.J i
  | (_, true) => R.logSquaredScale

variable {R : GrowthScale} {τ : Fin 7 → ℝ≥0} {Z : IsPlaneNorm R.n → IntegerProcess} {y : CoordinateFamily IntegerSequence}

private theorem weight_scale_bounds_and_budget (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : IsPlaneNorm R.n) :
    R.AdmissibleLogWidth (branchGrowthSequence R τ α) ∧ R.budget (branchGrowthSequence R τ α) = representativeOrZero (fun β => τ β.slot) 0 α := by
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨h1, h2⟩ :=
      mul_scale_admissible_budget (R := R) (t := τ β.slot) (mod_cast (hτ β.slot).1) (mod_cast (hτ β.slot).2)
    exact ⟨h1, by simpa [branchGrowthSequence, representativeOrZero] using h2⟩
  · exact ⟨log_squared_admissible_budget_zero.1, by simpa [branchGrowthSequence, representativeOrZero] using (log_squared_admissible_budget_zero (R := R)).2⟩

private theorem jointLaw_component {σ : Type} [Fintype σ] {V : σ → IntegerProcess} {z : σ → ℕ → ℝ} (h : R.JointBoxLaw V z)
    (α : σ) : R.BoxLaw (V α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩

theorem exists_joint_box_law (R : GrowthScale) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) :
    ∃ Z, R.JointBoxLaw Z (branchGrowthSequence R τ) :=
  let ⟨V, hV, _⟩ :=
    GrowthScale.exists_independent_box_extension (Z := fun e : Empty => e.elim) (·.elim) (weight_scale_bounds_and_budget hτ · |>.1)
  ⟨V, hV⟩

theorem int_family_admissible (hτ : ∀ l, 0 < τ l) (y : CoordinateFamily ℤ) : IsAdmissibleExtension R τ fun l => (y l : IntegerSequence) := fun l =>
  ⟨GrowthScale.exponential_bound_const (y l), by
    simpa [GrowthScale.budget, GrowthScale.ultralimit_eq_of_tendsto (tendsto_const_log_size_div_scale (y l))] using hτ l⟩

theorem zero_admissible2 (hτ : ∀ l, 0 < τ l) : IsAdmissibleExtension R τ 0 := by
  convert int_family_admissible (R := R) hτ 0 using 1

private theorem joint_box_law_single_shear (hy : IsAdmissibleExtension R τ y) {V : IsPlaneNorm R.n → IntegerProcess} (h : R.JointBoxLaw V (branchGrowthSequence R τ))
    (β : SignedDigitExpansion R.n) : R.JointBoxLaw (TransvectionCancel.shearMatrix (β, false) (β, true) (y β.slot) V) (branchGrowthSequence R τ) :=
  TransvectionCancel.nondeg_transvect h (by simp) <| by
    simpa [branchGrowthSequence] using eventually_scaled_size_le_exp (tendsto_log_size_div_scale (hy β.slot).1) (hy β.slot).2

theorem joint_box_law_shear (h : R.JointBoxLaw Z (branchGrowthSequence R τ)) (hy : IsAdmissibleExtension R τ y) : R.JointBoxLaw (survives y Z) (branchGrowthSequence R τ) :=
  shear_induction (P := fun V => R.JointBoxLaw V (branchGrowthSequence R τ)) h fun _ β hV => joint_box_law_single_shear hy hV β

private theorem heightModel_of_shifted_admissible (h : R.JointBoxLaw Z (branchGrowthSequence R τ)) (hy : IsAdmissibleExtension R τ y) : HeightModel.StructuralData R (survives y Z) :=
  .of_joint_box_law (joint_box_law_shear h hy)

theorem prime_power_approx_shear {E} (h : R.PrimePowerApproximation Z E) :
    R.PrimePowerApproximation (survives y Z) fun p => survives (upper_companion p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  convert ModularEquidistribution.tags_map_surjective h (fun p => shearAddHom (upper_companion p.1 ((p.2 : ℕ) ^ R.n) y))
    (.of_forall fun p => shear_add_hom_surjective _) (fun p ω => ?_) using 1 <;>
    [funext p ⟨β, b⟩ ω; funext ⟨β, b⟩] <;> cases b <;> simp [survives, shearAddHom, upper_companion]

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)

def weightedWittPoint (Z : IsPlaneNorm R.n → IntegerProcess) (y : CoordinateFamily IntegerSequence) (s t : SignedDigitExpansion R.n → ℝ≥0) : W.X := W.K (survives y Z) (wt s t)

def wittFiltration (τ : Fin 7 → ℝ≥0) (Z : IsPlaneNorm R.n → IntegerProcess) (y : CoordinateFamily IntegerSequence) : W.X := weightedWittPoint W Z y (fun β => τ β.slot) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.JointBoxLaw Z (branchGrowthSequence R τ))
  (hy : IsAdmissibleExtension R τ y)
include hn hτ h

section
include hy

theorem weighted_point_add (s s' t t' : SignedDigitExpansion R.n → ℝ≥0) :
    weightedWittPoint W Z y (s + s') (t + t') = weightedWittPoint W Z y s t ⊞ weightedWittPoint W Z y s' t' := by
  simp only [weightedWittPoint, wt_add, W.toHeightModel.combination_add (heightModel_of_shifted_admissible h hy)]

theorem weighted_point_smul (ξ : ℝ≥0) (s t : SignedDigitExpansion R.n → ℝ≥0) :
    weightedWittPoint W Z y (ξ • s) (ξ • t) = ξ • weightedWittPoint W Z y s t := by
  simp only [weightedWittPoint, wt_smul, W.toHeightModel.combination_smul (heightModel_of_shifted_admissible h hy)]

theorem weighted_point_eq_zero_iff {s t : SignedDigitExpansion R.n → ℝ≥0} : weightedWittPoint W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun e => (wt_eq_zero_iff hn).1 (eq_zero_of_K_eq_zero _ (heightModel_of_shifted_admissible h hy) e), ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [weightedWittPoint, (wt_eq_zero_iff hn).2 ⟨rfl, rfl⟩, W.toHeightModel.combination_zero (heightModel_of_shifted_admissible h hy)]

theorem weighted_point_eq_zero_family {s t : SignedDigitExpansion R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.slot = 0) :
    weightedWittPoint W Z y s t = weightedWittPoint W Z 0 s t := by
  simp only [weightedWittPoint, zero_shear_eq_self]
  refine (shear_induction (P := fun V => R.JointBoxLaw V (branchGrowthSequence R τ) ∧ W.K V (wt s t) = W.K Z (wt s t))
    ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hK⟩
  refine ⟨joint_box_law_single_shear hy hV β, hK ▸ ?_⟩
  rcases hst β with hle | h0
  · have hF := HeightModel.StructuralData.of_joint_box_law hV
    have hUpdateValue := jointLaw_component (joint_box_law_single_shear hy hV β) (β, false)
    simp only [TransvectionCancel.shearMatrix, Function.update_self] at hUpdateValue
    simpa [TransvectionCancel.shearMatrix] using W.toHeightModel.combination_update_elementary V (β, false) (β, true) 1 (y β.slot) (wt s t)
      (by simp) hF.1 hF.2 (GrowthScale.exponential_bound_const 1) (hy β.slot).1 (.of_forall fun _ => one_ne_zero)
      ⟨_, by simpa using hUpdateValue⟩ fun l => Finset.sum_le_sum fun j _ => by
        simp only [wt]
        split_ifs <;> simp_all
  · simp [TransvectionCancel.shearMatrix, h0]

theorem degree_eq_gram_witt_filtration (s t : SignedDigitExpansion R.n → ℝ≥0) : W.D (weightedWittPoint W Z y s t) = pairing2 (weightedWittPoint W Z y s t) (wittFiltration W τ Z y) := by
  simp only [wittFiltration, weightedWittPoint, wt_eq_block_level_weights hn]
  exact W.degree_eq_gram_blockLevelWeights hn (joint_box_law_shear h hy) _ (fun α => (weight_scale_bounds_and_budget hτ α).2.symm) fun α j hj => by
    simp [blockLevelWeights, levelWeight, hj.ne']

theorem gram_opposite_weights_eq_zero (s t : SignedDigitExpansion R.n → ℝ≥0) : pairing2 (weightedWittPoint W Z y s 0) (weightedWittPoint W Z y 0 t) = 0 := by
  rw [weightedWittPoint, weightedWittPoint, W.toHeightModel.gram_combination_eq_sum (heightModel_of_shifted_admissible h hy)]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero ?_
  cases b <;> simp [wt]

theorem witt_filtration_top {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (hd : 𝔭.depth R = 1) : W.toHeightModel.Top 𝔭 (wittFiltration W τ Z y) := by
  have hF := heightModel_of_shifted_admissible h hy
  let e : SignedDigitExpansion R.n ↪ IsPlaneNorm R.n := ⟨fun β => (β, false), fun _ _ h => (Prod.mk.inj h).1⟩
  have he : ∀ β, e β = (β, false) := fun _ => rfl
  rw [wittFiltration, weightedWittPoint, W.toHeightModel.combination_comp_embedding (survives y Z) e _ hF.1 hF.2]
  · convert W.top_of_blockLevelWeights hn hWithinBounds3 hd ((joint_box_law_shear h hy).comp e) (fun β => ord2 hn β) fun β =>
      ⟨(hτ β.slot).1, by simpa [he, representativeOrZero] using ((weight_scale_bounds_and_budget hτ (β, false)).2).symm⟩ using 2
    funext ⟨β, j⟩
    simp only [he, wt, blockLevelWeights, levelWeight, ord2, Fin.ext_iff]
    split_ifs <;> simp_all
  · rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]

omit hτ in
theorem weighted_points_pairing_box_lower {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (s s' t t' : SignedDigitExpansion R.n → ℝ≥0) :
    W.toHeightModel.PairingBoxLowerBound 𝔭 (weightedWittPoint W Z y s t) (weightedWittPoint W Z y s' t') :=
  W.toHeightModel.ray_compatible_of_defect_vanishes hWithinBounds3 (heightModel_of_shifted_admissible h hy)
    (W.flat_univ_of_depth_pos hn hWithinBounds3 hd _ _ (joint_box_law_shear h hy) fun _ => trivial) _ _

theorem finite_valuation_slot_six_eq_zero_family {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R)
    (h2 : 2 * (Place2.fin u).depth R < τ 6) (e : y 6 = constantLift u) {s : SignedDigitExpansion R.n → ℝ≥0}
    (hs : ∀ β, s β = if SignedDigitExpansion.slot β = 6 then 1 else 0) :
    W.ν (.fin u) (weightedWittPoint W Z y s 0) = W.ν (.fin u) (weightedWittPoint W Z 0 s 0) := by
  have e1 : survives y Z (none, false) = Z (none, false) + constantLift u • Z (none, true) := by
    rw [← e]
    rfl
  simp only [weightedWittPoint, zero_shear_eq_self, wt_of_slot_six_indicator hn hs]
  rw [W.toHeightModel.combination_single_block (heightModel_of_shifted_admissible h hy), W.toHeightModel.combination_single_block (.of_joint_box_law h), e1]
  exact W.nu_fin_levelPoint_add_eq hu hd (o := ord2 hn none) rfl (jointLaw_component h _)
    (by rw [(weight_scale_bounds_and_budget hτ _).2]; exact h2) (h.1 (none, true))
    (by simpa using pair_smul_independence_error h (α := (none, false)) (γ := (none, true)) (by simp) 1)
    (by simpa using small_const_smul_of_log_squared_box (jointLaw_component h (none, true)) 1)

end

theorem inf_valuation_int_family_eq_zero (hs : W.toHeightModel.InfiniteDepthScaling) {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R)
    (hd : (Place2.inf u).depth R = 1) (y : CoordinateFamily ℤ) :
    W.ν (.inf u) (wittFiltration W τ Z fun l => (y l : IntegerSequence)) = W.ν (.inf u) (wittFiltration W τ Z 0) := by
  have hA := int_family_admissible (R := R) (fun l => (hτ l).1) y
  simp only [wittFiltration, weightedWittPoint, zero_shear_eq_self]
  set w := wt (fun β : SignedDigitExpansion R.n => τ β.slot) 0
  refine (shear_induction (P := fun V => R.JointBoxLaw V (branchGrowthSequence R τ) ∧
    W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w)) ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hν⟩
  refine ⟨joint_box_law_single_shear hA hV β, hν ▸ ?_⟩
  have hloc : ∀ i, Loc ((((y β.slot : ℤ) : IntegerSequence) • V (β, true)) i) := fun i => by
    obtain ⟨I, hI⟩ := hV.1 (β, true) i
    exact ⟨I, fun ω ω' hω => by simp only [smul_process_apply, hI hω]⟩
  have hTauAux := W.nu_inf_levelPoint_add_eq hn hs hu hd (ord2 hn β) (jointLaw_component hV _) (t := τ β.slot) (hτ β.slot).1
    (by rw [(weight_scale_bounds_and_budget hτ _).2]; exact le_rfl) hloc
    (pair_smul_independence_error hV (α := (β, false)) (γ := (β, true)) (by simp) _)
    (small_const_smul_of_log_squared_box (jointLaw_component hV (β, true)) (y β.slot))
  have hTowAux := W.toHeightModel.dist_proj_update_sq_le hu (W.flat_univ_of_depth_pos hn hu (by rw [hd]; exact one_pos))
    (fun _ => trivial) (β, false) hV (joint_box_law_single_shear hA hV β) w
    (fun j => wt_apply_false hn _ _ β j) (le_of_eq (by rw [hTauAux, dist_self]))
  simp at hTowAux
  exact hTowAux.symm

end AuxiliaryTheory.CoordinateModels
