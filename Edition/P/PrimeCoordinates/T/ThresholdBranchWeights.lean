/- Reading edition
Count the distinct residues 0, 2 and 3 modulo p to set the branch threshold.
Under the window bounds the residues are distinct, so the threshold splits into
an upper and a doubled lower part.
-/

module

public import P.PrimeCoordinates.W.WeightedDigitSumLinearity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ}

theorem small_nat_cast_ne (h : WindowParams p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.seven_le_p), ZMod.val_cast_of_lt (hb.trans_le h.seven_le_p)] at this
  exact hab this
theorem card_zeroTwoThree (h : WindowParams p η l) : (zeroTwoThreePoints p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast small_nat_cast_ne h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast small_nat_cast_ne h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast small_nat_cast_ne h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [zeroTwoThreePoints, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem six_not_mem_zeroTwoThree (h : WindowParams p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ zeroTwoThreePoints p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast small_nat_cast_ne h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast small_nat_cast_ne h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast small_nat_cast_ne h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [zeroTwoThreePoints, h₁, h₂, h₃]
theorem four_ne_zero2 (h : WindowParams p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast small_nat_cast_ne h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem linear_independent_basis_pair {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : CoordSpace p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def branchWeightThreshold (p : ℕ) (l : ℝ) : ℝ≥0 := ((zeroTwoThreePoints p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem coe_doubleLowerThreshold (h : WindowParams p η l) : (doubleLowerThreshold η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_lt_quarter]))
omit [Fact p.Prime] in
theorem coe_upperThreshold (h : WindowParams p η l) : (upperThreshold η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.two_le_l]) (by linarith [h.eta_pos]))
theorem threePointTotalThreshold_eq_upper_add_lower (h : WindowParams p η l) : branchWeightThreshold p l = upperThreshold η l + doubleLowerThreshold η l := by
  refine NNReal.eq ?_
  rw [branchWeightThreshold, card_zeroTwoThree h, NNReal.coe_add, coe_doubleLowerThreshold h, coe_upperThreshold h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.two_le_l])]
  push_cast
  ring

structure BranchWeights (p : ℕ) [Fact p.Prime] (η l : ℝ) (leftWeight2 rightWeight3 : ℝ → ℝ≥0) : Prop where
  hp : isAdmissibleWeight p leftWeight2
  hm : isAdmissibleWeight p rightWeight3
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, rightWeight3 μ ≤ doubleLowerThreshold η l ∧ leftWeight2 μ - doubleLowerThreshold η l = tentWeight η l μ
  fibreInterp_pencilLine_six : ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (B : TransportedFamily p M) (d d' : CoordSpace p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      fibreInterp p (zeroTwoThreePoints p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (pencilLine p d d' v)) (6 : ZMod p) =
        B.F (S.indicator leftWeight2) (pencilLine p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator rightWeight3) (pencilLine p d d' (2 : ZMod p))
theorem exists_branchWeights (h : WindowParams p η l) : ∃ leftWeight2 rightWeight3, BranchWeights p η l leftWeight2 rightWeight3 :=
  let ⟨leftWeight2, rightWeight3, hp, hm, val, hFibreInterp⟩ := exists_three_point_weight_split h
  ⟨leftWeight2, rightWeight3, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, hFibreInterp⟩

theorem indicator_mul_window (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ scaleWindow η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ scaleWindow η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ scaleWindow η l <;> simp [windowIndicator, h₁, h₂]

variable {leftWeight2 rightWeight3 : ℝ → ℝ≥0} {S : Set ℝ}
theorem BranchWeights.transitionWeights_sub_lower (hb : BranchWeights p η l leftWeight2 rightWeight3) (h : WindowParams p η l) (hA : scaleWindow η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    transitionWeights η l j (branchWeightThreshold p l) (S.indicator leftWeight2) i μ - doubleLowerThreshold η l = transitionWeights η l j (upperThreshold η l) (tentWeight η l) i μ ∧
      transitionWeights η l j (branchWeightThreshold p l) (S.indicator rightWeight3) i μ - doubleLowerThreshold η l = transitionWeights η l j (upperThreshold η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [threePointTotalThreshold_eq_upper_add_lower h]
  by_cases hw : μ ∈ scaleWindow η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [transitionWeights, windowIndicator, ite_apply, hw, hA hw, v₂, v₃]
    · simp [transitionWeights, windowIndicator, ite_apply, hw, lt, lt.ne]
  · have z : tentWeight η l μ = 0 := by simpa [hw] using (h.tentWeight_bound_and_pos_iff μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [transitionWeights, windowIndicator, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem BranchWeights.indicator_tentWeight_mul (hb : BranchWeights p η l leftWeight2 rightWeight3) (h : WindowParams p η l) (hA : scaleWindow η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator leftWeight2 μ * tentWeight η l μ : ℝ) = tentWeight η l μ * tentWeight η l μ + doubleLowerThreshold η l * tentWeight η l μ := by
  rcases (zero_le (a := tentWeight η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : doubleLowerThreshold η l ≤ leftWeight2 μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.tentWeight_bound_and_pos_iff μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : WeightedSupportSystem W)
theorem BranchWeights.fibre_interp_indicator_eq_box_add (hb : BranchWeights p η l leftWeight2 rightWeight3) (hS : MeasurableSet S) {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e')) :
    fibreInterp p (zeroTwoThreePoints p) (fun v => D.weightedSupport (S.indicator fun _ => l.toNNReal) (projectiveForm e e' v)) (6 : ZMod p) =
      D.weightedSupport (S.indicator leftWeight2) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.weightedSupport (S.indicator rightWeight3) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := exists_uniform_indep Unit (nondegenerate_fin_two he).1
  obtain ⟨B, hB, -⟩ := (nondegenerate_fin_two he).exists_representative_of_blocks i.symm
  obtain ⟨B', -, link, -⟩ := D.exists_model_for_coordinate_family (nondegenerate_fin_two he) hB
  have line : ∀ γ, isAdmissibleWeight p γ → ∀ v,
      B'.F γ (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.weightedSupport γ (projectiveForm e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [projectiveForm]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [projectiveForm]
  have := hb.fibreInterp_pencilLine_six _ B' _ _ (linear_independent_basis_pair zero_ne_one) S hS
  simp only [line _ ((isAdmissibleWeight.const _).indicator3 hS), line _ (hb.hp.indicator3 hS), line _ (hb.hm.indicator3 hS)] at this
  simpa [projectiveForm] using this

theorem BranchWeights.pairedWindowLift_box_endpoint_eq (hb : BranchWeights p η l leftWeight2 rightWeight3) (h : WindowParams p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 X Y)) :
    c • pairedWindowLift D η l j X Y ⊞₂ projectiveEndpointSupport D η l j (S.indicator fun _ => l.toNNReal) (zeroTwoThreePoints p) X Y (6 : ZMod p) =
      transitionDigitSum D η l j c (S.indicator leftWeight2) (digitLinearCombo 1 6 X Y) ⊞₂ transitionDigitSum D η l j c (S.indicator rightWeight3) (digitLinearCombo 1 2 X Y) := by
  have hw : MeasurableSet (scaleWindow η l) := measurableSet_Ioo
  have hNondegCombo := nondegenerate_combo_pair one_ne_zero 6 hE
  have e : digitLinearCombo (-4) 1 Y (digitLinearCombo 1 6 X Y) = digitLinearCombo 1 2 X Y := funext fun ω => by
    simp only [digitLinearCombo, Equiv.apply_symm_apply]
    congr 1
    module
  have hNondegNeg := nondegenerate_combo_pair (neg_ne_zero.2 (four_ne_zero2 h)) 1 (nondegenerate_pair_swap hNondegCombo)
  rw [e] at hNondegNeg
  have hPairSwap := nondegenerate_pair_swap hNondegNeg
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 hPairSwap
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, isAdmissibleWeight p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [window_indicator_admissible η l, isAdmissibleWeight.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, isAdmissibleWeight p a → ∀ i, isAdmissibleWeight p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, isAdmissibleWeight.const 0]
  have hEvalEq : ∀ a : ℝ → ℝ≥0, transitionWeights η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowIndicator η l) else 0) + fun i => if i = j then a * windowIndicator η l else 0) := fun a => by
    funext i
    rw [transitionWeights, add_assoc]
    simp [ω]
  have V : pairedWindowLift D η l j X Y = weightedDigitConeSum D (j + 1) ω (digitLinearCombo 1 6 X Y) ⊞₂ weightedDigitConeSum D (j + 1) ω (digitLinearCombo 1 2 X Y) := by
    rw [pairedWindowLift, windowDigitSum, weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) (uniform_pair_iff.1 hE).1,
      weighted_digit_sum_up j.le_succ (fun _ => window_indicator_admissible η l) (uniform_pair_iff.1 hE).2.1,
      ← weighted_digit_sum_combo_eq D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, box_comm, box_comm (weightedDigitConeSum D _ ω (digitLinearCombo 1 6 X Y)),
      ← e, weighted_digit_sum_combo_eq D hω hω (fun _ _ _ => le_rfl) (nondegenerate_pair_swap hNondegCombo) (neg_ne_zero.2 (four_ne_zero2 h)) 1]
  have p₁ := hb.hp.indicator3 (hS.diff hw)
  have p₂ := hb.hm.indicator3 (hS.diff hw)
  have p₃ := hb.hp.indicator3 (hS.inter hw)
  have p₄ := hb.hm.indicator3 (hS.inter hw)
  have hc : ∀ i, isAdmissibleWeight p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, isAdmissibleWeight p (γ i)) → (∀ i, isAdmissibleWeight p (δ i)) → ∀ i, isAdmissibleWeight p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [transitionDigitSum, transitionDigitSum, hEvalEq, hEvalEq]
  simp only [indicator_mul_window]
  rw [(weighted_digit_sum_add_split D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) hPairSwap).1,
    (weighted_digit_sum_add_split D (one p₁) (one p₂) (one p₃) (one p₄) hPairSwap).1,
    (weighted_digit_sum_linear_and_gram hω hω c u).2.1, (weighted_digit_sum_linear_and_gram hω hω c u').2.1, ← smul_box, ← V,
    weightedDigitSum_single D j.succ_pos _ u, weightedDigitSum_single D j.succ_pos _ u', weightedDigitSum_single D j.lt_succ_self _ u,
    weightedDigitSum_single D j.lt_succ_self _ u', projectiveEndpointSupport, (indicator_mul_window _ _).1, (indicator_mul_window _ _).2,
    hb.fibre_interp_indicator_eq_box_add D (hS.diff hw) (nondegenerate_slot_pair hE j.succ_pos), hb.fibre_interp_indicator_eq_box_add D (hS.inter hw) (nondegenerate_slot_pair hE j.lt_succ_self),
    slot_digitLinearCombo _ _ _ _ j.succ_pos, slot_digitLinearCombo _ _ _ _ j.succ_pos, slot_digitLinearCombo _ _ _ _ j.lt_succ_self, slot_digitLinearCombo _ _ _ _ j.lt_succ_self]
  rfl

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
