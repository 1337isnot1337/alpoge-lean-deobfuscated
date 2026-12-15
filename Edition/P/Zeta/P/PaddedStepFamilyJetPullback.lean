/- Reading edition
Builds a zero-padded doubled step family and node jet evaluations, splits index ranges by
explicit equivalences, and shows that pulling back the padded family matches the original
pullback in degree.
-/

module

public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.N.NodeDigitExpansionMatrices
public import P.Zeta.T.TaylorNodePowerCoefficients
public import P.Zeta.T.TriangularConvolutionMembership
public import P.Auxiliary.P.PermutationEquivalenceAndDimensionAdditivity
public import P.Auxiliary.R.ReindexedSubmoduleSystemMembership
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

variable {A : ArithmeticModel} {k : ℕ} (node : Fin k → ℤ)

def paddedStepFamily (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * (2 * b)) × Fin k) :=
  stackJetSubspaces fun v (m : Fin (2 * (2 * b))) =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤

namespace PaddedFamily

open TaylorNodeCoefficients

def finSplitEquiv {N : ℕ} (c s : ℕ) (h : c + s = N) : (Fin c × Fin k) ⊕ (Fin s × Fin k) ≃ Fin N × Fin k where
  toFun := Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun p => (⟨p.1.val + c, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < c then .inl (⟨q.1.val, hq⟩, q.2)
    else .inr (⟨q.1.val - c, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro (⟨j, i⟩ | ⟨j, i⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < c
    · simp [hq]
    · simp [hq]
      omega

def threeBlockIndexEquiv (b : ℕ) :
    ((Fin b × Fin k) ⊕ (Fin (2 * b) × Fin k)) ⊕ (Fin b × Fin k) ≃ Fin (2 * (2 * b)) × Fin k where
  toFun := Sum.elim (Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
      (fun p => (⟨p.1.val + b, by have := p.1.isLt; omega⟩, p.2)))
    (fun p => (⟨p.1.val + 3 * b, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < b then .inl (.inl (⟨q.1.val, hq⟩, q.2))
    else if hq' : q.1.val < 3 * b then .inl (.inr (⟨q.1.val - b, by omega⟩, q.2))
    else .inr (⟨q.1.val - 3 * b, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩)
    · simp
    · have := j.isLt
      simp [show ¬ (j.val + b < b) by omega, show j.val + b < 3 * b by omega]
    · have := j.isLt
      simp [show ¬ (j.val + 3 * b < b) by omega, show ¬ (j.val + 3 * b < 3 * b) by omega]
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < b
    · simp [hq]
    · by_cases hq' : j < 3 * b
      · simp [hq, hq']
        omega
      · simp [hq, hq']
        omega

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

def nodeJetValue {N : ℕ} (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) : W :=
  ∑ p, (nodePowerTaylorCoeff node n v p.1 p.2 : ℚ) • x p

theorem node_jet_value_zero {N : ℕ} (n : ℕ) (v : Fin k) : nodeJetValue node (0 : Fin N × Fin k → W) n v = 0 := by
  simp [nodeJetValue]

theorem tangent_matrix_action_eq_jet (b : ℕ) (x : Fin (2 * b) × Fin k → W) (m : Fin (2 * b)) (v : Fin k) :
    act2 W (intMatrixCast ℚ (nodeJetMatrix node b)) x (m, v) = nodeJetValue node x m v := by
  rw [arithmeticAction_apply]
  rfl

theorem node_jet_value_split {N c s : ℕ} (h : c + s = N) (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) :
    nodeJetValue node x n v = nodeJetValue node (x ∘ finSplitEquiv c s h ∘ Sum.inl) n v +
      ∑ p : Fin s × Fin k, (nodePowerTaylorCoeff node n v (p.1 + c) p.2 : ℚ) • x (finSplitEquiv c s h (.inr p)) := by
  unfold nodeJetValue
  rw [← (finSplitEquiv (k := k) c s h).sum_comp, Fintype.sum_sum_type]
  rfl

theorem node_jet_value_split_three (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) (n : ℕ) (v : Fin k) :
    nodeJetValue node x n v = nodeJetValue node (x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inl) n v +
      ∑ p : Fin (2 * b) × Fin k, (nodePowerTaylorCoeff node n v (p.1 + b) p.2 : ℚ) • x (threeBlockIndexEquiv b (.inl (.inr p))) +
      ∑ p : Fin b × Fin k, (nodePowerTaylorCoeff node n v (p.1 + 3 * b) p.2 : ℚ) • x (threeBlockIndexEquiv b (.inr p)) := by
  unfold nodeJetValue
  rw [← (threeBlockIndexEquiv (k := k) b).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem shifted_sum_eq_conv_jet {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (nodePowerTaylorCoeff node n v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (componentInterval node s q v : ℚ) • nodeJetValue node y (n - q) v := by
  simp_rw [taylorCoeff_add_eq_conv node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold nodeJetValue
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem shifted_index_sum_eq_conv_jet {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (nodePowerTaylorCoeff node (n + s) v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (componentInterval node s (s + q) v : ℚ) • nodeJetValue node y (n - q) v := by
  simp_rw [taylorCoeff_shift_eq_conv node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold nodeJetValue
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem eq_zero_of_jets_vanish (hinj : Function.Injective node) (b c s : ℕ) (h : c + s = 2 * b)
    (y : Fin s × Fin k → A.M.W) (hy : ∀ n < s, ∀ v, nodeJetValue node y n v = 0) : y = 0 := by
  let x : Fin (2 * b) × Fin k → A.M.W := Sum.elim 0 y ∘ (finSplitEquiv c s h).symm
  have hx : act2 A.M.W (intMatrixCast ℚ (nodeJetMatrix node b)) x = act2 A.M.W (intMatrixCast ℚ (nodeJetMatrix node b)) 0 := by
    rw [map_zero]
    funext mv
    rw [tangent_matrix_action_eq_jet, node_jet_value_split node h, Pi.zero_apply]
    have hl : x ∘ finSplitEquiv c s h ∘ Sum.inl = 0 := by
      funext p
      simp [x]
    have hr : ∀ p, x (finSplitEquiv c s h (.inr p)) = y p := fun p => by simp [x]
    simp only [hl, hr, node_jet_value_zero, zero_add]
    rw [shifted_sum_eq_conv_jet]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    by_cases hqc : q < c
    · rw [nodePowCoeff_eq_zero_of_lt node _ hqc, Int.cast_zero, zero_smul]
    · have := mv.1.isLt
      rw [hy _ (by omega), _root_.smul_zero]
  have h0 : x = 0 := ConeFamilies.injective_cast_arithmeticAction (tangent_mul_vec_injective node hinj b) hx
  funext p
  have := congrFun h0 (finSplitEquiv c s h (.inr p))
  simpa [x] using this

def paddedStep (z : A.M.F) (b m : ℕ) : A.M.Sub Unit :=
  if m < b then ⊥ else if m < 3 * b then z.step (2 * (b : ℝ) - m) else ⊤

theorem padded_step_of_lt (z : A.M.F) {b m : ℕ} (h : m < b) : paddedStep z b m = ⊥ := by
  simp [paddedStep, h]

theorem padded_step_middle (z : A.M.F) {b n : ℕ} (h : n < 2 * b) : paddedStep z b (n + b) = z.step ((b : ℝ) - n) := by
  rw [paddedStep, if_neg (by omega), if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem padded_step_of_ge (z : A.M.F) {b m : ℕ} (h : 3 * b ≤ m) : paddedStep z b m = ⊤ := by
  rw [paddedStep, if_neg (by omega), if_neg (by omega)]

theorem padded_step_generated (z : A.M.F) (hz : A.isFiniteBasic z) (b m : ℕ) : A.Generated (paddedStep z b m) := by
  unfold paddedStep
  split_ifs
  · exact generated_bot
  · exact hz.2 _
  · exact generated_top

theorem mem_pull_stack_iff (b : ℕ) (U : Fin k → Fin (2 * b) → A.M.Sub Unit)
    (x : Fin (2 * b) × Fin k → A.M.W) :
    x ∈ (pull node b (stackJetSubspaces U)).1 ↔
      ∀ v (m : Fin (2 * b)), (fun _ : Unit => nodeJetValue node x m v) ∈ (U v m).1 := by
  unfold pull stackJetSubspaces
  simp only [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_pi2, PointFamily.mem_sigmaTensor_iff, tangent_matrix_action_eq_jet]

def stepSubmodule (z : A.M.F) (b n : ℕ) : Submodule ℚ A.M.W :=
  (z.step ((b : ℝ) - n)).1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)

theorem mem_step_submodule_iff (z : A.M.F) (b n : ℕ) (y : A.M.W) :
    y ∈ stepSubmodule z b n ↔ (fun _ : Unit => y) ∈ (z.step ((b : ℝ) - n)).1 := Iff.rfl

theorem step_submodule_monotone (z : A.M.F) (b : ℕ) : Monotone (stepSubmodule z b) := fun n n' h =>
  Submodule.comap_mono (SubmoduleModel.Sub.le_iff_pointwise.mp (z.anti (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith)))

theorem mem_pull_step_stack_iff (b : ℕ) (z : Fin k → A.M.F) (y : Fin (2 * b) × Fin k → A.M.W) :
    y ∈ (pull node b (stackedShiftedSteps z b)).1 ↔ ∀ v, ∀ n < 2 * b, nodeJetValue node y n v ∈ stepSubmodule (z v) b n := by
  rw [show stackedShiftedSteps z b = stackJetSubspaces fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) from rfl,
    mem_pull_stack_iff]
  simp only [mem_step_submodule_iff]
  exact forall_congr' fun v => Fin.forall_iff

theorem mem_pull_padded_iff (b : ℕ) (z : Fin k → A.M.F) (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (paddedStepFamily z b)).1 ↔
      ∀ v, ∀ m < 2 * (2 * b), (fun _ : Unit => nodeJetValue node x m v) ∈ (paddedStep (z v) b m).1 := by
  rw [paddedStepFamily, mem_pull_stack_iff]
  exact forall_congr' fun v => Fin.forall_iff

theorem node_jet_value_low_index (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) {n : ℕ} (hn : n < b) (v : Fin k) :
    nodeJetValue node x n v = nodeJetValue node (x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inl) n v := by
  have hm : ∑ p : Fin (2 * b) × Fin k, (nodePowerTaylorCoeff node n v (p.1 + b) p.2 : ℚ) •
      x (threeBlockIndexEquiv b (.inl (.inr p))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [taylorCoeff_eq_zero_of_lt node v _ (by omega), Int.cast_zero, zero_smul]
  have hh : ∑ p : Fin b × Fin k, (nodePowerTaylorCoeff node n v (p.1 + 3 * b) p.2 : ℚ) • x (threeBlockIndexEquiv b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [taylorCoeff_eq_zero_of_lt node v _ (by omega), Int.cast_zero, zero_smul]
  rw [node_jet_value_split_three, hm, hh, add_zero, add_zero]

theorem node_jet_value_middle_conv (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W)
    (hL : x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inl = 0) {n : ℕ} (hn : n < 2 * b) (v : Fin k) :
    nodeJetValue node x (n + b) v = ∑ q ∈ Finset.range (n + 1),
      (componentInterval node b (b + q) v : ℚ) • nodeJetValue node (x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inr) (n - q) v := by
  have hh : ∑ p : Fin b × Fin k, (nodePowerTaylorCoeff node (n + b) v (p.1 + 3 * b) p.2 : ℚ) •
      x (threeBlockIndexEquiv b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [taylorCoeff_eq_zero_of_lt node v _ (by omega), Int.cast_zero, zero_smul]
  rw [node_jet_value_split_three, hL, node_jet_value_zero, hh, zero_add, add_zero]
  exact shifted_index_sum_eq_conv_jet node (x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inr) n b v

theorem mem_pull_padded_iff_blocks (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F)
    (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (paddedStepFamily z b)).1 ↔
      x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inl = 0 ∧
        x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inr ∈ (pull node b (stackedShiftedSteps z b)).1 := by
  have hc : ∀ v, ((fun q => (componentInterval node b (b + q) v : ℚ)) 0) ≠ 0 := fun v => by
    simpa using nodePowCoeff_diag_ne_zero node hinj v b
  rw [mem_pull_padded_iff, mem_pull_step_stack_iff]
  constructor
  · intro hx
    have hLowCoordsZero : ∀ n < b, ∀ v, nodeJetValue node (x ∘ threeBlockIndexEquiv b ∘ Sum.inl ∘ Sum.inl) n v = 0 := by
      intro n hn v
      have := hx v n (by omega)
      rw [padded_step_of_lt _ hn, PointFamily.mem_bot2] at this
      rw [← node_jet_value_low_index node b x hn]
      exact congrFun this ()
    have hL := eq_zero_of_jets_vanish node hinj b b b (by ring) _ hLowCoordsZero
    refine ⟨hL, fun v => ?_⟩
    refine (TriangularConvolution.conv_mem_iff_mem (stepSubmodule (z v) b) (step_submodule_monotone (z v) b)
      (fun q => (componentInterval node b (b + q) v : ℚ)) (hc v) _ _).mp ?_
    intro n hn
    have := hx v (n + b) (by omega)
    rw [padded_step_middle _ hn, node_jet_value_middle_conv node b x hL hn] at this
    exact this
  · rintro ⟨hL, hM⟩ v m hm
    rcases lt_or_ge m b with h1 | h1
    · rw [padded_step_of_lt _ h1, PointFamily.mem_bot2, node_jet_value_low_index node b x h1, hL, node_jet_value_zero]
      rfl
    · rcases lt_or_ge m (3 * b) with h2 | h2
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + b := ⟨m - b, by omega⟩
        rw [padded_step_middle _ (by omega), node_jet_value_middle_conv node b x hL (by omega)]
        exact (TriangularConvolution.conv_mem_iff_mem (stepSubmodule (z v) b) (step_submodule_monotone (z v) b)
      (fun q => (componentInterval node b (b + q) v : ℚ)) (hc v) _ _).mpr
          (hM v) n (by omega)
      · rw [padded_step_of_ge _ h2]
        exact Submodule.mem_top

theorem pull_padded_eq_perm_block_sum (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F) :
    pull node (2 * b) (paddedStepFamily z b) =
      perm_matrix (threeBlockIndexEquiv b) (blockSum2 (blockSum2 (⊥ : A.M.Sub (Fin b × Fin k)) (pull node b (stackedShiftedSteps z b))) ⊤) := by
  refine (ConeFamilies.reindex_eq_of_mem_iff _ fun x => ?_).symm
  rw [mem_pull_padded_iff_blocks node hinj, PointFamily.mem_blockSum, PointFamily.mem_blockSum, PointFamily.mem_bot2]
  simp only [SubmoduleModel.Sub.val_top, Submodule.mem_top, and_true]
  rfl

theorem pull_step_stack_generated (b : ℕ) {z : Fin k → A.M.F} (hz : ∀ v, A.isFiniteBasic (z v)) :
    A.Generated (pull node b (stackedShiftedSteps z b)) :=
  generated_comap _ (generated_stack fun v => generated_sigma_tensor2 fun m => (hz v).2 _)

theorem padded_step_degree_sum (d : DegreeTheory A) (b : ℕ) (z : A.M.F) :
    ∑ m : Fin (2 * (2 * b)), d.deg (paddedStep z b m) = ∑ n : Fin (2 * b), d.deg (z.step ((b : ℝ) - n)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => d.deg (paddedStep z b m)),
    Fin.sum_univ_eq_sum_range (fun n => d.deg (z.step ((b : ℝ) - n))),
    show 2 * (2 * b) = b + (2 * b + b) by ring]
  simp only [Finset.sum_range_add]
  have h1 : ∑ m ∈ Finset.range b, d.deg (paddedStep z b m) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [padded_step_of_lt _ (Finset.mem_range.mp hm), d.deg_bot]
  have h3 : ∑ m ∈ Finset.range b, d.deg (paddedStep z b (b + (2 * b + m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [padded_step_of_ge _ (by omega), d.deg_top]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [add_comm b n, padded_step_middle _ (Finset.mem_range.mp hn)]

end PaddedFamily

open PaddedFamily TaylorNodeCoefficients

theorem padded_pull_degrees_eq (d : DegreeTheory A) (hinj : Function.Injective node) {b : ℕ} (hb : 1 ≤ b)
    {z : Fin k → A.M.F} (hz : ∀ v, A.isFiniteBasic (z v)) :
    d.deg (pull node (2 * b) (paddedStepFamily z b)) = d.deg (pull node b (stackedShiftedSteps z b)) ∧
      d.deg (paddedStepFamily z b) = d.deg (stackedShiftedSteps z b) := by
  constructor
  · have hΓ := pull_step_stack_generated node b hz
    rw [pull_padded_eq_perm_block_sum node hinj, d.reindex _ _ (generated_direct_sum (generated_direct_sum generated_bot hΓ) generated_top),
      d.blockSum _ _ (generated_direct_sum generated_bot hΓ) generated_top, d.blockSum _ _ generated_bot hΓ, d.deg_bot, d.deg_top,
      zero_add, add_zero]
  · have hV : stackedShiftedSteps z b = stackJetSubspaces fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) := rfl
    have hD : paddedStepFamily z b = stackJetSubspaces fun v (m : Fin (2 * (2 * b))) => paddedStep (z v) b m := rfl
    rw [hD, hV, stackJetSubspaces, stackJetSubspaces,
      d.deg_stack fun v => generated_sigma_tensor2 fun (m : Fin (2 * (2 * b))) => padded_step_generated (z v) (hz v) b m,
      d.deg_stack fun v => generated_sigma_tensor2 fun (m : Fin (2 * b)) => (hz v).2 _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [d.deg_sigmaTensor fun (m : Fin (2 * (2 * b))) => padded_step_generated (z v) (hz v) b m,
      d.deg_sigmaTensor fun (m : Fin (2 * b)) => (hz v).2 _]
    exact padded_step_degree_sum d b (z v)

theorem adjusted_degree_trivial_eq_zero (d : DegreeTheory A) (hinj : Function.Injective node) :
    pullDegreeDefect node d 1 (stackJetSubspaces fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) = 0 := by
  have hw : ∀ m : Fin (2 * 1), A.Generated (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) := fun m => by
    split_ifs
    · exact generated_bot
    · exact generated_top
  have hDegZero : ∀ m : Fin (2 * 1), d.deg (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) = 0 := fun m => by
    split_ifs
    · exact d.deg_bot
    · exact d.deg_top
  have h1 : d.deg (stackJetSubspaces fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤ :
      A.M.Sub (Fin (2 * 1) × Fin k)) = 0 := by
    rw [stackJetSubspaces, d.deg_stack fun v => generated_sigma_tensor2 hw]
    exact Finset.sum_eq_zero fun v _ => by
      rw [d.deg_sigmaTensor hw]
      exact Finset.sum_eq_zero fun m _ => hDegZero m
  have hsplit : ∀ x : Fin (2 * 1) × Fin k → A.M.W, ∀ v,
      nodeJetValue node x 0 v = nodeJetValue node (x ∘ finSplitEquiv 1 1 rfl ∘ Sum.inl) 0 v := fun x v => by
    rw [node_jet_value_split node (c := 1) (s := 1) rfl x 0 v, Finset.sum_eq_zero, add_zero]
    intro p _
    rw [taylorCoeff_eq_zero_of_lt node v _ (by omega), Int.cast_zero, zero_smul]
  have hPullEq : pull node 1 (stackJetSubspaces fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) =
      perm_matrix (finSplitEquiv 1 1 rfl) (blockSum2 (⊥ : A.M.Sub (Fin 1 × Fin k)) ⊤) := by
    refine (ConeFamilies.reindex_eq_of_mem_iff _ fun x => ?_).symm
    rw [mem_pull_stack_iff, PointFamily.mem_blockSum, PointFamily.mem_bot2]
    simp only [SubmoduleModel.Sub.val_top, Submodule.mem_top, and_true]
    constructor
    · intro hL v m
      by_cases hm : (m : ℕ) = 0
      · rw [if_pos hm, PointFamily.mem_bot2, hm, hsplit]
        change (fun _ : Unit => nodeJetValue node ((fun i => x (finSplitEquiv 1 1 rfl i)) ∘ Sum.inl) 0 v) = 0
        rw [hL, node_jet_value_zero]
        rfl
      · rw [if_neg hm]
        exact Submodule.mem_top
    · intro hx
      refine eq_zero_of_jets_vanish node hinj 1 1 1 rfl _ fun n hn v => ?_
      obtain rfl : n = 0 := by omega
      have := hx v ⟨0, by norm_num⟩
      rw [if_pos rfl, PointFamily.mem_bot2] at this
      exact (hsplit x v).symm.trans (congrFun this ())
  rw [pullDegreeDefect, h1, hPullEq, d.reindex _ _ (generated_direct_sum generated_bot generated_top), d.blockSum _ _ generated_bot generated_top,
    d.deg_bot, d.deg_top]
  norm_num

end NodeDegreeBounds

end ZetaTheory.Probabilistic
