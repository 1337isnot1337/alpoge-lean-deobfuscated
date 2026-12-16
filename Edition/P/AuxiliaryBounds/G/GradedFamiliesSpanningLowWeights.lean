/- Reading edition
Defines graded families of residue-indexed points that span low-weight targets via
general-position relations, and shows they are closed under scaling and box sums while
matching Gram pairings and distances.
-/

module
public import P.AuxiliaryBounds.I.InitialDigitWeightsAndWindowGrams
import P.AuxiliaryBounds.L.LevelReductionAndLifting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowConstruction
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n j j' : ℕ}
inductive GeneralPosition2 (D : WeightedSupportData W) (E : SampleDomain → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jets {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleInterval p) (L : OrderedLevels D η l) {j : ℕ}
      (hj : j ≤ n) : GeneralPosition2 D E ((L.G j).up n E) (low D n (windowWeight η l) j E)
  | top : GeneralPosition2 D E (partitionValue W E) (partitionValue W E)
structure StructuralData (D : WeightedSupportData W) (γ : ℝ → ℝ≥0) (X : ∀ j, DigitFamily W j) : Prop where
  weight3 : isAdmissibleWeight p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : SampleDomain → ZMod (p ^ n)⦄, Uniform2 E →
    Span (GeneralPosition2 D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, Uniform2 E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    ExpansionData2.IsShiftCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)
variable {D : WeightedSupportData W} [W.IsDense] {E : SampleDomain → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0}
  {X X' : ∀ j, DigitFamily W j}
omit [W.IsDense] in
theorem up_self (x : DigitFamily W j) : x.up j = x :=
  funext fun E => congrArg x (funext fun ω => reduce_self (E ω))
theorem gram_partition_element_low (hp : 7 ≤ p) (hE : Uniform2 E) (h : isAdmissibleWeight p γ) (hj : j ≤ n) :
    pairing2 (partitionValue W E) (low D n γ j E) = j * weightMass p γ := by
  have top : partitionValue W E = low D n (fun _ => 1) n E := by
    rw [← weighted_digit_sum_one_eq_partition (D := D) hE, low]
    exact ExpansionData2.weighted_digit_sum_congr (fun i hi => by unfold prefixWeight3; split_ifs; rfl) E
  rw [top, gram_image_translated_image hp hE (isAdmissibleWeight.const 1) h le_rfl, min_eq_right hj]
  simp [weightInner, weightMass]
private theorem low_zero (hE : Uniform2 E) : low D n 0 j E = 0 := by
  rw [low, show prefixWeight3 (0 : ℝ → ℝ≥0) j = 0 from funext fun i => by simp [prefixWeight3]]
  exact ExpansionData2.weighted_digit_sum_zero hE
private theorem low_smul (hE : Uniform2 E) (h : isAdmissibleWeight p γ) (c : ℝ≥0) :
    low D n (c • γ) j E = c • low D n γ j E := by
  unfold low
  rw [← ExpansionData2.weighted_digit_sum_smul hE (prefix_weight_admissible h j)]
  exact congrArg (digitWeightedSum D n · E) (funext fun i => by by_cases hi : i < j <;> simp [prefixWeight3, hi])
private theorem low_add (hE : Uniform2 E) (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
  unfold low
  rw [← (weighted_digit_sum_add_smul_gram (prefix_weight_admissible h j) (prefix_weight_admissible h' j) 1 hE).1]
  exact congrArg (digitWeightedSum D n · E) (funext fun i => by by_cases hi : i < j <;> simp [prefixWeight3, hi])
variable (D) in
theorem exists_controlled_span_data (hp : 7 ≤ p) (hE : Uniform2 E) :
    ∃ targetElement, ControlledSpanData (prefixPartitionSum W n E) targetElement (ExpansionData2.weightedDigitCone D E) (GeneralPosition2 D E) := by
  obtain ⟨targetElement, oppElem, hOppOrth⟩ := exists_opposite_orthogonal_on D hE
  have mass : ∀ {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (L : OrderedLevels D η l) {j : ℕ}, j ≤ n →
      pairing2 (low D n (windowWeight η l) j E) (partitionValue W E) ≤ pairing2 ((L.G j).up n E) (partitionValue W E) := by
    intro η l h L j hj
    rw [inner_comm, inner_comm _ (partitionValue W E), gram_partition_element_low hp hE (is_admissible_weight_window_weight _ _) hj, weightMass, h.integral_window_indicator.1,
      ((L.good _).up_properties_of_le h hj).2.2.2.2.1 E hE]
  refine ⟨targetElement, oppElem, ExpansionData2.flat_subcone_weighted_digit_cone hE, hOppOrth, fun x y hxy => ?_, fun x y hxy => ?_,
    fun x y x' y' hxy hxy' => ?_⟩
  · cases hxy
    exacts [low_mem_digit_sum_set (is_admissible_weight_window_weight _ _) _, ⟨_, fun _ => isAdmissibleWeight.const 1, (weighted_digit_sum_one_eq_partition hE).symm⟩]
  · cases hxy with | jets h _ L hj => exact controlled_approx_level_up_low h L hj hE | top => exact ControlledApprox.refl2 _ _
  · cases hxy with
    | jets h hI L hj =>
      cases hxy' with
      | jets h' hI' L' hj' => rw [gram_image_translated_image hp hE (is_admissible_weight_window_weight _ _) (is_admissible_weight_window_weight _ _) hj,
          gram_levels_eq_min_mul_overlap h h' hI hI' L L' hj hj' hE]
      | top => exact mass h L hj
    | top =>
      cases hxy' with
      | jets h' hI' L' hj' => rw [inner_comm, inner_comm (partitionValue W E)]; exact mass h' L' hj'
      | top => exact le_rfl

namespace StructuralData
variable (hp : 7 ≤ p) (F : StructuralData D γ X)
include hp F
theorem controlled_approx_of_same_point (hj : j ≤ n) (hE : Uniform2 E) : ControlledApprox (prefixPartitionSum W n E) ((X j).up n E) (low D n γ j E) :=
  (exists_controlled_span_data D hp hE).choose_spec.controlledApprox (F.span hj hE)
theorem inner_eq_integral_mul (F' : StructuralData D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((X j).up n E) ((X' j').up n E) = pairing2 (low D n γ j E) (low D n γ' j' E) :=
  (exists_controlled_span_data D hp hE).choose_spec.gram_eq (F.span hj hE) (F'.span hj' hE)
theorem mass2 (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (partitionValue W E) ((X j).up n E) = pairing2 (partitionValue W E) (low D n γ j E) :=
  (exists_controlled_span_data D hp hE).choose_spec.gram_eq (.gen .top) (F.span hj hE)
theorem dist_eq2 (F' : StructuralData D γ' X') (hj : j ≤ n) (hE : Uniform2 E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, ← inner_self, ← inner_self, F.inner_eq_integral_mul hp F hj hj hE,
    F'.inner_eq_integral_mul hp F' hj hj hE, F.inner_eq_integral_mul hp F' hj hj hE]
end StructuralData
theorem in_fixed_polar_of_controlled_digit_approx (hp : 7 ≤ p) (hE : Uniform2 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, isAdmissibleWeight p (δ i))
    {x : W.M.F} (h : ControlledApprox (prefixPartitionSum W n E) x (digitWeightedSum D n δ E)) : InFixedPolar x := by
  simpa using (ControlledApprox.slotCompression hE (by omega) hδ h).1 0
theorem StructuralData.symmetric2 (hp : 7 ≤ p) (F : StructuralData D γ X) (hj : j ≤ n) : EquivariantPolarFamily ((X j).up n) := by
  refine FiniteBound.equivariant_polar_family_up hj ⟨F.eqv j, fun E hE => ?_⟩
  have := F.controlled_approx_of_same_point hp le_rfl hE
  rw [up_self] at this
  exact in_fixed_polar_of_controlled_digit_approx hp hE (prefix_weight_admissible F.weight3 j) this

theorem graded_family_window_indicator {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleInterval p) (L : OrderedLevels D η l) :
    StructuralData D (windowWeight η l) L.G where
  weight3 := is_admissible_weight_window_weight η l
  span _ _ hj _ _ := .gen (.jets h hI L hj)
  eqv j := (L.good j).symmetric2.eqv
  unit j := (L.good j).unit
  sh _ _ _ i hj hj' hi := tagged_slot_index_pow_of_level_le_add h L i hj hj' hi
theorem graded_family_zero : StructuralData D 0 fun _ _ => 0 where
  weight3 := ExpansionData2.admissible_zero
  span _ _ _ _ hE := by rw [low_zero hE]; exact .zero
  eqv _ g _ _ := action_zero g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl
theorem StructuralData.smul (F : StructuralData D γ X) (c : ℝ≥0) : StructuralData D (c • γ) fun j E => c • X j E where
  weight3 := F.weight3.smul c
  span _ _ hj _ hE := by rw [low_smul hE F.weight3]; exact (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c
theorem shiftedGlue_add_of_inf_le {κ : ZMod (p ^ n)} {x x' y y' : DigitFamily W n} (hx : EquivariantPolarFamily x) (hx' : EquivariantPolarFamily x')
    (hxx : ∀ E, Uniform2 E → InFixedPolar (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y')
    (s : ExpansionData2.IsShiftCompatible κ x y) (s' : ExpansionData2.IsShiftCompatible κ x' y') :
    ExpansionData2.IsShiftCompatible κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have swap : ∀ {L : SampleDomain → ZMod (p ^ n)}, Uniform2 (pair2 L E') →
      x L ⊞₂ x' L ⊞₂ (y E' ⊞₂ y' E') = x L ⊞₂ y E' ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 hL
    exact ((indep_product_formulas ind (hx.outputNode _ u) (hx'.outputNode _ u) (hxx _ u) (hx.eqv.perm_apply_eq_of_fixes_torsion u) (hx'.eqv.perm_apply_eq_of_fixes_torsion u)
      (hy.perm_apply_eq_of_fixes_torsion u') (hy'.perm_apply_eq_of_fixes_torsion u')).2.2).symm
  rw [swap (ExpansionData2.nondegenerate_pair_add_mul hE κ), s E E' hE, s' E E' hE, swap hE]
theorem StructuralData.box (hp : 7 ≤ p) (F : StructuralData D γ X) (F' : StructuralData D γ' X') :
    StructuralData D (γ + γ') fun j E => X j E ⊞₂ X' j E where
  weight3 := F.weight3.add F'.weight3
  span _ _ hj _ hE := by rw [low_add hE F.weight3 F'.weight3]; exact (F.span hj hE).box (F'.span hj hE)
  eqv j g E hE := by rw [smul_box2, F.eqv j g E hE, F'.eqv j g E hE]
  unit j β E hE := by simp only [F.unit j β E hE, F'.unit j β E hE]
  sh n j j' i hj hj' hi := shiftedGlue_add_of_inf_le (F.symmetric2 hp hj) (F'.symmetric2 hp hj) (fun E hE => by
      have controlled_approx_of_same_point := (exists_controlled_span_data D hp hE).choose_spec.controlledApprox ((F.span hj hE).box (F'.span hj hE))
      rw [← low_add hE F.weight3 F'.weight3] at controlled_approx_of_same_point
      exact in_fixed_polar_of_controlled_digit_approx hp hE (prefix_weight_admissible (F.weight3.add F'.weight3) j) controlled_approx_of_same_point)
    (F.symmetric2 hp hj').eqv (F'.symmetric2 hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi)
variable (D) in
theorem exists_graded_family_log_dist_sq_lt (hp : 7 ≤ p) (h : SupportedWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ' X, StructuralData D γ' X ∧ weightDistSq p γ γ' < ε := by
  obtain ⟨k, η, l, c, hw, hd⟩ := exists_step_approx2 hp h hε
  have L i := (exists_lp_isometry_of_opposite_pairs (D := D) (hw i).1).some
  have sum : ∀ s : Finset (Fin k), ∃ X, StructuralData D (∑ i ∈ s, c i • windowWeight (η i) (l i)) X := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, graded_family_zero⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨_, ((graded_family_window_indicator (hw a).1 (hw a).2 (L a)).smul (c a)).box hp ih.choose_spec⟩
  exact ⟨_, _, (sum Finset.univ).choose_spec, hd⟩
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowConstruction
