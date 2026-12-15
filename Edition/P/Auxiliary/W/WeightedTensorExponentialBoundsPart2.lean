/- Reading edition
Develops exponentiated values of weighted tensors, proving monotonicity along
reachability, multiplicativity, rescaling, shift invariance, label-split and attachment
estimates, convex interpolation, and compatibility with vertical reflection of the plane.
-/

module

public import P.Auxiliary.W.WeightedPlanarTensorDefinitionsPart2
public import P.Auxiliary.S.SymmetricTaggingValuationGainPart2
import P.Auxiliary.W.WeightedValueSliceBoundsPart2
import P.Auxiliary.A.AttachedFamilyEvaluationPart2
import P.Auxiliary.C.ColorFiberExponentialSumPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)

def IsVerticalReflection (F F' : Flat) : Prop :=
  ∀ x : LabeledTensor EuclideanPlane, F'.val x = F.val { x with y := fun v => reflectY (x.y v) }

def WeightedTensor.LabelsAgreeOnSupport (a : WeightedTensor) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace WeightedTensor
variable (F : Flat) {G : ℝ} {a b c : WeightedTensor}

private theorem g_eq {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) : F.g y = halfSupportIntegral y := by
  cases isEmpty_or_nonempty V
  · rw [TensorValuation.g, F.preservesRelation2] <;> simp [Flat.halfSupportIntegral]
  · exact F.g_eq_half_support_integral y

theorem ex_nonneg (G : ℝ) (a : WeightedTensor) : 0 ≤ a.ex F G := by
  unfold ex; split_ifs <;> positivity

theorem ex_eq_exp_of_ne_zero (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.eval3 F / G) := by
  simp [ex, h]
theorem ex_eq_zero_of_eq_zero (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := by
  simp [ex, h]

theorem ex_le_mul_exp_of_value_le_add (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.eval3 F ≤ b.eval3 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G ha]; exact mul_nonneg (ex_nonneg F G b) (Real.exp_pos _).le
  obtain ⟨hb, hle⟩ := h ha
  rw [ex_eq_exp_of_ne_zero F G ha, ex_eq_exp_of_ne_zero F G hb, ← Real.exp_add, Real.exp_le_exp, ← add_div]
  gcongr

theorem ex_le_of_value_le (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.eval3 F ≤ b.eval3 F) :
    a.ex F G ≤ b.ex F G := by
  simpa using ex_le_mul_exp_of_value_le_add F hG (s := 0) (by simpa using h)

theorem ex_pos_of_ne_zero (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := by
  rw [ex_eq_exp_of_ne_zero F G h]; exact Real.exp_pos _
theorem ex_change_scale (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : WeightedTensor) :
    a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F _ ha, ex_eq_zero_of_eq_zero F _ ha, Real.zero_rpow (div_pos hG hG').ne']
  rw [ex_eq_exp_of_ne_zero F _ ha, ex_eq_exp_of_ne_zero F _ ha, ← Real.exp_mul]
  congr 1; field_simp

theorem value_up (a : WeightedTensor) (c : ℝ) : (a.up c).eval3 F = a.eval3 F + c := by
  exact (add_assoc _ _ _).symm
theorem ex_up (a : WeightedTensor) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G ha, ex_eq_zero_of_eq_zero F G (a := a.up c) ha, mul_zero]
  rw [ex_eq_exp_of_ne_zero F G ha, ex_eq_exp_of_ne_zero F G (a := a.up c) ha, value_up, ← Real.exp_add, add_div,
    add_comm]

theorem Reaches.refl2 (a : WeightedTensor) : a.Reaches a := Relation.ReflTransGen.refl
theorem Reaches.trans (h : a.Reaches b) (h' : b.Reaches c) : a.Reaches c := Relation.ReflTransGen.trans h h'
theorem ForwardStep.commutant_bound_of_pow_sub (h : a.ForwardStep b) : a.Reaches b := Relation.ReflTransGen.single h

theorem Reaches.of_local_factorization (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.UpperStack z ≤ b.UpperStack fun v => r v (z (h v))) : a.Reaches b :=
  (StackedPowers.ForwardStep.of_local_factorization h hy f r hT hw).commutant_bound_of_pow_sub

private theorem Reaches.both (h : a.Reaches b) (h0 : a.T ≠ 0) : b.T ≠ 0 ∧ a.eval3 F ≤ b.eval3 F := by
  induction h with
  | refl => exact ⟨h0, le_rfl⟩
  | tail _ hs ih =>
    exact ⟨StackedPowers.ForwardStep.ne_zero_of_ne_zero hs ih.1, ih.2.trans (StackedPowers.ForwardStep.value_le F hs ih.1)⟩

theorem Reaches.value_le (h : a.Reaches b) (h0 : a.T ≠ 0) : a.eval3 F ≤ b.eval3 F := (h.both F h0).2
theorem Reaches.ex_le (h : a.Reaches b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_le_of_value_le F hG (h.both F)
theorem filtrationScore.ex_le (h : a.filtrationScore b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_le_of_value_le F hG fun h0 =>
    ⟨StackedPowers.filtrationScore.ne_zero_of_ne_zero h h0, StackedPowers.filtrationScore.value_le F h h0⟩

theorem value_mul (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).eval3 F = a.eval3 F + b.eval3 F :=
  StackedPowers.value_mul F ha hb
theorem ex_mul (a b : WeightedTensor) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G ha, zero_mul, ex_eq_zero_of_eq_zero]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [ha]; exact zero_mul _
  by_cases hb : b.T = 0
  · rw [ex_eq_zero_of_eq_zero F G hb, mul_zero, ex_eq_zero_of_eq_zero]
    funext z; show a.T _ * b.T _ = (0 : ℚ); rw [hb]; exact mul_zero _
  rw [ex_eq_exp_of_ne_zero F G ha, ex_eq_exp_of_ne_zero F G hb,
    ex_eq_exp_of_ne_zero F G (StackedPowers.mul_tensor_ne_zero ha hb), value_mul F ha hb, add_div, Real.exp_add]

theorem value_diagonal {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlane) : (scaleParameter M y).eval3 F = halfSupportIntegral y * Real.log (Fintype.card M) := by
  classical
  have hT : (scaleParameter M y).T = diagonalIndicator univ := by
    funext (z : V → M); simp only [scaleParameter, diagonalIndicator]
    congr 1; exact propext ⟨fun h u _ v _ => h u v, fun h u v => h u (mem_univ _) v (mem_univ _)⟩
  have h0 : (scaleParameter M y).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary M,
    (by simp [hT, diagonalIndicator] : (scaleParameter M y).T (fun _ => Classical.arbitrary M) = 1).trans_ne one_ne_zero⟩
  rw [eval3, show (scaleParameter M y).wt = 0 from rfl, WeightedValuationBounds.weighted_zero_eq_val _ h0, hT]
  exact (add_zero _).trans ((F.scaleParameter (A := M) y).trans (by rw [g_eq]))

theorem ex_sum_le {ι : Type} [Fintype ι] (a : WeightedTensor) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G)
    (h : halfSupportIntegral a.y ≤ G) : (a.withTensor2 (∑ i, T i)).ex F G ≤ ∑ i, (a.withTensor2 (T i)).ex F G := by
  by_cases hs : ∑ i, T i = 0
  · exact (ex_eq_zero_of_eq_zero (a := a.withTensor2 _) F G hs).trans_le (sum_nonneg fun i _ => ex_nonneg F G _)
  have e : ∀ U, U ≠ 0 → (a.withTensor2 U).ex F G =
      Real.exp ((ofFlat F.toTensorValuation a.y).weightedValue U a.wt / G) * Real.exp (a.w0 / G) := fun U hU => by
    rw [ex_eq_exp_of_ne_zero F G hU, ← Real.exp_add, ← add_div]; rfl
  rw [e _ hs]
  refine (mul_le_mul_of_nonneg_right (WeightedValuationBounds.exp_weighted_sum_le _ T a.wt (by simpa [ofFlat, g_eq] using h)
    hG hs) (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun m hm => (e _ (mem_filter.1 hm).2).ge).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ex_nonneg F G _

open Classical in
theorem sum_ex_label_slices_le {M : Type} [Fintype M] (a : WeightedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.LabelsAgreeOnSupport S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ halfSupportIntegral fun v : S => a.y v) :
    ∑ m, (a.withTensor2 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G ha]
    exact (sum_eq_zero fun m _ => ex_eq_zero_of_eq_zero F G (by
      funext x; show ite _ _ _ = (0 : ℚ); split_ifs <;> [exact congr_fun ha x; rfl])).le
  rw [ex_eq_exp_of_ne_zero F G ha, ← Fintype.sum_subtype_add_sum_subtype
    (fun m => (fun x => if c v₀ (x v₀) = m then a.T x else 0) = 0)]
  rw [Fintype.sum_eq_zero _ fun m => ex_eq_zero_of_eq_zero F G m.2, zero_add]
  exact (sum_congr rfl fun m _ => ex_eq_exp_of_ne_zero F G m.2).trans_le
    (StackedPowers.sum_exp_restricted_value_le F a S c hc h₀ hG h Subtype.val (fun i => i.2) Subtype.val_injective)

theorem ex_copy_label_le {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.LabelsAgreeOnSupport S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (a.diagonalColorTensor v₀ (c v₀) q).ex F G ≤ a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim (fun v : S => a.y v) q) -
      halfSupportIntegral fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  refine ex_le_mul_exp_of_value_le_add F hG fun h0 => ?_
  have ha : a.T ≠ 0 := fun ha => h0 (by
    funext z; unfold diagonalColorTensor; dsimp only; rw [ha]; split <;> rfl)
  exact ⟨ha, StackedPowers.copyExtension_value_le F a v₀ q c ha S hc h₀⟩

theorem forward_to_copy_label {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) : a.Reaches (a.diagonalColorTensor v₀ c q) :=
  (StackedPowers.step_to_copyExtension a v₀ c q).commutant_bound_of_pow_sub

theorem le_ex_copy_label_of_transitive {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M]
    [MulAction.IsPretransitive Γ M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor)
    (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M)
    (hc : ∀ g x, c (ρ v₀ g x) = g • c x) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) / G) ≤
      (a.diagonalColorTensor v₀ c q).ex F G := by
  by_cases ha : a.T = 0
  · simpa [ex_eq_zero_of_eq_zero F G ha] using ex_nonneg F G _
  obtain ⟨x, -⟩ := Function.ne_iff.1 ha
  have key := StackedPowers.copyExtension_value_ge F a v₀ q (Function.update (fun _ _ => c (x v₀)) v₀ c) ρ ha
    hT hw (by simpa using hc)
  simp only [Function.update_self] at key
  rw [mul_comm, ← ex_up]
  exact ex_le_of_value_le F hG fun _ =>
    ⟨StackedPowers.ForwardStep.ne_zero_of_ne_zero (StackedPowers.step_to_copyExtension a v₀ c q) ha, by rw [value_up]; exact key⟩

theorem ex_add_weight_le_ex_attach {M : Type} [Fintype M] (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedTensor)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.addWeightAt v₀ fun x => (Y (c x)).eval3 F).ex F G ≤ (a.attachFamily v₀ c Y).ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G (a := a.addWeightAt _ _) ha]; exact ex_nonneg F G _
  exact ex_le_of_value_le F hG fun _ =>
    ⟨StackedPowers.substitute_tensor_ne_zero v₀ c ha hY, StackedPowers.addWeight_value_le_substitute F v₀ c ha hY⟩

open Classical in
theorem ex_attach_le_ex_add_weight_mul {M : Type} [Fintype M] (a : WeightedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : a.LabelsAgreeOnSupport S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → WeightedTensor) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.attachFamily v₀ (c v₀) Y).ex F G ≤ (a.addWeightAt v₀ fun x => (Y (c v₀ x)).eval3 F).ex F G *
      Real.exp ((halfSupportIntegral (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) -
        halfSupportIntegral fun v : S => a.y v) * Real.log (Fintype.card M) / G) := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G (a := a.attachFamily _ _ _) (by
    funext z; show a.T _ * _ = (0 : ℚ); rw [ha]; exact zero_mul _)]
    exact mul_nonneg (ex_nonneg F G _) (Real.exp_pos _).le
  have hs := StackedPowers.copy_addWeight_comm_step v₀ (c v₀) (fun p : Σ m, (Y m).V => (Y p.1).y p.2)
    fun x => (Y (c v₀ x)).eval3 F
  have h1 := StackedPowers.ForwardStep.ne_zero_of_ne_zero (StackedPowers.step_to_copyExtension a v₀ (c v₀)
    fun p : Σ m, (Y m).V => (Y p.1).y p.2) ha
  refine (ex_le_of_value_le F hG fun _ => ⟨StackedPowers.ForwardStep.ne_zero_of_ne_zero hs h1,
    (StackedPowers.substitute_value_le_gadgetCopy F v₀ (c v₀) ha hY).trans (StackedPowers.ForwardStep.value_le F hs h1)⟩).trans
    (ex_copy_label_le F (a.addWeightAt v₀ _) S c hc h₀ (fun p : Σ m, (Y m).V => (Y p.1).y p.2) hG)

theorem ex_log_convex (a : WeightedTensor) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hG : 0 < G) :
    (a.withGeometry ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.withGeometry y w c).ex F G ^ (1 - θ) * (a.withGeometry y' w' c').ex F G ^ θ := by
  by_cases ha : a.T = 0
  · rw [show ∀ y w c, (a.withGeometry y w c).ex F G = 0 from fun _ _ _ => ex_eq_zero_of_eq_zero F G ha]
    exact mul_nonneg (Real.rpow_nonneg (ex_nonneg F G _) _) (Real.rpow_nonneg (ex_nonneg F G _) _)
  have hPairComparison := (weighted_val_joint_convex F ha).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w'))
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hPairComparison
  have E : ∀ y w c, (a.withGeometry y w c).ex F G = Real.exp (((ofFlat F.toTensorValuation y).weightedValue a.T w + c) / G) :=
    fun _ _ _ => ex_eq_exp_of_ne_zero F G ha
  rw [E, E, E, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    Real.exp_le_exp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  gcongr ?_ / _
  linarith

theorem value_scale (hF : F.PositivelyHomogeneous) (a : WeightedTensor) {t : ℝ} (ht : 0 ≤ t) : (a.scale_transfer_props t).eval3 F = t * a.eval3 F := by
  rw [eval3, eval3, mul_add, ← weighted_val_nonneg_smul F hF a.y a.wt ht]; rfl
theorem ex_scale (hF : F.PositivelyHomogeneous) (a : WeightedTensor) {t : ℝ} (ht : 0 < t) :
    (a.scale_transfer_props t).ex F (t * G) = a.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F _ ha, ex_eq_zero_of_eq_zero F _ (a := a.scale_transfer_props t) ha]
  rw [ex_eq_exp_of_ne_zero F _ ha, ex_eq_exp_of_ne_zero F _ (a := a.scale_transfer_props t) ha, value_scale F hF a ht.le,
    mul_div_mul_left _ _ ht.ne']

theorem value_shift (a : WeightedTensor) (h : a.T ≠ 0) (c : EuclideanPlane) : (a.shift c).eval3 F = a.eval3 F := by
  exact congrArg (· + a.w0) (weighted_val_translate F a.y a.wt c)

theorem value_reflected {F F' : Flat} (h : IsVerticalReflection F F') (a : WeightedTensor) : a.eval3 F' = a.reflect2.eval3 F := by
  simp only [eval3, reflect2, withGeometry, WeightedValuationBounds.weightedValue, ofFlat, h _]
  rfl
end WeightedTensor

theorem exists_homogeneous_reflection (F : Flat) (h : F.PositivelyHomogeneous) : ∃ F' : Flat, F'.PositivelyHomogeneous ∧ IsVerticalReflection F F' :=
  exists_flat_restriction F h
theorem IsVerticalReflection.symm {F F' : Flat} (h : IsVerticalReflection F F') : IsVerticalReflection F' F := by
  intro x
  have r : ∀ p : EuclideanPlane, reflectY (reflectY p) = p := fun p => by ext i; fin_cases i <;> simp [reflectY]
  rw [h]; cases x; simp [r]

end AuxiliaryTheory.PlanarValuation
