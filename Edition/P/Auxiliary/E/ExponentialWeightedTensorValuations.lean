/- Reading edition
Weighted tensor exponentials vanish on zero tensors and equal exp(value/G) otherwise. Proves
multiplicativity and, for G > 0, log-convexity and sum, slice, copy and attachment bounds.
Under positive homogeneity, scaling geometry, weights and G by t > 0 leaves them unchanged.
-/

module

public import P.Auxiliary.W.WeightedPlanarTensorCalculus
public import P.Auxiliary.E.EquivariantCoordinateValueGain
import P.Auxiliary.W.WeightedValuationBoundsByAmplification
import P.Auxiliary.G.GadgetSubstitutionValueSandwich
import P.Auxiliary.C.ColorClassExponentialSumBound

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)

def IsVerticalReflection (F F' : Flat) : Prop := ∀ x : LabeledTensor EuclideanPlane, F'.val x = F.val { x with y := fun v => reflectY (x.y v) }

def WeightedTensor.LabelsAgreeOnSupport (a : WeightedTensor) {M : Type} (S : Finset a.V) (c : ∀ v, a.X v → M) : Prop :=
  ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

namespace WeightedTensor
variable (F : Flat) {G : ℝ} {a b c : WeightedTensor}

theorem ex_nonneg (G : ℝ) (a : WeightedTensor) : 0 ≤ a.ex F G := by
  unfold ex
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem ex_eq_exp_of_ne_zero (G : ℝ) (h : a.T ≠ 0) : a.ex F G = Real.exp (a.eval3 F / G) := ite_eq_right h
theorem ex_eq_zero_of_eq_zero (G : ℝ) (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

theorem ex_le_mul_exp_of_value_le_add (hG : 0 < G) {s : ℝ} (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.eval3 F ≤ b.eval3 F + s) :
    a.ex F G ≤ b.ex F G * Real.exp (s / G) := by
  by_cases h0 : a.T = 0
  · exact (ex_eq_zero_of_eq_zero F G h0).trans_le (mul_nonneg (ex_nonneg F G b) (Real.exp_pos _).le)
  · rw [ex_eq_exp_of_ne_zero F G h0, ex_eq_exp_of_ne_zero F G (h h0).1, ← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h h0).2 hG.le)

theorem ex_le_of_value_le (hG : 0 < G) (h : a.T ≠ 0 → b.T ≠ 0 ∧ a.eval3 F ≤ b.eval3 F) : a.ex F G ≤ b.ex F G := by
  simpa using ex_le_mul_exp_of_value_le_add F hG (s := 0) (by simpa using h)

theorem ex_pos_of_ne_zero (G : ℝ) (h : a.T ≠ 0) : 0 < a.ex F G := (Real.exp_pos _).trans_eq (ex_eq_exp_of_ne_zero F G h).symm
theorem ex_change_scale (hG : 0 < G) {G' : ℝ} (hG' : 0 < G') (a : WeightedTensor) : a.ex F G' = a.ex F G ^ (G / G') := by
  by_cases h0 : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G h0, ex_eq_zero_of_eq_zero F G' h0, Real.zero_rpow (div_pos hG hG').ne']
  · rw [ex_eq_exp_of_ne_zero F G h0, ex_eq_exp_of_ne_zero F G' h0, ← Real.exp_mul, div_mul_div_cancel₀ hG.ne']

theorem value_up (a : WeightedTensor) (c : ℝ) : (a.up c).eval3 F = a.eval3 F + c := (add_assoc ..).symm
theorem ex_up (a : WeightedTensor) (c : ℝ) : (a.up c).ex F G = Real.exp (c / G) * a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G h0, ex_eq_zero_of_eq_zero F G (a := a.up c) h0, mul_zero]
  · rw [ex_eq_exp_of_ne_zero F G h0, ex_eq_exp_of_ne_zero F G (a := a.up c) h0, value_up, add_div, Real.exp_add, mul_comm]

theorem Reaches.refl2 (a : WeightedTensor) : a.Reaches a := Relation.ReflTransGen.refl
theorem Reaches.trans (h : a.Reaches b) (h' : b.Reaches c) : a.Reaches c := Relation.ReflTransGen.trans h h'
theorem ForwardStep.reaches (h : a.ForwardStep b) : a.Reaches b := Relation.ReflTransGen.single h

theorem Reaches.of_local_factorization (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.totalWeight z ≤ b.totalWeight fun v => r v (z (h v))) : a.Reaches b :=
  ForwardStep.reaches (StackedPowers.ForwardStep.of_local_factorization h hy f r hT hw)
theorem Reaches.value_le (h : a.Reaches b) (h0 : a.T ≠ 0) : a.eval3 F ≤ b.eval3 F := StackedPowers.Reaches.value_le F h h0
theorem Reaches.ex_le (h : a.Reaches b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_le_of_value_le F hG fun h0 => ⟨StackedPowers.Reaches.ne_zero_of_ne_zero h h0, StackedPowers.Reaches.value_le F h h0⟩
theorem PolynomialForwardStep.ex_le (h : a.PolynomialForwardStep b) (hG : 0 < G) : a.ex F G ≤ b.ex F G :=
  ex_le_of_value_le F hG fun h0 => ⟨StackedPowers.PolynomialForwardStep.ne_zero_of_ne_zero h h0, StackedPowers.PolynomialForwardStep.value_le F h h0⟩

theorem value_mul (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).eval3 F = a.eval3 F + b.eval3 F := StackedPowers.value_mul F ha hb
theorem ex_mul (a b : WeightedTensor) : (a.mul b).ex F G = a.ex F G * b.ex F G := by
  by_cases ha : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G ha, zero_mul]
    exact ex_eq_zero_of_eq_zero F G (funext fun _ => mul_eq_zero_of_left (congrFun ha _) _)
  by_cases hb : b.T = 0
  · rw [ex_eq_zero_of_eq_zero F G hb, mul_zero]
    exact ex_eq_zero_of_eq_zero F G (funext fun _ => mul_eq_zero_of_right _ (congrFun hb _))
  rw [ex_eq_exp_of_ne_zero F G ha, ex_eq_exp_of_ne_zero F G hb, ex_eq_exp_of_ne_zero F G (StackedPowers.mul_tensor_ne_zero ha hb), value_mul F ha hb, add_div,
    Real.exp_add]

theorem value_diagonal {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → EuclideanPlane) :
    (diagonalTensor M y).eval3 F = halfSupportIntegral y * Real.log (Fintype.card M) := by
  classical
  have hT : (diagonalTensor M y).T = diagonalIndicator (A := M) univ := funext fun z : V → M => by
    by_cases h : ∀ u v, z u = z v
    · exact (ite_eq_left h).trans (ite_eq_left fun u _ v _ => h u v).symm
    · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun u v => h' u (mem_univ u) v (mem_univ v)).symm
  rw [← StackedPowers.g_eq_half_support_integral F, ← F.val_diagonal_univ, ← ofFlat_val, ← WeightedValuationBounds.weighted_zero_eq_val _ (diagonal_ne_zero _)]
  exact (add_zero _).trans (congrArg (fun T => (ofFlat F.toTensorValuation y).weightedValue (X := fun _ => M) T 0) hT)

theorem ex_sum_le {ι : Type} [Fintype ι] (a : WeightedTensor) (T : ι → (∀ v, a.X v) → ℚ) (hG : 0 < G) (h : halfSupportIntegral a.y ≤ G) :
    (a.withTensor2 (∑ i, T i)).ex F G ≤ ∑ i, (a.withTensor2 (T i)).ex F G := by
  classical
  by_cases h0 : ∑ i, T i = 0
  · exact (ex_eq_zero_of_eq_zero F G (a := a.withTensor2 _) h0).trans_le (sum_nonneg fun _ _ => ex_nonneg ..)
  have h1 := mul_le_mul_of_nonneg_right
    ((ofFlat F.toTensorValuation a.y).exp_weighted_sum_le T a.wt ((StackedPowers.g_eq_half_support_integral F a.y).trans_le h) hG h0) (Real.exp_pos (a.w0 / G)).le
  rw [← Real.exp_add, ← add_div, sum_mul, sum_filter] at h1
  refine (ex_eq_exp_of_ne_zero F G (a := a.withTensor2 _) h0).trans_le (h1.trans_eq (sum_congr rfl fun i _ => ?_))
  split_ifs with hi
  · rw [← Real.exp_add, ← add_div]
    exact (ex_eq_exp_of_ne_zero F G (a := a.withTensor2 _) hi).symm
  · exact (ex_eq_zero_of_eq_zero F G (a := a.withTensor2 _) (not_not.1 hi)).symm

open Classical in
theorem sum_ex_label_slices_le {M : Type} [Fintype M] (a : WeightedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.LabelsAgreeOnSupport S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (hG : 0 < G) (h : G ≤ halfSupportIntegral fun v : S => a.y v) :
    ∑ m, (a.withTensor2 fun x => if c v₀ (x v₀) = m then a.T x else 0).ex F G ≤ a.ex F G := by
  set T : M → (∀ v, a.X v) → ℚ := fun m x => if c v₀ (x v₀) = m then a.T x else 0 with hT
  by_cases h0 : a.T = 0
  · refine (sum_eq_zero fun m _ => ex_eq_zero_of_eq_zero F G (funext fun x => ?_)).trans_le (ex_nonneg ..)
    exact (ite_congr rfl (fun _ => congrFun h0 x) fun _ => rfl).trans (ite_self _)
  rw [ex_eq_exp_of_ne_zero F G h0, ← Fintype.sum_subtype_add_sum_subtype (T · ≠ 0),
    sum_eq_zero (s := (univ : Finset {m // ¬T m ≠ 0})) fun m _ => ex_eq_zero_of_eq_zero F G (not_not.1 m.2), add_zero]
  exact (sum_congr rfl fun m _ => ex_eq_exp_of_ne_zero F G m.2).trans_le
    (StackedPowers.sum_exp_restricted_value_le F a S c hc h₀ hG h (fun m : {m // T m ≠ 0} => m.1) (fun m => m.2) Subtype.val_injective)

theorem ex_copy_label_le {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor) (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : a.LabelsAgreeOnSupport S c) {v₀ : a.V} (h₀ : v₀ ∈ S) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (a.attachCopies v₀ (c v₀) q).ex F G ≤ a.ex F G *
      Real.exp ((halfSupportIntegral (Sum.elim (fun v : S => a.y v) q) - halfSupportIntegral fun v : S => a.y v) * Real.log (Fintype.card M) / G) :=
  ex_le_mul_exp_of_value_le_add F hG fun h => by
    classical
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    have h0 : a.T ≠ 0 := Function.ne_iff.2 ⟨_, (ite_ne_right_iff.1 hz).2⟩
    exact ⟨h0, StackedPowers.copyExtension_value_le F a v₀ q c h0 S hc h₀⟩

theorem forward_to_copy_label {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M)
    (q : Q → EuclideanPlane) : a.Reaches (a.attachCopies v₀ c q) := ForwardStep.reaches (StackedPowers.step_to_copyExtension a v₀ c q)

theorem le_ex_copy_label_of_transitive {Γ M Q : Type} [Group Γ] [Fintype M] [MulAction Γ M] [MulAction.IsPretransitive Γ M] [Fintype Q]
    [DecidableEq Q] (a : WeightedTensor) (ρ : ∀ v, Γ →* Equiv.Perm (a.X v)) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
    (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x) (v₀ : a.V) (c : a.X v₀ → M) (hc : ∀ g x, c (ρ v₀ g x) = g • c x)
    (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) / G) ≤
      (a.attachCopies v₀ c q).ex F G := by
  rw [mul_comm, ← ex_up]
  refine ex_le_of_value_le F hG fun h0 => ⟨StackedPowers.ForwardStep.ne_zero_of_ne_zero (StackedPowers.step_to_copyExtension ..) h0, ?_⟩
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨c', rfl⟩ : ∃ c' : ∀ v, a.X v → M, c' v₀ = c :=
    ⟨Function.update (fun _ _ => c (x v₀)) v₀ c, Function.update_self ..⟩
  exact (value_up ..).trans_le (StackedPowers.copyExtension_value_ge F a v₀ q c' ρ h0 hT hw hc)

theorem ex_add_weight_le_ex_attach {M : Type} [Fintype M] (a : WeightedTensor) (v₀ : a.V) (c : a.X v₀ → M) (Y : M → WeightedTensor)
    (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.addWeightAt v₀ fun x => (Y (c x)).eval3 F).ex F G ≤ (a.attachFamily v₀ c Y).ex F G :=
  ex_le_of_value_le F hG fun h0 => ⟨StackedPowers.substitute_tensor_ne_zero v₀ c h0 hY, StackedPowers.addWeight_value_le_substitute F v₀ c h0 hY⟩

open Classical in
theorem ex_attach_le_ex_add_weight_mul {M : Type} [Fintype M] (a : WeightedTensor) (S : Finset a.V) (c : ∀ v, a.X v → M) (hc : a.LabelsAgreeOnSupport S c)
    {v₀ : a.V} (h₀ : v₀ ∈ S) (Y : M → WeightedTensor) (hY : ∀ m, (Y m).T ≠ 0) (hG : 0 < G) :
    (a.attachFamily v₀ (c v₀) Y).ex F G ≤ (a.addWeightAt v₀ fun x => (Y (c v₀ x)).eval3 F).ex F G *
      Real.exp ((halfSupportIntegral (Sum.elim (fun v : S => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) - halfSupportIntegral fun v : S => a.y v) *
        Real.log (Fintype.card M) / G) := by
  refine le_trans ?_ (ex_copy_label_le F (a.addWeightAt v₀ fun x => (Y (c v₀ x)).eval3 F) S c hc h₀ _ hG)
  refine le_trans (ex_le_of_value_le F hG fun h => ?_) ((StackedPowers.copy_addWeight_comm_step v₀ (c v₀) _ _).reaches.ex_le F hG)
  have h0 : a.T ≠ 0 := fun h0 => h (funext fun _ => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := StackedPowers.ForwardStep.ne_zero_of_ne_zero (StackedPowers.step_to_copyExtension a v₀ (c v₀) fun p : Σ m, (Y m).V => (Y p.1).y p.2) h0
  exact ⟨h1, StackedPowers.substitute_value_le_gadgetCopy F v₀ (c v₀) h0 hY⟩

theorem ex_log_convex (a : WeightedTensor) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hG : 0 < G) :
    (a.withGeometry ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).ex F G ≤
      (a.withGeometry y w c).ex F G ^ (1 - θ) * (a.withGeometry y' w' c').ex F G ^ θ := by
  by_cases h0 : a.T = 0
  · exact (ite_eq_left h0).trans_le
      (mul_nonneg (Real.rpow_nonneg (ex_nonneg ..) _) (Real.rpow_nonneg (ex_nonneg ..) _))
  have h := (weighted_val_joint_convex F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) (sub_nonneg.2 hθ.2) hθ.1
    (sub_add_cancel ..)
  have hex (y w c) : (a.withGeometry y w c).ex F G = Real.exp (((ofFlat F.toTensorValuation y).weightedValue a.T w + c) / G) := ite_eq_right h0
  rw [hex, hex, hex, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ((add_le_add_left h _).trans_eq ?_) hG.le)
  simp only [smul_eq_mul]
  ring

theorem value_scale (hF : F.PositivelyHomogeneous) (a : WeightedTensor) {t : ℝ} (ht : 0 ≤ t) : (a.scaleGeometryAndWeights t).eval3 F = t * a.eval3 F :=
  (congrArg (· + t * a.w0) (weighted_val_nonneg_smul F hF a.y a.wt ht)).trans (mul_add ..).symm
theorem ex_scale (hF : F.PositivelyHomogeneous) (a : WeightedTensor) {t : ℝ} (ht : 0 < t) : (a.scaleGeometryAndWeights t).ex F (t * G) = a.ex F G := by
  by_cases h0 : a.T = 0
  · rw [ex_eq_zero_of_eq_zero F G h0, ex_eq_zero_of_eq_zero F _ (a := a.scaleGeometryAndWeights t) h0]
  · rw [ex_eq_exp_of_ne_zero F G h0, ex_eq_exp_of_ne_zero F _ (a := a.scaleGeometryAndWeights t) h0, value_scale F hF a ht.le, mul_div_mul_left _ _ ht.ne']

theorem value_shift (a : WeightedTensor) (h : a.T ≠ 0) (c : EuclideanPlane) : (a.shift c).eval3 F = a.eval3 F :=
  have _ := h
  congrArg (· + a.w0) (weighted_val_translate F a.y a.wt c)

theorem value_reflected {F F' : Flat} (h : IsVerticalReflection F F') (a : WeightedTensor) : a.eval3 F' = a.reflect2.eval3 F := by
  have h1 (n : ℕ) (R : (∀ v, Fin n → a.X v) → ℚ) : F'.val (mkLabeled R a.y) = F.val (mkLabeled R fun v => reflectY (a.y v)) := h _
  change _ = (ofFlat F.toTensorValuation fun v => reflectY (a.y v)).weightedValue a.T a.wt + a.w0
  simp only [eval3, WeightedValuationBounds.weightedValue, ofFlat_val, h1]
end WeightedTensor

theorem exists_homogeneous_reflection (F : Flat) (h : F.PositivelyHomogeneous) : ∃ F' : Flat, F'.PositivelyHomogeneous ∧ IsVerticalReflection F F' := exists_flat_reflect_y F h
theorem IsVerticalReflection.symm {F F' : Flat} (h : IsVerticalReflection F F') : IsVerticalReflection F' F := fun x => by
  have h2 (p : EuclideanPlane) : reflectY (reflectY p) = p := by
    ext i
    fin_cases i <;> simp [reflectY]
  simp only [h _, h2]

end AuxiliaryTheory.PlanarValuation
