/- Reading edition
Proves a midpoint step estimate along a segment for labeled tensor extensions under a
symmetry hypothesis, using tensor powers to scale away the logarithmic error terms.
-/

module

public import P.Auxiliary.L.LabelCopyTensorConstructionsPart2
import P.Auxiliary.T.TransitiveActionCoveringBounds
import P.Auxiliary.R.RealGrowthAndStepLemmas
import P.Auxiliary.D.DoubledLabelIndicatorBoundsPart2
import P.Auxiliary.R.RestrictedLabelCopyLowerBoundsPart2
import P.Auxiliary.L.LabelExtensionConvexComparisonsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Nonempty I] [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → EuclideanPlane} {a p b : EuclideanPlane}

theorem midpoint_val_bound_with_error (hG : HasLabelSymmetry G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ}
    (hR : Fintype.card I < 2 ^ R) :
    (F.g (extendLabels p y) - F.g (extendLabels a y)) * Real.log (Fintype.card I) -
        (F.g (extendLabels p y) * Real.log 2 + 2 * F.g (extendLabels p y) * Real.log R) ≤
      F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) -
        F.val (mkLabeled (copyLabel T u c) (extendLabels p y)) := by
  obtain ⟨m, w, A, hmSpec, hwSpec, hA, hinj⟩ := exists_large_sets_injective_smul G I
  have hm : 0 < m := by have := Fintype.card_pos (α := I); omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hMemImage := (convexOn_val_extend_labels F (frobeniusRootMatrix w T u c) (extendLabels p y)).2 (Set.mem_univ a)
    (Set.mem_univ b) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [← mid, smul_eq_mul] at hMemImage
  have hmid := le_val_twisted_copy_of_injective F.toTensorValuation w u c y p A hinj fun j =>
    copy_label_large_subset_bound F.toTensorValuation u c hG h0 (hA j) hR (extendLabels p y)
  have h1 := val_twisted_copy_le_of_outer_label F.toTensorValuation w T u c y a p
  have h2 := val_twisted_copy_le_of_symmetry F.toTensorValuation w T u c y b p hG
  have h3 := val_extend_twice_le_of_mem_segment T u c F ha
  have h4 := val_extend_twice_swap_le T u c F.toTensorValuation y b p
  have h5 := val_extend_twice_le_of_mem_segment T u c F hp
  rw [Fintype.card_fin] at h1 h2 hmid
  have l1 : Real.log m ≤ Real.log (Fintype.card I) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hwSpec)
  have hLogCardLe : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hmSpec)
  nlinarith [mul_le_mul_of_nonneg_left l1 (F.g_nonneg2 (extendLabels a y)),
    mul_le_mul_of_nonneg_left hLogCardLe (F.g_nonneg2 (extendLabels p y))]

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem HasLabelSymmetry.scale2 (hG : HasLabelSymmetry G T u c) (k : ℕ) :
    HasLabelSymmetry (Fin k → G) (scale2 k T) u fun (x : Fin k → X) n => c (x n) := by
  intro g
  choose r hr hc using fun n => hG (g n)
  exact ⟨fun v x n => r n v (x n), fun x => Fintype.prod_congr _ _ fun n => hr n _,
    fun x => funext fun n => hc n (x n)⟩

omit [Nonempty I] in
theorem val_copy_label_tensor_pow (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → EuclideanPlane) (k : ℕ) :
    F.val (mkLabeled (copyLabel (scale2 k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (mkLabeled (copyLabel T u c) y') := by
  rw [← F.pow]
  refine (F.congr (Equivalent.of_equiv3 (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    fun x => ?_) y').symm
  simp [scale2, copyLabel, Finset.prod_ite_zero, funext_iff]

theorem exists_power_series_correction (hG : HasLabelSymmetry G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p)
    (hp : p ∈ segment ℝ (y u) b) (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (extendLabels p y) - F.g (extendLabels a y)) * Real.log (Fintype.card I) ≤
      F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) -
        F.val (mkLabeled (copyLabel T u c) (extendLabels p y)) := by
  have gp := F.g_nonneg2 (extendLabels p y)
  suffices h : (F.g (extendLabels p y) - F.g (extendLabels a y)) * Real.log (Fintype.card I) -
      (F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) -
        F.val (mkLabeled (copyLabel T u c) (extendLabels p y))) ≤ 0 by linarith
  refine nonpos_of_mul_le_add_log (C := F.g (extendLabels p y) * (Real.log 2 + 2 * Real.log (Fintype.card I)))
    (D := 2 * F.g (extendLabels p y)) fun k hk => ?_
  have : MulAction.IsPretransitive (Fin k → G) (Fin k → I) :=
    ⟨fun x z => ⟨fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose,
      funext fun n => (MulAction.exists_smul_eq G (x n) (z n)).choose_spec⟩⟩
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := midpoint_val_bound_with_error F (hG.scale2 k) (tensorPow_ne_zero h0 k) ha hp mid hR
  rw [val_copy_label_tensor_pow, val_copy_label_tensor_pow, Fintype.card_fun, Fintype.card_fin] at this
  push_cast at this
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at this
  nlinarith

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
