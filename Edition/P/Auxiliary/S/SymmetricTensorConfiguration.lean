/- Reading edition
Defines a symmetric configuration tensor with a selected index, top tuple and copies,
computes its entries and weights, and bounds its value under position changes, convex
combinations and stacked diagonal pairs.
-/

module

public import P.Auxiliary.B.BreakpointConfigsAndProductUltrafilters
public import P.Auxiliary.W.WeightedTensorValueBasics

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.CoordinateSplitting2
open Flat (halfSupportIntegral)

variable (F : Flat) {A : Type} [Fintype A] (c u : Compatibility A) (n : ℕ) (l : ℝ) (q : EuclideanPlane)

def sym : WeightedTensor :=
  { diagonalPair 0 (selectionConfig c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev indexVertex : (sym c u n l q).V := .inl (.inl false)

section indeterminateValues2
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def stepIndex : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def exists_scaled_trace_projection (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def rightAssignment (v : u.L) : u.X v := z (.inr v)

theorem sym_tensor_eq_product : (sym c u n l q).T z =
    u.T (top z (stepIndex z)) (rightAssignment z) * ∏ p, c.T (top z ((stepIndex z).succAbove p)) (exists_scaled_trace_projection z p) := by
  refine (diagonal_pair_tensor_eq_sum 0 (selectionConfig c n 0 0) u z).trans ?_
  simp only [selectionConfig, ite_eq_rat_indicator_mul, mul_assoc, sum_indicator_eq_mul_rev]
  exact mul_comm _ _

theorem sym_weight_eq_sum : (sym c u n l q).UpperStack z = u.UpperStack (rightAssignment z) + ∑ p, c.UpperStack (exists_scaled_trace_projection z p) := by
  refine (kernel_pair_upper_stack 0 (selectionConfig c n 0 0) u (fun β α => ratIndicator (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [Compatibility.UpperStack, selectionConfig, exists_scaled_trace_projection, Fintype.sum_prod_type, sum_add_distrib]
end indeterminateValues2

variable {c u} in
theorem sym_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h'
  refine Function.ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ => ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [sym_tensor_eq_product]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ => ?_)
  exact hx

theorem diagonal_pair_eq_sym (δ h : ℝ) : diagonalPair δ (selectionConfig c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine relabel_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [vertical_add, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem shift_diagonal_pair_eq_sym (δ h : ℝ) :
    (diagonalPair 0 (selectionConfig c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine relabel_congr (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [plane_zero_eq_zero, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [plane_zero_eq_zero, add_zero, vertical_add, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [plane_zero_eq_zero, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem sym_value_le_of_move_index (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : EuclideanPlane) :
    (sym c u n l q').eval3 F ≤ (sym c u n l q).eval3 F + dist q q' * Real.log (n + 1) := by
  refine (value_le_of_move_vertex F (sym c u n l q) (sym_tensor_ne_zero n l q hc hu) (indexVertex c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem sym_top_maps_to_product : (sym c u n l !₂[0, l]).Reaches ((diagonalPair l (Compatibility.basis2 A) u).mul (oppositeSideDelta l c n)) := by
  refine comparison_of_local_map (fun z v => match v with
    | .inl v => prependBasisAssignment l u (top z (stepIndex z)) (rightAssignment z) v
    | .inr v => stackLift l c (fun p => top z ((stepIndex z).succAbove p)) (exists_scaled_trace_projection z) v) ?_
    (fun z => (sym_tensor_eq_product z).trans (congrArg₂ (· * ·) (diagonal_tensor_canonical_lift l u _ _).symm (stack_tensor_lift_eq_prod l c n _ _).symm))
    fun z _ => by
      rw [StackedPowers.upper_stack_mul, sym_weight_eq_sum]
      exact (congrArg₂ (· + ·) (diagonal_weight_canonical_lift l u (top z (stepIndex z)) (rightAssignment z))
        (stack_weight_lift_eq_sum l c n (fun p => top z ((stepIndex z).succAbove p)) (exists_scaled_trace_projection z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (stepIndex x₁) = top x₂ (stepIndex x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((stepIndex x₁).succAbove p) = top x₂ ((stepIndex x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) => i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
theorem sym_top_value_le (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).eval3 F ≤
    (diagonalPair l (Compatibility.basis2 A) u).eval3 F + n * (diagonalPair l (Compatibility.basis2 A) c).eval3 F :=
  ((sym_top_maps_to_product c u n l).value_le F (sym_tensor_ne_zero n l _ hc hu)).trans_eq (by
    rw [WeightedTensor.value_mul F (identity_diagonal_tensor_ne_zero l hu) (diagonal_stack_tensor_ne_zero l n hc), diagonal_stack_value_eq_mul F l n hc])

abbrev symWithIndexCopies : WeightedTensor := (sym c c n l 0).diagonalColorTensor (M := Fin (n + 1)) (indexVertex c c n l 0) (fun i => i) c.d

abbrev augmentedScaleTensor : WeightedTensor := WeightedTensor.scaleParameter (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem copied_sym_maps_to_stack_product : (symWithIndexCopies c n l).Reaches ((augmentedScaleTensor c n).mul (oppositeSideDelta l c (n + 1))) := by
  classical
  let w (z : ∀ v, (symWithIndexCopies c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p => z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (symWithIndexCopies c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v => z (.inl (.inr v))) ∧
        ∀ p, w z (Fin.succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v => z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_same _ _ _,
      fun p => funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_succAbove _ _ _ _⟩
  refine comparison_of_local_map (fun z v => match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v => z (.inr v)
    | .inr v => stackLift l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z => ?_) fun z h0 => ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have hCoordEqAtV : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p => h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, hCoordEqAtV]
  · show (if _ then _ else _) = (if _ then _ else _) * (oppositeSideDelta l c (n + 1)).T (stackLift l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (stack_tensor_lift_eq_prod l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (sym_tensor_eq_product _).trans ?_
      rw [Fin.prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v => hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((WeightedTensor.upper_stack_attach_copies _ _ _ _ z).trans (sym_weight_eq_sum _)).trans
      (Eq.trans ?_ (StackedPowers.upper_stack_mul _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [augmentedScaleTensor, WeightedTensor.UpperStack, WeightedTensor.scaleParameter] : (augmentedScaleTensor c n).UpperStack _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (stack_weight_lift_eq_sum l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [Fin.sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

variable {c} in
theorem sym_origin_value_le (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.radius2 ≤ R) : (sym c c n l 0).eval3 F ≤
    (n + 1) * (diagonalPair l (Compatibility.basis2 A) c).eval3 F + Real.pi * R * Real.log (n + 1) := by
  have hRNonneg : 0 ≤ R := c.radius_nonneg.trans hR
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : halfSupportIntegral (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (halfSupport_le_of_close _ (fun _ => 0) hRNonneg ?_).trans_eq (by rw [halfSupport_const, zero_add])
    rintro (_ | v)
    · simpa using hRNonneg
    · simpa using (c.norm_le_radius v).trans hR
  have hTNeZero : (augmentedScaleTensor c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)), by simp [augmentedScaleTensor, WeightedTensor.scaleParameter]; exact one_ne_zero⟩
  have h1 := ((WeightedTensor.forward_to_copy_label (sym c c n l 0) (indexVertex c c n l 0) (fun i : Fin (n + 1) => i)
    c.d).trans (copied_sym_maps_to_stack_product c n l)).value_le F (sym_tensor_ne_zero n l 0 hc hc)
  rw [WeightedTensor.value_mul F hTNeZero (diagonal_stack_tensor_ne_zero l (n + 1) hc), WeightedTensor.value_diagonal F, diagonal_stack_value_eq_mul F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
theorem sym_value_le_interpolation (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.scale_transfer_props s) n l !₂[0, t * l]).eval3 F ≤
      s * (sym c c n l 0).eval3 F + t * (sym c (c.scale_transfer_props 0) n l !₂[0, l]).eval3 F := by
  refine le_of_eq_of_le (congrArg (WeightedTensor.eval3 F) (relabel_congr (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (value_convex F (sym c c n l 0) (sym_tensor_ne_zero n l 0 hc hc) _ (sym c (c.scale_transfer_props 0) n l !₂[0, l]).y _
      (sym c (c.scale_transfer_props 0) n l !₂[0, l]).wt _ (sym c (c.scale_transfer_props 0) n l !₂[0, l]).w0 hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : EuclideanPlane) + t • !₂[0, l]
      rw [smul_zero, zero_add, smul_vertical]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.w0 + s * c.w0 = s * (n * c.w0 + c.w0) + t * (n * c.w0 + 0 * c.w0)
    linear_combination (-(n * c.w0)) * hst

end AuxiliaryTheory.PlanarValuation.CoordinateSplitting2
