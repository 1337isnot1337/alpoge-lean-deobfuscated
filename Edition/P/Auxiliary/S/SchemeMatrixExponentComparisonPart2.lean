/- Reading edition
Builds a scheme tensor and a matrix-pair tensor from breakpoint data, shows both have
point expansions with matching weights, and combines these to compare their exponent
values up to an explicit exponential error.
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimitsPart2
public import P.Auxiliary.S.SchemeTensorsAndDimensionLimitsPart2
import P.Auxiliary.T.TaggedReflectionAndScalingPart2
import P.Auxiliary.M.MinimalBreakpointsAndDyadicScalePart2
import P.Auxiliary.P.PointExpansionReachabilityPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Interp

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ)
  (j : ℕ) (L : ℝ)

def schemeExpression : WeightedTensor where
  V := SchemeVertex E
  X _ := SchemeAlphabet ρ κ I j
  T := schemeTensor s I E j
  y := schemeLabels E j L
  wt := schemeWeights s I E j
  w0 := -(L * logBalancedWordCount I j)

def matrixExpression (E : κ → Finset ℝ) : WeightedTensor :=
  matrixPair L (fun _ : ρ => Compatibility.basis2 (CMFieldProperties2 I j)) (fun i => (breakpointConfig I j (s.x i) (E i)).up (s.β i))
    (s.v.map (↑))

private theorem scheme_has_point_expansion : HasPointExpansion2 (schemeExpression s I E j L) (fun p : ρ × κ × CMFieldProperties2 I j =>
    schemeAssignment s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := by
  intro z
  simp only [schemeExpression, schemeTensor, Fintype.sum_prod_type, ite_eq_rat_indicator_mul]

private theorem scheme_point_weight (r i ω) : (schemeExpression s I E j L).UpperStack (schemeAssignment s I E j r i ω) =
    s.β i - scaledPathLogCount (s.x i) I j - L * logBalancedWordCount I j := by
  refine congrArg (· + -(L * logBalancedWordCount I j)) (Fintype.sum_eq_single (Sum.inl false : SchemeVertex E) ?_)
  rintro ((_ | _) | _) hWitness <;> first | exact absurd rfl hWitness | rfl

private def matrixPoint (p : ρ × κ × CMFieldProperties2 I j) : ∀ v, (matrixExpression s I j L fun _ => E).X v :=
  Sum.rec (Compatibility.copyIndex (fun _ : ρ => Compatibility.basis2 (CMFieldProperties2 I j)) p.1 fun _ => p.2.2)
    (Compatibility.copyIndex (fun i => (breakpointConfig I j (s.x i) E).up (s.β i)) p.2.1
      (Option.rec p.2.2 fun e => p.2.2.component2 (s.x p.2.1 e)))

variable {s I E j L} in
private theorem matrix_point_row (r i ω) :
    matrixPoint s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω := by
  exact Compatibility.copy_index_same (a := fun _ : ρ => Compatibility.basis2 (CMFieldProperties2 I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem matrix_point_column_base (r i ω) :
    matrixPoint s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω := by
  exact Compatibility.copy_index_same (a := fun i => (breakpointConfig I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem matrix_point_column_level (r i ω) (e : E) :
    matrixPoint s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.component2 (s.x i e)) := by
  exact Compatibility.copy_index_same (a := fun i => (breakpointConfig I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem matrix_point_other_column (r ω) {i c} (h : c ≠ i) (l) :
    matrixPoint s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none := by
  exact Compatibility.copy_index_ne (a := fun i => (breakpointConfig I j (s.x i) E).up (s.β i)) _ h l

private theorem entry_eq_point_indicator {A : Type} {e : Compatibility A} {ψ} (h : Transfer2.IsDeterministic e ψ) (ω x) :
    e.T ω x = ratIndicator (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · subst hx
    rw [h.one, rat_indicator_of_true rfl]
  · rw [h.zero ω x hx, rat_indicator_of_false hx]

private theorem matrix_has_point_expansion :
    HasPointExpansion2 (matrixExpression s I j L fun _ => E) (matrixPoint s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) := by
  exact matrix_tensor_has_point_expansion (A := CMFieldProperties2 I j) L (fun _ => entry_eq_point_indicator (Transfer2.IsDeterministic.basis2 _))
    (fun i => entry_eq_point_indicator ((Transfer2.breakpointConfig_isDeterministic I j (s.x i) E).up (s.β i))) _

private theorem matrix_point_weight (p) : (matrixExpression s I j L fun _ => E).UpperStack (matrixPoint s I E j L p) =
    s.β p.2.1 - scaledPathLogCount (s.x p.2.1) I j - L * logBalancedWordCount I j := by
  refine (matrix_pair_upper_stack ..).trans ?_
  change _ - L * logBalancedWordCount I j = _
  congr 1
  refine (congrArg₂ (· + ·) (Compatibility.upper_stack_copy_index _) (Compatibility.upper_stack_copy_index _)).trans ?_
  simp [Compatibility.UpperStack, Compatibility.basis2, Compatibility.up, breakpointConfig, sub_eq_neg_add]

private theorem matrix_le_scheme : (matrixExpression s I j L fun _ => E).Reaches (schemeExpression s I E j L) := by
  refine (matrix_has_point_expansion s I E j L).commutant_bound_of_pow_sub (scheme_has_point_expansion s I E j L) ?_ fun p =>
    ((matrix_point_weight ..).trans (scheme_point_weight ..).symm).le
  rintro (l | l) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl true) (by cases l <;> exact (zero_add _).symm))
    cases Sum.inr.inj h1
    cases CMFieldProperties2.class_word_bot_injective h2
    rfl
  have hsrc (hl : (matrixExpression s I j L fun _ => E).y (.inr l) = 0) :
      matrixPoint s I E j L (r, i, ω) (.inr l) = matrixPoint s I E j L (r', i', ω') (.inr l) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inl false) hl.symm)
    cases Sum.inl.inj h1
    cases CMFieldProperties2.class_word_bot_injective h2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact hsrc rfl
  · exact hsrc rfl
  obtain ⟨h1, h2⟩ := Prod.mk.inj (h (.inr e) rfl)
  cases Sum.inl.inj h1
  by_cases hc : c = i
  · subst hc
    rw [matrix_point_column_level, matrix_point_column_level, h2]
  · exact (matrix_point_other_column r ω hc _).trans (matrix_point_other_column r' ω' hc _).symm

private theorem scheme_le_extended_matrix : (schemeExpression s I E j L).Reaches ((matrixExpression s I j L fun _ => E).diagonalColorTensor (M := κ)
    (.inr none) id fun e : E => !₂[e * dyadicScale j, 0]) := by
  refine (scheme_has_point_expansion s I E j L).commutant_bound_of_pow_sub ((matrix_has_point_expansion s I E j L).diagonalColorTensor _ _ _) ?_ fun p =>
    ((scheme_point_weight ..).trans ((WeightedTensor.upper_stack_attach_copies ..).trans (matrix_point_weight ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · cases (h (.inl (.inr none)) rfl : i = i')
    cases Option.some.inj <| (matrix_point_column_base r i ω).symm.trans <|
      (h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (matrix_point_column_base r' i ω')
    rfl
  · cases (h (.inl (.inl none)) (zero_add _) : r = r')
    cases Option.some.inj <| (matrix_point_row r i ω).symm.trans <|
      (h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (matrix_point_row r i' ω')
    rfl
  · cases (h (.inr e) rfl : i = i')
    exact Prod.ext rfl <| Option.some.inj <| (matrix_point_column_level r i ω e).symm.trans <|
      (h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (matrix_point_column_level r' i ω' e)

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem matrix_ex_le_scheme_ex (hE : ∀ i, IsBreakpointSet (s.x i) E) :
    (matrixExpression s I j L fun i => minimalBreakpoints (s.x i)).ex F L ≤ (schemeExpression s I E j L).ex F L := by
  have hp : (matrixExpression s I j L fun i => minimalBreakpoints (s.x i)).Reaches (matrixExpression s I j L fun _ => E) :=
    matrix_pair_mono (fun _ => Compatibility.Reaches.refl2 _) (fun i => (breakpointConfig_mono (breakpoints_subset (hE i))).up le_rfl) _
  exact (hp.trans (matrix_le_scheme s I E j L)).ex_le F hL

theorem scheme_ex_le_matrix_ex_mul_exp (hx : ∀ i, (s.x i).IsFinitelyAdapted) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R)
    (hR : ∀ e ∈ E, e * dyadicScale j ≤ R) :
    (schemeExpression s I E j L).ex F L ≤ (matrixExpression s I j L fun i => minimalBreakpoints (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e hValid11 hRefine2 using fun i => exists_bounded_refinement (I := I) (hx i) (breakpoints_valid_of_adapted (hx i)) hE hR
  have h₁ := WeightedTensor.ex_attach_copies_le F (M := κ) (matrixExpression s I j L fun _ => E) (.inr none) id
    (fun e : E => !₂[e * dyadicScale j, 0]) h0 (fun e => (dist_zero_right _).trans_le <| by
      rw [Transfer2.norm_vec_two_eq_abs, abs_of_pos (mul_pos (hE e e.2) (Transfer2.variance_pos j))]
      exact hR e e.2) hL
  have h₂ := ex_le_of_bounded F (s := L) hL h0
    (fun _ : ρ => (Compatibility.Reaches.refl2 (Compatibility.basis2 (CMFieldProperties2 I j))).toBoundedAttach R)
    (fun i => (hValid11 i).up (s.β i)) (s.v.map (↑))
  have h₃ := ex_le_of_refines F (s := L) hL
    (fun _ : ρ => (Compatibility.Reaches.refl2 (Compatibility.basis2 (CMFieldProperties2 I j))).toAttachRefinement)
    (fun i => (hRefine2 i).up (s.β i)) (s.v.map (↑))
  calc _ ≤ _ := (scheme_le_extended_matrix s I E j L).ex_le F hL
    _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem matrix_ex_eq_unit_scale (hF : F.PositivelyHomogeneous) (hx : ∀ i, (s.x i).IsFinitelyAdapted) :
    (matrixExpression s I j L fun i => minimalBreakpoints (s.x i)).ex F L =
      (matrixPair 1 (fun _ : ρ => (canonicalConfig I j PartitionPath.zeroPath).up (-0))
        (fun i => (canonicalConfig I j (shift3 (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  have hu (e : Compatibility (CMFieldProperties2 I j)) : e.up (-0) = e := by simp [Compatibility.up]
  rw [hu, matrixExpression, ← ex_matrix_pair_scale F hF ht, one_div_mul_cancel hL.ne']
  simp only [TaggedRankDuality.scale_up]
  refine WeightedTensor.ex_eq_of_mutual_reachability F 1 (matrix_pair_mono (fun _ => ?_) (fun i => ?_) _)
    (matrix_pair_mono (fun _ => ?_) (fun i => ?_) _)
  · exact (Compatibility.identity_scale_eqv_identity _).1.trans top_path_approximation_trivial.2
  · exact (approx_scaled_path_eqv (hx i) ht.le).2.up le_rfl
  · exact top_path_approximation_trivial.1.trans (Compatibility.identity_scale_eqv_identity _).2
  · exact (approx_scaled_path_eqv (hx i) ht.le).1.up le_rfl

end AuxiliaryTheory.PlanarValuation.Interp
