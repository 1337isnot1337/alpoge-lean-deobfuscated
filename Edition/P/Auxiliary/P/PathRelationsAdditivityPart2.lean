/- Reading edition
Compares relation values for sums of adapted partition paths over disjoint index sets with
the separate values. Bounds the discrepancy by error terms that vanish as j and L grow.
-/

module

public import P.Auxiliary.P.PathRelationsLogShiftPart2
public import P.Auxiliary.B.BalancedLabelingWordCountsPart2
public import P.Auxiliary.L.LocalPredicateClosurePart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset BinaryIndex} {j : ℕ} {L : ℝ}

private theorem shifted_step_perm_eq_iff (Y : ConfigPartition BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : CMFieldProperties2 I j) :
    (g • ω).component2 Y = (g • ω').component2 Y ↔ ω.component2 Y = ω'.component2 Y := by
  simp only [CMFieldProperties2.class_word_smul, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

private theorem product_rel_iff_add_path_rel (h : I ⊆ J) (h' : I' ⊆ J) (hIndexJ : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → PartitionPath BinaryIndex} {x' : PartitionPath BinaryIndex} (hx : ∀ i, (x i).AdaptedTo I) (hx' : x'.AdaptedTo I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : CMFieldProperties2 J j) :
    productPathRelations (pathRelations x I E j) x' I' j q (g • a.upper_companion h, g' • a.upper_companion h') (g • b.upper_companion h, g' • b.upper_companion h') ↔
      pathRelations (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => CMFieldProperties2.split_injective h h' hIndexJ
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      fun e => Prod.ext_iff.1 (congrArg (fun ω => (g • ω.upper_companion h, g' • ω.upper_companion h')) e)⟩
  · have ht : 0 < (t : ℝ) := hE t t.2
    show ((g • a.upper_companion h).component2 (x i t) = (g • b.upper_companion h).component2 (x i t) ∧
        (g' • a.upper_companion h').component2 (x' t) = (g' • b.upper_companion h').component2 (x' t)) ↔
      a.component2 ((x i).add x' t) = b.component2 ((x i).add x' t)
    rw [shifted_step_perm_eq_iff, shifted_step_perm_eq_iff, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      CMFieldProperties2.shifted_step_inf_eq_iff h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem log_bounds_of_relative_error {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := one_div_pos.2 (by linarith)
  have hOneSubInvKPos : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo : 0 < lo * B := (mul_pos (mul_pos hOneSubInvKPos hm) hA).trans_le h1
  have hInvOneSubBound : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ hOneSubInvKPos]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu)]
  have l1 := Real.one_sub_inv_le_log_of_pos hOneSubInvKPos
  have hLogOneAddBound := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (mul_pos (mul_pos hOneSubInvKPos hm) hA) h1
  have a2 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by rintro rfl; simp at hlo) hB.ne', Real.log_mul (mul_pos hOneSubInvKPos hm).ne' hA.ne',
    Real.log_mul hOneSubInvKPos.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (mul_pos hw0 hm).ne' hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  have e2 : (2 : ℝ) / k = 2 * (1 / k) := by ring
  constructor <;> linarith

private theorem exists_path_integral_add_error (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : OrderedLevels E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : PartitionPath BinaryIndex, Local2 (I ∪ I') E x →
      Local2 (I ∪ I') E x' → x.AdaptedTo I → x'.AdaptedTo I' →
        scaledPathLogCount (x.add x') (I ∪ I') j ≤ scaledPathLogCount x I j + scaledPathLogCount x' I' j ∧
        scaledPathLogCount x I j + scaledPathLogCount x' I' j ≤ scaledPathLogCount (x.add x') (I ∪ I') j + K * (dyadicScale j * (j + 1)) := by
  obtain ⟨C, hC⟩ := log_image_inf_bounds I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.nonneg2 (Fin.last n); positivity,
    fun j hj x x' hx hx' hxI hXPrimeOnI => ?_⟩
  have hS (y) (hy : Local2 (I ∪ I') E y) :=
    scaled_path_log_count_eq_sum hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) : 0 < e α.succ := (he.nonneg2 _).trans_lt (hs α)
  have := variance_nonneg2 j
  have hAddEqInfAtSucc (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have hComparisonAtSucc (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (hXPrimeOnI.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (local_add hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, hAddEqInfAtSucc α]
    exact mul_le_mul_of_nonneg_left (hComparisonAtSucc α).1 (sub_nonneg.2 (hs α).le)
  · have h3 : e (Fin.last n) * |C| / 2 * (dyadicScale j * (j + 1)) =
        dyadicScale j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
      rw [← sum_mul, he.sum_gaps_eq_last]; ring
    rw [h3, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, hAddEqInfAtSucc α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(hComparisonAtSucc α).2]

theorem exists_disjoint_path_value_error [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → PartitionPath BinaryIndex}
    {x' : PartitionPath BinaryIndex} (hx : ∀ i, Local2 (I ∪ I') E (x i)) (hx' : Local2 (I ∪ I') E x')
    (h : ∀ i, (x i).AdaptedTo I) (h' : x'.AdaptedTo I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : ValueContext ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      HasPlanarSupportWeights C.φ j L →
      |(C.relationValue (pathRelations (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - scaledPathLogCount ((x i).add x') (I ∪ I') j) -
        C.relationValue (pathRelations x I E j) fun i => β i - scaledPathLogCount (x i) I j + L * (logBalancedWordCount (I ∪ I') j - logBalancedWordCount I j)| ≤
      L * (2 / 2 ^ j) + K * (dyadicScale j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := exists_lp_isometry_of_opposite_pairs hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := exists_path_integral_add_error hd he
  obtain ⟨c, hc⟩ := exists_nearly_uniform_split_cover subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * Real.log (Fintype.card (BinaryAssignment I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have hRightCardLe := (card_le_card subset_union_right).trans hj'
  haveI := CMFieldProperties2.nonempty_of_card_le2 ((card_le_card subset_union_left).trans hj')
  haveI := CMFieldProperties2.nonempty_of_card_le2 hRightCardLe
  haveI := CMFieldProperties2.nonempty_of_card_le2 hj'
  obtain ⟨m, lo, hi, g, hLoNonneg, hMCardBound, h1, h2, hGSpec⟩ := hc j hj
  have hc0 := hGSpec (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := hLoNonneg.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  let τ := fun c (ω : CMFieldProperties2 (I ∪ I') j) =>
    ((g c).1 • ω.upper_companion subset_union_left, (g c).2 • ω.upper_companion subset_union_right)
  have hτ := fun c =>
    product_rel_iff_add_path_rel subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, hPathProduct, hWeightShift⟩ := C.exists_product_path_weight_shift (pathRelations x I E j) hC he hL hx'.1 hx'.2.2 hRightCardLe
  have lc := log_bounds_of_relative_error (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast hLoNonneg.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have hLogMLe : Real.log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 hMCardBound)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c), (by positivity : (0 : ℝ) ≤ c)]
  have hY := he.nonneg2 (Fin.last n)
  have := variance_nonneg2 j
  have := Real.log_natCast_nonneg (Fintype.card (BinaryAssignment I'))
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.value_le_of_multiplicity_upper_bound τ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (hGSpec a a').2)
      (fun i => β i - scaledPathLogCount ((x i).add x') (I ∪ I') j - L * Real.log m)
    simp only [hC.boolean_vertices he hL, sub_add_cancel, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.relation_value_le_add_of_weights _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.enlarged_size_le_seventh_power he) hLogMLe (Real.log_natCast_nonneg m) (by positivity)
    simp only [logBalancedWordCount] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have hComparisonAtTau := C.value_le_of_multiplicity_lower_bound τ hτ (fun _ _ => Prod.ext_iff.2) hLoNonneg
      (fun ⟨a, a'⟩ => by convert (hGSpec a a').1)
      (fun i => β i - scaledPathLogCount (x i) I j + L * (logBalancedWordCount (I ∪ I') j - logBalancedWordCount I j) - γ - L * Real.log lo)
    simp only [hC.boolean_vertices he hL, sub_add_cancel, hγ] at hComparisonAtTau
    refine sub_le_iff_le_add'.2 (hComparisonAtTau.trans (C.relation_value_le_add_of_weights _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.univ_weight_le he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (dyadicScale j * (j + 1)) + e (Fin.last n) ^ 2 * Real.log (Fintype.card (BinaryAssignment I')) / L :=
      by positivity
    simp only [logBalancedWordCount] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left hLogMLe (by positivity : 0 ≤ e (Fin.last n) * dyadicScale j)]

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
