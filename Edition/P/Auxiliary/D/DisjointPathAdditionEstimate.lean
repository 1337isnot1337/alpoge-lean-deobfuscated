/- Reading edition
Combines permutation invariance, logarithmic multiplicity estimates, and approximate
additivity of path integrals to bound the change in weighted value when adding a disjoint
adapted path.
-/

module

public import P.Auxiliary.P.PartitionPathProductWeightShift
public import P.Auxiliary.B.BalancedWordSplittingAndCounting
public import P.Auxiliary.L.LocalPartitionPathClosure

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset BinaryIndex} {j : ℕ} {L : ℝ}

private theorem shifted_step_perm_eq_iff (Y : CoordIndex BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : CMFieldProperties2 I j) :
    (g • ω).component2 Y = (g • ω').component2 Y ↔ ω.component2 Y = ω'.component2 Y := by
  rw [CMFieldProperties2.class_word_smul, CMFieldProperties2.class_word_smul]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem product_rel_iff_add_path_rel (h : I ⊆ J) (h' : I' ⊆ J) (hIndexJ : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → PartitionPath BinaryIndex} {x' : PartitionPath BinaryIndex} (hx : ∀ i, (x i).Adapted2 I) (hx' : x'.Adapted2 I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : CMFieldProperties2 J j) :
    productPathRelations (pathRelations x I E j) x' I' j q (g • a.upper_companion h, g' • a.upper_companion h') (g • b.upper_companion h, g' • b.upper_companion h') ↔
      pathRelations (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => CMFieldProperties2.split_injective h h' hIndexJ (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((shifted_step_perm_eq_iff ..).and (shifted_step_perm_eq_iff ..)).trans
      ((CMFieldProperties2.shifted_step_inf_eq_iff h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem log_bounds_of_relative_error {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hTwoDiv : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have hLogLower2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem exists_path_integral_add_error (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : OrderedLevels E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : PartitionPath BinaryIndex, Local2 (I ∪ I') E x → Local2 (I ∪ I') E x' →
      x.Adapted2 I → x'.Adapted2 I' → scaledPathLogCount (x.add x') (I ∪ I') j ≤ scaledPathLogCount x I j + scaledPathLogCount x' I' j ∧
        scaledPathLogCount x I j + scaledPathLogCount x' I' j ≤ scaledPathLogCount (x.add x') (I ∪ I') j + K * (dyadicScale j * (j + 1)) := by
  obtain ⟨C, hC⟩ := log_image_inf_bounds I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.nonneg2 (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : PartitionPath BinaryIndex} (hy : Local2 (I ∪ I') E y) := scaled_path_log_count_eq_sum hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hStepNonneg (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have hCAtSucc (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have hAddEqInf (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ dyadicScale j / 2 := by have := variance_nonneg2 j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (dyadicScale j * (j + 1)) =
      dyadicScale j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.sum_gaps_eq_last]
    ring
  simp only [hsum (local_add hx hx'), hsum hx, hsum hx', hK, hAddEqInf, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hCAtSucc α).1 (hStepNonneg α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((hCAtSucc α).2.trans ?_) (hStepNonneg α)) hw⟩
  gcongr
  exact le_abs_self C

theorem exists_disjoint_path_value_error [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → PartitionPath BinaryIndex} {x' : PartitionPath BinaryIndex}
    (hx : ∀ i, Local2 (I ∪ I') E (x i)) (hx' : Local2 (I ∪ I') E x') (h : ∀ i, (x i).Adapted2 I) (h' : x'.Adapted2 I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : ValueContext ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → HasPlanarSupportWeights C.φ j L →
      |(C.relationValue (pathRelations (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - scaledPathLogCount ((x i).add x') (I ∪ I') j) -
        C.relationValue (pathRelations x I E j) fun i => β i - scaledPathLogCount (x i) I j + L * (logBalancedWordCount (I ∪ I') j - logBalancedWordCount I j)| ≤
      L * (2 / 2 ^ j) + K * (dyadicScale j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := exists_lp_isometry_of_opposite_pairs hx'.2.2.1
  obtain ⟨K, hK, hKBound⟩ := exists_path_integral_add_error hd he
  obtain ⟨c, hc⟩ := exists_nearly_uniform_split_cover (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.nonneg2 _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (BinaryAssignment I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, hCount⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have hCardLeft : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have hCardRight : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := CMFieldProperties2.nonempty_of_card_le2 hj'
  have := CMFieldProperties2.nonempty_of_card_le2 hCardLeft
  have := CMFieldProperties2.nonempty_of_card_le2 hCardRight
  have hw := variance_nonneg2 j
  have hCountInstance := hCount (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le hCountInstance.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (hCountInstance.1.trans hCountInstance.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset BinaryIndex) [Nonempty (CMFieldProperties2 I j)] : (0 : ℝ) < Fintype.card (CMFieldProperties2 I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨hLogLower, hLogUpper⟩ := log_bounds_of_relative_error hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← logBalancedWordCount, ← logBalancedWordCount, ← logBalancedWordCount] at hLogLower hLogUpper
  have hLogMNonneg : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have hLogMLe : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have hScaledLogLe : Y * dyadicScale j * Real.log m ≤ Y * c * (dyadicScale j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left hLogMLe (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.univ_weight_le he hL) hLogMNonneg
  have hbase := mul_le_mul_of_nonneg_right (hC.enlarged_size_le_seventh_power he) hLogMNonneg
  have hMulLeft := mul_le_mul_of_nonneg_left hLogLower hL.le
  have hMulRight2 := mul_le_mul_of_nonneg_left hLogUpper hL.le
  have hτ := fun c => product_rel_iff_add_path_rel subset_union_left subset_union_right subset_rfl he.scaled_adjoint_product_nonneg h h' (g c).1 (g c).2
  have ht' (a b) (hab : productPathRelations (pathRelations x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have hCountLower := C.value_le_of_multiplicity_lower_bound _ hτ ht' hlo (fun p => by convert (hCount p.1 p.2).1)
    fun i => β i - scaledPathLogCount ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have hCountUpper := C.value_le_of_multiplicity_upper_bound _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (hCount p.1 p.2).2)
    fun i => β i - scaledPathLogCount ((x i).add x') (I ∪ I') j - C.φ.g (booleanVertices E) * Real.log m
  obtain ⟨γ, hγ, hPathWeight, hWeightShift⟩ := C.exists_product_path_weight_shift (pathRelations x I E j) hC he hL hx'.1 hx'.2.2 hCardRight
  simp only [sub_add_cancel, hγ, hC.boolean_vertices he hL] at hCountLower hCountUpper
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (dyadicScale j * (j + 1)) := by positivity
  have hScaledBoundNonneg : 0 ≤ Y * c * (dyadicScale j * (j + 1)) := by positivity
  have hLogTermNonneg : 0 ≤ Y ^ 2 * Real.log (Fintype.card (BinaryAssignment I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨hCountUpper.trans (C.relation_value_le_add_of_weights _ (by linarith) fun i => ?_),
    (C.relation_value_le_add_of_weights _ (by linarith) fun i => ?_).trans (add_le_add_left hCountLower _)⟩
  · linarith [(hKBound j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(hKBound j hj' _ _ (hx i) hx' (h i) h').1]

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
