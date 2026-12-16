/- Reading edition
Defines path relations from partition paths and their products. Shows that taking the
product shifts the relation value by a constant γ bounded between explicit logarithmic
count terms.
-/

module

public import P.Auxiliary.O.OrderedLevelsHalfSupportPart2

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ} {L : ℝ}

def pathRelations (x : κ → PartitionPath BinaryIndex) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : RelationFamily κ E (CMFieldProperties2 I j)
  | none => ⊥
  | some q => Setoid.ker (CMFieldProperties2.component2 (x q.1 q.2))

def productPathRelations (R : RelationFamily κ E Ω) (x' : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) :
    RelationFamily κ E (Ω × CMFieldProperties2 I j) := fun q =>
  (R q).prod (pathRelations (fun _ => x') I E j q)

theorem log_size_mul_variance_sq_le (hj : #I ≤ j) :
    logBalancedWordCount I j * dyadicScale j ^ 2 ≤ 2 * Real.log (Fintype.card (BinaryAssignment I)) := by
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  have hc : Fintype.card (CMFieldProperties2 I j) ≤ Fintype.card (BinaryAssignment I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : CMFieldProperties2 I j => ω.1) fun _ _ h => Subtype.ext h).trans_eq
      (by simp)
  have hL : logBalancedWordCount I j ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (Fintype.card (BinaryAssignment I)) := by
    rw [logBalancedWordCount, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  rw [dyadicScale, Real.sq_sqrt (by positivity)]
  push_cast at hL
  calc logBalancedWordCount I j * (2 / 2 ^ j) ≤ 2 ^ j * Real.log (Fintype.card (BinaryAssignment I)) * (2 / 2 ^ j) := by gcongr
    _ = _ := by field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : PartitionPath BinaryIndex}

theorem exists_path_coordinate_equiv (he : OrderedLevels E n e) (hx : x'.IsPosAdapted) (hE : IsBreakpointSet x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : CMFieldProperties2 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', pathRelations (fun _ => x') I E j q ω ω' ↔
        ∀ k, relationVertex q ∈ verticesBelow E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * dyadicScale j / 2 * Real.log (N k) = scaledPathLogCount x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → ConfigPartition BinaryIndex := Fin.snoc (fun k => x' (e k)) ⊤
  have hYMonotone : Monotone Y := by
    intro a b hab
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, fr, hN, hfr⟩ := exists_partition_chain_coordinates hj Y hYMonotone
    (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl]; simp [Y, he.zero, h0 0 le_rfl])
    (by simp [Y])
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · change (⊥ : Setoid (CMFieldProperties2 I j)) ω ω' ↔ _
      simp only [Setoid.bot_def]
      rw [← fr.injective.eq_iff, funext_iff]
      simp [relationVertex, inl_mem_vertices_below]
    · obtain ⟨α, -, hα⟩ := mem_image.1 (show (a : ℝ) ∈ univ.image fun α : Fin n => e α.succ by
        rw [he.image]; exact a.2)
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change CMFieldProperties2.component2 (x' a) ω = CMFieldProperties2.component2 (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [relationVertex, inr_mem_vertices_below_iff, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => logClassWordCount (Y m) I j) (by simp [Y, log_class_word_count_top])
    rw [scaled_path_log_count_eq_sum ⟨I', hI⟩ e he.mono he.zero (by rw [he.image]; exact hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem ValueContext.exists_product_path_weight_shift (C : ValueContext ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : RelationFamily κ E Ω) (hC : HasPlanarSupportWeights C.φ j L) (he : OrderedLevels E n e) (hL : 0 < L) (hx : x'.IsPosAdapted)
    (hE : IsBreakpointSet x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.relationValue (productPathRelations R x' I j) β = C.relationValue R fun i => β i + γ) ∧
      L * logBalancedWordCount I j + scaledPathLogCount x' I j ≤ γ ∧
      γ ≤ L * logBalancedWordCount I j + scaledPathLogCount x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (BinaryAssignment I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := exists_path_coordinate_equiv (κ := κ) he hx hE hj
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  have : Nonempty (∀ k, Fin (N k)) := ⟨fr (Classical.arbitrary _)⟩
  have hN (k) : 0 < N k := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have hLogNNonneg (k) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hLogWordCountEqSum : logBalancedWordCount I j = ∑ k, Real.log (N k) := by
    rw [logBalancedWordCount, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  have hL' := hL.le
  refine ⟨∑ k, C.φ.g (verticesBelow E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.relation_value_eq_of_equiv ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (productPathRelations R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.relation_value_extend_family R N hN _ (fun _ => inl_mem_vertices_below _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ pathRelations (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp [hfr]
  · rw [hLogWordCountEqSum, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hC.level_weight_bounds he hL k).1 (hLogNNonneg k); linarith
  · have h1 : ∑ k, C.φ.g (verticesBelow E (e k)) * Real.log (N k) ≤
        L * logBalancedWordCount I j + scaledPathLogCount x' I j + (e (Fin.last n) * dyadicScale j) ^ 2 / (4 * L) * logBalancedWordCount I j := by
      rw [hLogWordCountEqSum, ← hsum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (hC.level_weight_bounds he hL k).2 (hLogNNonneg k); linarith
    refine h1.trans ?_
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (log_size_mul_variance_sq_le hj)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL'),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL')
        (Real.log_natCast_nonneg (Fintype.card (BinaryAssignment I)))]

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
