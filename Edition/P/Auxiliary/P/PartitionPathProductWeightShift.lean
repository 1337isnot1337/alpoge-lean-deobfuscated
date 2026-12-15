/- Reading edition
Decomposes path relations into finite coordinates and bounds the uniform weight shift
induced by adjoining a partition path to an existing relation family.
-/

module

public import P.Auxiliary.O.OrderedLevelsAndSupportIntegrals

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ} {L : ℝ}

def pathRelations (x : κ → PartitionPath BinaryIndex) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : RelationFamily κ E (CMFieldProperties2 I j)
  | none => ⊥
  | some q => Setoid.ker (CMFieldProperties2.component2 (x q.1 q.2))

def productPathRelations (R : RelationFamily κ E Ω) (x' : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : RelationFamily κ E (Ω × CMFieldProperties2 I j) := fun q =>
  (R q).prod (pathRelations (fun _ => x') I E j q)

theorem product_path_relations_iff {R : RelationFamily κ E Ω} {x' : PartitionPath BinaryIndex} {q} {a b : Ω × CMFieldProperties2 I j} :
    productPathRelations R x' I j q a b ↔ R q a.1 b.1 ∧ pathRelations (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem log_size_mul_variance_sq_le (hj : #I ≤ j) : logBalancedWordCount I j * dyadicScale j ^ 2 ≤ 2 * Real.log (Fintype.card (BinaryAssignment I)) := by
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  have h1 : Fintype.card (CMFieldProperties2 I j) ≤ Fintype.card (BinaryAssignment I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : CMFieldProperties2 I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : logBalancedWordCount I j ≤ 2 ^ j * Real.log (Fintype.card (BinaryAssignment I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [dyadicScale, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : PartitionPath BinaryIndex}

theorem exists_path_coordinate_equiv (he : OrderedLevels E n e) (hx : x'.ImportedChain) (hE : IsBreakpointSet x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : CMFieldProperties2 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', pathRelations (fun _ => x') I E j q ω ω' ↔
        ∀ k, relationVertex q ∈ verticesBelow E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * dyadicScale j / 2 * Real.log (N k) = scaledPathLogCount x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → CoordIndex BinaryIndex := Fin.snoc (α := fun _ => CoordIndex BinaryIndex) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have hYMonotone : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ agreeOn I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := exists_partition_chain_coordinates hj Y hYMonotone h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (inl_mem_vertices_below _))⟩
    · obtain ⟨α, rfl⟩ := he.exists_succ_eq_of_mem ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (inr_mem_vertices_below_iff (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => logClassWordCount (Y m) I j) (by rw [hl, log_class_word_count_top])
    rw [scaled_path_log_count_eq_sum hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem ValueContext.exists_product_path_weight_shift (C : ValueContext ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : RelationFamily κ E Ω)
    (hC : HasPlanarSupportWeights C.φ j L) (he : OrderedLevels E n e) (hL : 0 < L) (hx : x'.ImportedChain) (hE : IsBreakpointSet x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.relationValue (productPathRelations R x' I j) β = C.relationValue R fun i => β i + γ) ∧ L * logBalancedWordCount I j + scaledPathLogCount x' I j ≤ γ ∧
      γ ≤ L * logBalancedWordCount I j + scaledPathLogCount x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (BinaryAssignment I)) / L := by
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  obtain ⟨N, fr, hfr, hA⟩ := exists_path_coordinate_equiv (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have hLogNNonneg (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : logBalancedWordCount I j = ∑ k, Real.log (N k) := by
    rw [logBalancedWordCount, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (verticesBelow E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.relation_value_eq_of_equiv (R' := fun q => (productPathRelations R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.relation_value_extend_family R N hN _ (fun _ => inl_mem_vertices_below _) (fun q a b => product_path_relations_iff.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.level_weight_bounds he hL k).1 (hLogNNonneg k)]
  · have h1 : ∑ k, C.φ.g (verticesBelow E (e k)) * Real.log (N k) ≤
        L * logBalancedWordCount I j + scaledPathLogCount x' I j + (e (Fin.last n) * dyadicScale j) ^ 2 / (4 * L) * logBalancedWordCount I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.level_weight_bounds he hL k).2 (hLogNNonneg k)]
    have h2 := mul_le_mul_of_nonneg_left (log_size_mul_variance_sq_le hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (BinaryAssignment I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (BinaryAssignment I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (BinaryAssignment I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * dyadicScale j) ^ 2 / (4 * L) * logBalancedWordCount I j =
        e (Fin.last n) ^ 2 / (4 * L) * (logBalancedWordCount I j * dyadicScale j ^ 2) := by ring
    linarith

end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
