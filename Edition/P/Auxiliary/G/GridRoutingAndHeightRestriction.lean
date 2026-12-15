/- Reading edition
Defines a weighted distance tensor and a grid routing condition, then combines local
height restrictions and a length budget to restrict the contracted grid.
-/

module

public import P.Auxiliary.T.TensorWordExpansionAndGridRestriction
public import P.Auxiliary.W.WeightedEdgeDiagonalTensorBounds

@[expose] public section

open Finset

namespace AuxiliaryTheory.FourPointObstruction.GridExpansion
open TensorWordExpansion

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev distanceTensor (pos : Λ → EuclideanPlane) (u : ℕ) :=
  weightedEdgeTensor (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def HasGridRouting (pos : Λ → EuclideanPlane) (hm : Compatibility κ → Λ) (h : ℕ) : Prop :=
  ∀ load : ImportedHeightTransferSite (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : GridEdge (κ * h) → Λ,
    ∑ s, ∑ i, load s i * dist (pos (π (cellEdge s (pairedCellSide i false)))) (pos (π (cellEdge s (pairedCellSide i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (boundaryEdge e))) (pos (hm (coarsenBoundary e))) ≤ 3

theorem grid_contraction_height_restricts [Nontrivial Λ] {pos : Λ → EuclideanPlane} (hpos : Function.Injective pos) {hm : Compatibility κ → Λ}
    (hSelection : HasGridRouting pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : ImportedHeightTransferSite (κ * h) → (CellSide → Q) → ℚ) (sz : ImportedHeightTransferSite (κ * h) → Fin 4 → ℕ) (hAtomCount2 : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, HeightRestricts H (R s) (edgeDiagonal pairedCellSide fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) + 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) +
      u * #(univ : Finset Λ).offDiag ≤ u * m) :
    HeightRestricts (H ^ (κ * h) ^ 2) (push (hm ∘ coarsenBoundary) (gridContraction2 R)) (scale2 m (distanceTensor pos u)) := by
  obtain ⟨π, hBounds2, productConfig⟩ := hSelection (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  refine (heightRestricts_push_gridContraction R sz hAtomCount2 hR π (hm ∘ coarsenBoundary)).trans_intRestricts ?_
  have hNonzero : ∀ w : ImportedHeightTransferSite (κ * h) × Fin 4 ⊕ Compatibility (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | w)
    · exact ⟨⟨0, hAtomCount2 _ _⟩⟩
    · exact ⟨⟨0, Fintype.card_pos⟩⟩
  set en : ImportedHeightTransferSite (κ * h) × Fin 4 ⊕ Compatibility (κ * h) → Bool → Λ :=
    Sum.elim (fun w b => π (cellEdge w.1 (pairedCellSide w.2 b))) fun e b => cond b ((hm ∘ coarsenBoundary) e) (π (boundaryEdge e)) with hElim2
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  refine edge_diagonal_restricts_of_budget en _ (fun w => dist (pos (en w false)) (pos (en w true)))
    ⟨(p, q), by simp [hpq]⟩ (by exact_mod_cast hu) (fun e he => dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2))
    (fun _ => dist_nonneg) (fun w => ?_) (le_trans ?_ hlen)
  · by_cases hw : en w false = en w true
    · exact Or.inl hw
    · exact Or.inr ⟨by simp [hw], le_rfl⟩
  · simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hElim2, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Function.comp]
    gcongr
    · simpa only [mul_comm] using hBounds2
    · have hQ : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
      calc _ ≤ ∑ _e : Compatibility (κ * h), 3 * Real.log (Fintype.card Q) :=
            sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (productConfig e) hQ
        _ = 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) := by
            have hc : (Fintype.card (Compatibility (κ * h)) : ℝ) = 4 * (κ * h) := by simp; ring
            rw [sum_const, card_univ, nsmul_eq_mul, hc]

theorem sum_load_le_of_active_bit_count {g J : ℕ} (hu : 300 ≤ u) (hJNonneg : 0 < J) (hIndexJ : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → CountingAndHeightBounds g k} (hτ : τ ∈ admissibleMultiplicityFamilies g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : ImportedHeightTransferSite g → ℝ) (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  have routing_lower_bound : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [admissibleMultiplicityFamilies, mem_filter, mem_univ, true_and, Fin.sum_univ_three, univ_unique, sum_singleton,
    Fin.default_eq_zero] at hτ
  obtain ⟨hsum, h2, h1⟩ := hτ
  have hlog : Real.log J ≤ 1 / 100 * u * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by exact_mod_cast hJNonneg) hIndexJ
  have hRest : 100 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) ≤ 2 * (k * g ^ 2) := by
    have e : ∀ s, (k : ℝ) - (τ 0 s 0 : ℕ) = (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) := fun s => by
      have : (((τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℕ) : ℝ) = k := by rw [hsum 0 s]
      push_cast at this; linarith
    have : 100 * (∑ s, (τ 0 s 1 : ℕ) + ∑ s, (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by omega
    simp only [e, sum_add_distrib]
    exact_mod_cast this
  have hN : (0 : ℝ) ≤ k * g ^ 2 := by positivity
  calc ∑ s, x s ≤ ∑ s, (((2 * u * k + 3 * k + 3 / 100 * u * k) * Real.log 2) +
        2 * u * Real.log 2 * ((k : ℝ) - (τ 0 s 0 : ℕ))) := by
        refine sum_le_sum fun s _ => (hx s).trans ?_
        have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 3 * k by positivity)
        linarith
    _ = (2 * u + 3 + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp [- sum_sub_distrib]; ring
    _ ≤ (2 * u + 1 / 100 * u + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * (2 / 100 * (k * g ^ 2)) := by gcongr <;> linarith
    _ = _ := by ring

end AuxiliaryTheory.FourPointObstruction.GridExpansion
