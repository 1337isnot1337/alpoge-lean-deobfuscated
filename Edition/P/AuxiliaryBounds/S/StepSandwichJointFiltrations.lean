/- Reading edition
Uses a step sandwich between filtrations to transfer membership across shifted steps and
proves that the joint subobject maps into its successor.
-/

module
public import P.AuxiliaryBounds.S.SylvesterBlockKernelTriviality

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
open AuxiliaryTheory Polynomial
open ZeroEstimates.SlotMatrix (blockPoly slotExponent2 slot_exponent_sum_eq natDegree_slot_le reflect_slot_swap coeff_zero_linearPoly_mul coeff_succ_linearPoly_mul natDegree_linearPoly_pow_le natDegree_prod_linearPoly_pow_le reflect_linearPoly reflect_linearPoly_pow reflect_prod_linearPoly_pow linearPoly_coprime_of_det_ne_zero linearPoly_not_dvd_nonzero_const slot_coeffs_eq_zero_of_relation)

section DegreeBounds6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}

theorem mem_step_of_mem_prev (hW : h.StepSandwich E s W) (n : ℤ) (w : Fin k) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) :
    (fun _ : Unit => y) ∈ ((E.z w).step (((n - 2 : ℤ) * s w : ℤ) : ℝ)).1 := by
  have h := hW.le w (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  have := SubmoduleModel.Sub.le_iff_pointwise.1 h hy
  simpa using this

theorem mem_prev_of_mem_step (hW : h.StepSandwich E s W) (n : ℤ) (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) :
    (fun _ : Unit => y) ∈ (W (n - 1)).1 := by
  have hi : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.2
  have h1 := const_mem_step_of_le (E.z p.1) (a := (n : ℝ) * s p.1) (by push_cast; linarith) hy
  exact SubmoduleModel.Sub.le_iff_pointwise.1 (hW.ge p.1 n) h1

theorem mem_shifted_step_component (hW : h.StepSandwich E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e)
    (p : Σ v, Fin (s v)) {y : h.W.M.W}
    (hy : (fun _ : Unit => y) ∈ ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)).1) (w : Fin k) :
    coeffVector6 (e + ∑ v, s v) (blockPoly s e (vertexRow E) p) y ∈ (vertexSymPowSub E w ((n + 1) * s w) (e + ∑ v, s v)).1 := by
  have hsum := slot_exponent_sum_eq he p
  have hOneDegLt : (1 : L[X]).natDegree < 1 := by simp
  obtain ⟨v, i⟩ := p
  by_cases hw : w = v
  · subst hw
    have hy' : (fun _ : Unit => y) ∈ ((E.z w).step (((n + 1) * s w - i : ℤ) : ℝ)).1 := by
      convert hy using 3
      push_cast
      ring_nf
    have h0 := coeffVector_one_mem E w hy'
    have h1 := coeffVector_prod_pow_mul_mem E w hOneDegLt h0 (Finset.univ.erase w) (fun u => vertexRow E u 0) (fun u => 3 * s u)
    have hProdDegLt : ((∏ u ∈ Finset.univ.erase w, linearPoly (vertexRow E u 0) ^ (3 * s u)) * 1).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u := by
      rw [mul_one]
      exact (natDegree_prod_linearPoly_pow_le _ _ _).trans_lt (by omega)
    have h2 := coeffVector_pow_mul_mem E w hProdDegLt h1 (vertexRow E w 1) (slotExponent2 s e w - i)
    have hNatDegreeLt2 : (linearPoly (vertexRow E w 1) ^ (slotExponent2 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, linearPoly (vertexRow E u 0) ^ (3 * s u)) * 1)).natDegree <
        1 + ∑ u ∈ Finset.univ.erase w, 3 * s u + (slotExponent2 s e w - i) := by
      rw [mul_one]
      exact natDegree_mul_le.trans_lt (Nat.add_le_add (natDegree_linearPoly_pow_le _ _)
        (natDegree_prod_linearPoly_pow_le _ _ _) |>.trans_lt (by omega))
    have h3 := coeffVector_first_pow_mul_mem E w hNatDegreeLt2 h2 i
    have hQ : linearPoly (E.g w 0 0, E.g w 0 1) ^ (i : ℕ) * (linearPoly (vertexRow E w 1) ^ (slotExponent2 s e w - i) *
        ((∏ u ∈ Finset.univ.erase w, linearPoly (vertexRow E u 0) ^ (3 * s u)) * 1)) = blockPoly s e (vertexRow E) ⟨w, i⟩ := by
      simp only [blockPoly, vertexRow, mul_one, mul_assoc]
    rw [hQ, show (n + 1) * (s w : ℤ) - i + i = (n + 1) * s w by ring] at h3
    exact (coeffVector_mem_congr E w (by simp only at hsum; omega)).1 h3
  · have hwv : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
    have hy' := mem_step_of_mem_prev E hW n w (mem_prev_of_mem_step E hW n ⟨v, i⟩ hy)
    have h0 := coeffVector_one_mem E w hy'
    have h1 := coeffVector_prod_pow_mul_mem E w hOneDegLt h0 ((Finset.univ.erase v).erase w) (fun u => vertexRow E u 0)
      (fun u => 3 * s u)
    set T := ∑ u ∈ (Finset.univ.erase v).erase w, 3 * s u with hT
    set P := (∏ u ∈ (Finset.univ.erase v).erase w, linearPoly (vertexRow E u 0) ^ (3 * s u)) * 1 with hP
    have hdP : P.natDegree < 1 + T := by
      rw [hP, mul_one]
      exact (natDegree_prod_linearPoly_pow_le _ _ _).trans_lt (by omega)
    have h2 := coeffVector_pow_mul_mem E w hdP h1 (vertexRow E v 1) (slotExponent2 s e v - i)
    have hNatDegreeLt2 : (linearPoly (vertexRow E v 1) ^ (slotExponent2 s e v - i) * P).natDegree < 1 + T + (slotExponent2 s e v - i) :=
      natDegree_mul_le.trans_lt (by have := natDegree_linearPoly_pow_le (vertexRow E v 1) (slotExponent2 s e v - i); omega)
    have h3 := coeffVector_pow_mul_mem E w hNatDegreeLt2 h2 (vertexRow E v 0) i
    have hTermDegLt : (linearPoly (vertexRow E v 0) ^ (i : ℕ) * (linearPoly (vertexRow E v 1) ^ (slotExponent2 s e v - i) * P)).natDegree <
        1 + T + (slotExponent2 s e v - i) + i :=
      natDegree_mul_le.trans_lt (by have := natDegree_linearPoly_pow_le (vertexRow E v 0) i; omega)
    have h4 := coeffVector_first_pow_mul_mem E w hTermDegLt h3 (3 * s w)
    have hQ : linearPoly (E.g w 0 0, E.g w 0 1) ^ (3 * s w) * (linearPoly (vertexRow E v 0) ^ (i : ℕ) *
        (linearPoly (vertexRow E v 1) ^ (slotExponent2 s e v - i) * P)) = blockPoly s e (vertexRow E) ⟨v, i⟩ := by
      rw [hP, blockPoly, ← Finset.mul_prod_erase (Finset.univ.erase v) (fun u => linearPoly (vertexRow E u 0) ^ (3 * s u)) hwv]
      simp only [vertexRow]
      ring
    have hT' : T + 3 * s w = ∑ u ∈ Finset.univ.erase v, 3 * s u :=
      Finset.sum_erase_add _ (fun u => 3 * s u) hwv
    rw [hQ, show (n - 2) * (s w : ℤ) + ((3 * s w : ℕ) : ℤ) = (n + 1) * s w by push_cast; ring] at h4
    exact (coeffVector_mem_congr E w (by simp only at hsum; omega)).1 h4

theorem map_jointSub_le_succ (hW : h.StepSandwich E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubmoduleModel.Sub.map (sylvesterBlockMatrix E s e) (SubmoduleModel.Sub.blockSum (jointVertexSub E s n e)
      (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) ≤
      jointVertexSub E s (n + 1) (e + ∑ v, s v) := by
  refine le_iInf fun w => ?_
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_prod2] at hx
  rw [SubmoduleModel.Sub.mem_comap2, action_sylvesterBlock_split]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
  · have h1 := hx.1
    rw [← comap_joint_sub_eq E s n e] at h1
    exact SubmoduleModel.Sub.le_iff_pointwise.1 (iInf_le (fun v => vertexSymPowSub E v ((n + 1) * s v) (e + ∑ v, s v)) w)
      (SubmoduleModel.Sub.mem_comap2.1 h1)
  · exact mem_shifted_step_component E hW n he p ((LocalModels.mem_sigmaTensor_iff _ _).1 hx.2 p) w

end DegreeBounds6

end ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
