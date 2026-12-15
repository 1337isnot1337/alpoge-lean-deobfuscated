/- Reading edition
Encodes Sylvester block multiplication by polynomial coefficients and uses degree and
reflection identities to prove trivial kernels for the matrix and its arithmetic action.
-/

module
public import P.AuxiliaryBounds.S.SylvesterBlockAction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
open AuxiliaryTheory Polynomial
open ZeroEstimates.SlotMatrix (blockPoly slotExponent2 slot_exponent_sum_eq natDegree_slot_le reflect_slot_swap coeff_zero_linearPoly_mul coeff_succ_linearPoly_mul natDegree_linearPoly_pow_le natDegree_prod_linearPoly_pow_le reflect_linearPoly reflect_linearPoly_pow reflect_prod_linearPoly_pow linearPoly_coprime_of_det_ne_zero linearPoly_not_dvd_nonzero_const slot_coeffs_eq_zero_of_relation)

section GaloisFiltration
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ} (E : h.ExpansionData k) {s : Fin k → ℕ} {e : ℕ}

def combinationPoly2 (c : Fin e ⊕ (Σ v, Fin (s v)) → L) : L[X] :=
  jointLinearProduct E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * blockPoly s e (vertexRow E) p

theorem mulVec_eq_combinationPoly_coeff (c : Fin e ⊕ (Σ v, Fin (s v)) → L) (r : Fin (e + ∑ v, s v)) :
    (sylvesterBlockMatrix E s e).mulVec c r = (combinationPoly2 E c).coeff r := by
  have h1 : ∀ j : Fin e, jointLinearProduct E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (jointLinearProduct E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sylvesterBlock_inl, sylvesterBlock_inr, LocalModels.multMatrix,
    combinationPoly2, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem combinationPoly_natDegree_le (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    (combinationPoly2 E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold combinationPoly2
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := natDegree_prod_linearPoly_pow_le Finset.univ (fun v => vertexRow E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [productPoly_eq_prod]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (natDegree_slot_le he _ p)

theorem reflect_finset_sum {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → L[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem reflect_combinationPoly (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    reflect (e + ∑ v, s v - 1) (combinationPoly2 E c) =
      (∏ v, linearPoly ((vertexRow E v 0).2, (vertexRow E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * blockPoly s e (fun v a => ((vertexRow E v a).2, (vertexRow E v a).1)) p := by
  unfold combinationPoly2
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, productPoly_eq_prod,
      reflect_mul _ _ (natDegree_prod_linearPoly_pow_le _ _ _) h2, reflect_prod_linearPoly_pow]
  · rw [reflect_finset_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, reflect_slot_swap he]

theorem top_right_ne_zero_of_adapted (h₀ : E.IsAdapted (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [LocalModels.Data2.ratio_scalar_descends] using this

theorem eq_zero_of_combinationPoly_eq_zero (h₀ : E.IsAdapted (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → L}
    (hc : combinationPoly2 E c = 0) : c = 0 := by
  have hrel := reflect_combinationPoly E he c
  rw [hc, reflect_zero] at hrel
  have hd := slot_coeffs_eq_zero_of_relation (fun v => ((vertexRow E v 0).2, (vertexRow E v 0).1))
    (fun v => ((vertexRow E v 1).2, (vertexRow E v 1).1)) s (slotExponent2 s e) (fun v => top_right_ne_zero_of_adapted E h₀ v)
    (fun v => linearPoly_coprime_of_det_ne_zero fun h => E.det v (by
      simp only [vertexRow] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => linearPoly_coprime_of_det_ne_zero fun h => E.pairwise_first_rows_independent hvu (by
      simp only [vertexRow] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : jointLinearProduct E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [combinationPoly2, hr] using hc
  have hπ : jointLinearProduct E s ≠ 0 := by
    rw [productPoly_eq_prod]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => top_right_ne_zero_of_adapted E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [linearPoly, vertexRow] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem eq_zero_of_mulVec_eq_zero4 (h₀ : E.IsAdapted (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : (sylvesterBlockMatrix E s e).mulVec c = 0) : c = 0 := by
  apply eq_zero_of_combinationPoly_eq_zero E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [mulVec_eq_combinationPoly_coeff] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := combinationPoly_natDegree_le E he c; omega)

theorem eq_zero_of_arithmeticAction_eq_zero (h₀ : E.IsAdapted (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W} (hx : act2 h.W.M.W (sylvesterBlockMatrix E s e) x = 0) : x = 0 := by
  have hKerEqBot : LinearMap.ker (Matrix.toLin' (sylvesterBlockMatrix E s e)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => eq_zero_of_mulVec_eq_zero4 E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (sylvesterBlockMatrix E s e)).exists_leftInverse_of_injective hKerEqBot
  have hst : LinearMap.toMatrix' g * sylvesterBlockMatrix E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (sylvesterBlockMatrix E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = act2 h.W.M.W (LinearMap.toMatrix' g * sylvesterBlockMatrix E s e) x := by rw [hst]; simp
    _ = act2 h.W.M.W (LinearMap.toMatrix' g) (act2 h.W.M.W (sylvesterBlockMatrix E s e) x) := arithmeticAction_mul_apply _ _ _
    _ = 0 := by rw [hx, map_zero]



end GaloisFiltration

end ZeroEstimates.Field.ExpansionMatrix.SylvesterBlock
