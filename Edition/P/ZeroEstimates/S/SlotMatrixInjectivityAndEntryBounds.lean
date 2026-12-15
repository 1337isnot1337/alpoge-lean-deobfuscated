/- Reading edition
Uses polynomial coefficients and reflection to prove slot matrix injectivity under an
adaptedness condition and bounds the entries in terms of matrix height.
-/

module

public import P.ZeroEstimates.A.AuxiliaryPolynomialSlotMatrix

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace SlotMatrix
open AuxiliaryTheory Polynomial

section IntegralSupport
variable {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {s : Fin k → ℕ} {e : ℕ}

def polyCombination (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) : ℚ[X] :=
  jointLinearProduct E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * blockPoly s e (vertexRow E) p

theorem mulVec_eq_coeff (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) (r : Fin (e + ∑ v, s v)) :
    (intMatrixCast ℚ (sylvesterBlockMatrix E s e)).mulVec c r = (polyCombination E c).coeff r := by
  have h1 : ∀ j : Fin e, jointLinearProduct E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (jointLinearProduct E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, cast_matrix_inl_eq_multMatrix, cast_matrix_inr_eq_coeff, LocalModels.multMatrix,
    polyCombination, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem natDegree_combination_le (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    (polyCombination E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold polyCombination
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := natDegree_prod_linearPoly_pow_le Finset.univ (fun v => vertexRow E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [productPoly_eq_prod]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (natDegree_slot_le he _ p)

theorem reflect_sum {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → ℚ[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem reflect_combination (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    reflect (e + ∑ v, s v - 1) (polyCombination E c) =
      (∏ v, linearPoly ((vertexRow E v 0).2, (vertexRow E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * blockPoly s e (fun v a => ((vertexRow E v a).2, (vertexRow E v a).1)) p := by
  unfold polyCombination
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, productPoly_eq_prod,
      reflect_mul _ _ (natDegree_prod_linearPoly_pow_le _ _ _) h2, reflect_prod_linearPoly_pow]
  · rw [reflect_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, reflect_slot_swap he]

theorem leading_entry_ne_zero (h₀ : E.IsAdapted (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [LocalModels.Data2.ratio_scalar_descends] using this

theorem combination_eq_zero_iff (h₀ : E.IsAdapted (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ}
    (hc : polyCombination E c = 0) : c = 0 := by
  have hrel := reflect_combination E he c
  rw [hc, reflect_zero] at hrel
  have hd := slot_coeffs_eq_zero_of_relation (fun v => ((vertexRow E v 0).2, (vertexRow E v 0).1))
    (fun v => ((vertexRow E v 1).2, (vertexRow E v 1).1)) s (slotExponent2 s e) (fun v => leading_entry_ne_zero E h₀ v)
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
    simpa [polyCombination, hr] using hc
  have hπ : jointLinearProduct E s ≠ 0 := by
    rw [productPoly_eq_prod]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => leading_entry_ne_zero E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [linearPoly, vertexRow] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem mulVec_eq_zero_iff2 (h₀ : E.IsAdapted (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ} (hc : (intMatrixCast ℚ (sylvesterBlockMatrix E s e)).mulVec c = 0) : c = 0 := by
  apply combination_eq_zero_iff E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [mulVec_eq_coeff] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := natDegree_combination_le E he c; omega)

theorem slot_matrix_mul_vec_injective (h₀ : E.IsAdapted (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) :
    Function.Injective (sylvesterBlockMatrix E s e).mulVec := by
  intro a b hab
  have h : (intMatrixCast ℚ (sylvesterBlockMatrix E s e)).mulVec (Int.castRingHom ℚ ∘ (a - b)) = 0 := by
    funext r
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (sylvesterBlockMatrix E s e) (a - b) r
    rw [Matrix.mulVec_sub, hab, sub_self] at this
    have e2 : intMatrixCast ℚ (sylvesterBlockMatrix E s e) = (sylvesterBlockMatrix E s e).map (Int.castRingHom ℚ) := rfl
    rw [e2, ← this]
    simp
  have h' := mulVec_eq_zero_iff2 E h₀ he h
  funext i
  have hi := congrFun h' i
  simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, map_sub, eq_intCast] at hi
  exact_mod_cast sub_eq_zero.1 hi

theorem map_eq_zero_iff4 (h₀ : E.IsAdapted (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W} (hx : act2 A.M.W (intMatrixCast ℚ (sylvesterBlockMatrix E s e)) x = 0) : x = 0 := by
  have hMatrixKerBot : LinearMap.ker (Matrix.toLin' (intMatrixCast ℚ (sylvesterBlockMatrix E s e))) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => mulVec_eq_zero_iff2 E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (intMatrixCast ℚ (sylvesterBlockMatrix E s e))).exists_leftInverse_of_injective hMatrixKerBot
  have hst : LinearMap.toMatrix' g * intMatrixCast ℚ (sylvesterBlockMatrix E s e) = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (intMatrixCast ℚ (sylvesterBlockMatrix E s e))]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = act2 A.M.W (LinearMap.toMatrix' g * intMatrixCast ℚ (sylvesterBlockMatrix E s e)) x := by rw [hst]; simp
    _ = act2 A.M.W (LinearMap.toMatrix' g) (act2 A.M.W (intMatrixCast ℚ (sylvesterBlockMatrix E s e)) x) := arithmeticAction_mul_apply _ _ _
    _ = 0 := by rw [hx, map_zero]


theorem slot_matrix_entries_bounded (hk : 1 ≤ k) (he : 2 * ∑ v, s v + 1 ≤ e) :
    entriesBoundedBy (intMatrixCast ℚ (sylvesterBlockMatrix E s e)) ((2 * E.H) ^ (e + ∑ v, s v - 1)) := by
  have hLiftAbsLe : ∀ v a b, |E.mappedLift v a b| ≤ (E.H : ℤ) := by
    intro v a b
    have h1 : (E.mappedLift v a b).natAbs ≤ matrixHeight (E.mappedLift v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.mappedLift v p.1 p.2).natAbs) (Finset.mem_univ (a, b))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (E.bound v)
  have hH : (1 : ℤ) ≤ E.H := by
    by_contra hH
    have hz : ∀ a b, E.mappedLift ⟨0, hk⟩ a b = 0 := fun a b => abs_nonpos_iff.1 ((hLiftAbsLe _ a b).trans (by omega))
    have := E.one ⟨0, hk⟩
    rw [Matrix.det_fin_two, hz, hz, hz, hz] at this
    simp at this
  have h1 : ∀ v a, |(intRow E v a).1| ≤ E.H := fun v a => hLiftAbsLe v a 0
  have h2 : ∀ v a, |(intRow E v a).2| ≤ E.H := fun v a => hLiftAbsLe v a 1
  have hOneCoeffAbsLe : ∀ m, |(1 : ℤ[X]).coeff m| ≤ 1 := fun m => by
    rw [coeff_one]
    split_ifs <;> simp
  have hOneLeTwiceH : (1 : ℤ) ≤ 2 * E.H := by omega
  have hint : ∀ r c, |sylvesterBlockMatrix E s e r c| ≤ (2 * (E.H : ℤ)) ^ (e + ∑ v, s v - 1) := by
    intro r c
    rcases c with j | p
    · simp only [sylvesterBlockMatrix, Sum.elim_inl, coeff_mul_X_pow']
      split_ifs
      · have := abs_coeff_prod_linearPoly_pow_mul_le Finset.univ (fun v => intRow E v 0) s (fun v => h1 v 0)
          (fun v => h2 v 0) hOneCoeffAbsLe (r - j)
        rw [mul_one, mul_one] at this
        exact this.trans (pow_le_pow_right₀ hOneLeTwiceH (by omega))
      · simp only [abs_zero]
        positivity
    · have hp : ∀ m, |(∏ u ∈ Finset.univ.erase p.1, linearPoly (intRow E u 0) ^ (3 * s u)).coeff m| ≤
          (2 * (E.H : ℤ)) ^ (∑ u ∈ Finset.univ.erase p.1, 3 * s u) := fun m => by
        simpa using abs_coeff_prod_linearPoly_pow_mul_le (Finset.univ.erase p.1) (fun v => intRow E v 0)
          (fun u => 3 * s u) (fun v => h1 v 0) (fun v => h2 v 0) hOneCoeffAbsLe m
      have hq := abs_coeff_linearPoly_pow_mul_le (h1 p.1 1) (h2 p.1 1) hp (slotExponent2 s e p.1 - p.2)
      have hl := abs_coeff_linearPoly_pow_mul_le (h1 p.1 0) (h2 p.1 0) hq p.2 r
      simp only [sylvesterBlockMatrix, Sum.elim_inr, blockPoly, mul_assoc]
      rw [← slot_exponent_sum_eq he p, pow_add, pow_add, mul_assoc]
      exact hl
  intro r c
  simp only [intMatrixCast, Matrix.map_apply, Rat.cast_intCast]
  exact_mod_cast hint r c

end IntegralSupport

end SlotMatrix

end ZeroEstimates
