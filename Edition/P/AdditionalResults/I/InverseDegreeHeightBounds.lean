/- Reading edition
Builds a linear system from the Bézout identity for a coprime binary form pair, solving it
with small height to show (d)·h(v) is bounded by h(f(v)) plus coefficient terms.
-/

import P.AdditionalResults.D.DynamicalUniformBoundednessFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.M
open Polynomial Height Module

section Field
variable {K : Type} [Field K]

def homogeneousEvaluation (n : ℕ) (A : K[X]) (v : Fin 2 → K) : K :=
  ∑ t ∈ Finset.range (n + 1), A.coeff t * (v 0 ^ t * v 1 ^ (n - t))

theorem homogEval_eq_pow_mul_eval (n : ℕ) (A : K[X]) (hA : A.natDegree ≤ n) (v : Fin 2 → K) (h1 : v 1 ≠ 0) :
    homogeneousEvaluation n A v = v 1 ^ n * A.eval (v 0 / v 1) := by
  rw [homogeneousEvaluation, eval_eq_sum_range' (by omega : A.natDegree < n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ n := by simp at ht; omega
  have hp : v 1 ^ n = v 1 ^ (n - t) * v 1 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht']
  rw [hp, div_pow]
  field_simp

theorem homogEval_of_second_zero (n : ℕ) (A : K[X]) (v : Fin 2 → K) (h1 : v 1 = 0) :
    homogeneousEvaluation n A v = A.coeff n * v 0 ^ n := by
  rw [homogeneousEvaluation, Finset.sum_eq_single n]
  · simp
  · intro t ht htNe3
    have : 0 < n - t := by simp at ht; omega
    simp [h1, zero_pow this.ne']
  · intro h; simp at h

theorem homogEval_mul (n m : ℕ) (A B : K[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ m)
    (v : Fin 2 → K) : homogeneousEvaluation (n + m) (A * B) v = homogeneousEvaluation n A v * homogeneousEvaluation m B v := by
  by_cases h1 : v 1 = 0
  · rw [homogEval_of_second_zero _ _ _ h1, homogEval_of_second_zero _ _ _ h1, homogEval_of_second_zero _ _ _ h1,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [homogEval_eq_pow_mul_eval _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ h1, homogEval_eq_pow_mul_eval _ _ hA _ h1,
      homogEval_eq_pow_mul_eval _ _ hB _ h1, eval_mul, pow_add]
    ring

theorem homogEval_add (n : ℕ) (A B : K[X]) (v : Fin 2 → K) : homogeneousEvaluation n (A + B) v = homogeneousEvaluation n A v + homogeneousEvaluation n B v := by
  simp [homogeneousEvaluation, add_mul, Finset.sum_add_distrib]

theorem homogEval_C_mul (n : ℕ) (a : K) (A : K[X]) (v : Fin 2 → K) : homogeneousEvaluation n (C a * A) v = a * homogeneousEvaluation n A v := by
  simp [homogeneousEvaluation, Finset.mul_sum, mul_assoc]

theorem homogEval_X_pow (n : ℕ) (v : Fin 2 → K) : homogeneousEvaluation n (X ^ n) v = v 0 ^ n := by
  rw [homogeneousEvaluation, Finset.sum_eq_single n]
  · simp
  · intro t _ htNe3; simp [coeff_X_pow, htNe3]
  · intro h; simp at h

theorem homogEval_one (n : ℕ) (v : Fin 2 → K) : homogeneousEvaluation n (1 : K[X]) v = v 1 ^ n := by
  rw [homogeneousEvaluation, Finset.sum_eq_single 0]
  · simp
  · intro t _ hTNe; simp [coeff_one, hTNe]
  · intro h; simp at h

def monomialVector (n : ℕ) (v : Fin 2 → K) (t : Fin (n + 1)) : K := v 0 ^ (t : ℕ) * v 1 ^ (n - t)

theorem monomialVector_ne_zero (n : ℕ) {v : Fin 2 → K} (hWitness : v ≠ 0) : monomialVector n v ≠ 0 := by
  intro h
  apply hWitness
  have h1 : v 0 ^ n * v 1 ^ (n - n) = 0 := congrFun h (Fin.last n)
  have h2 : v 0 ^ 0 * v 1 ^ (n - 0) = 0 := congrFun h ⟨0, n.succ_pos⟩
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [pow_zero, one_mul, Nat.sub_zero] at h2
  exact funext (Fin.forall_fin_two.mpr ⟨by_contra fun h => pow_ne_zero n h h1, by_contra fun h => pow_ne_zero n h h2⟩)


abbrev CoeffIndex2 (n : ℕ) := Option (Fin 2 × Fin 2 × Fin (n + 1))

abbrev CoefficientRowIndex (n : ℕ) := Fin 2 × Fin (n + (n + 1) + 1)

def targetExponent2 (n : ℕ) (k : Fin 2) : ℕ := if k = 0 then n + (n + 1) else 0

def row (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (i : CoefficientRowIndex n) : CoeffIndex2 n → K
  | none => if (i.2 : ℕ) = targetExponent2 n i.1 then c₀ else 0
  | some p => if p.1 = i.1 ∧ (p.2.2 : ℕ) ≤ i.2 then (P p.2.1).coeff (i.2 - p.2.2) else 0

def multiplierPolynomial (n : ℕ) (c : CoeffIndex2 n → K) (k j : Fin 2) : K[X] :=
  ∑ t : Fin (n + 1), C (c (some (k, j, t))) * X ^ (t : ℕ)

theorem coeffPoly_coeff (n : ℕ) (c : CoeffIndex2 n → K) (k j : Fin 2) (t : Fin (n + 1)) :
    (multiplierPolynomial n c k j).coeff t = c (some (k, j, t)) := by
  simp [multiplierPolynomial, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem coeffPoly_natDegree_le (n : ℕ) (c : CoeffIndex2 n → K) (k j : Fin 2) : (multiplierPolynomial n c k j).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem row_dot_product_eq_coeff_add (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (c : CoeffIndex2 n → K) (k : Fin 2)
    (e : Fin (n + (n + 1) + 1)) :
    row n P c₀ (k, e) ⬝ᵥ c =
      (∑ j, multiplierPolynomial n c k j * P j).coeff e + (if (e : ℕ) = targetExponent2 n k then c₀ else 0) * c none := by
  rw [dotProduct, Fintype.sum_option, add_comm]
  congr 1
  simp only [row, multiplierPolynomial, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  · intro k' _ hk'; simp [hk']
  · simp

theorem sum_coeffPoly_mul_eq_zero (n : ℕ) (P : Fin 2 → K[X]) (hDegLe65 : ∀ j, (P j).natDegree ≤ n + 1) (c₀ : K)
    (c : CoeffIndex2 n → K) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) (k : Fin 2) :
    ∑ j, multiplierPolynomial n c k j * P j + C (c₀ * c none) * X ^ targetExponent2 n k = 0 := by
  ext e
  rw [coeff_add, coeff_C_mul_X_pow, coeff_zero]
  by_cases he : e < n + (n + 1) + 1
  · have := hc (k, ⟨e, he⟩)
    rw [row_dot_product_eq_coeff_add] at this
    simpa [ite_mul] using this
  · have hd : (∑ j, multiplierPolynomial n c k j * P j).natDegree ≤ n + (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_mul_le.trans (add_le_add (coeffPoly_natDegree_le n c k j) (hDegLe65 j))
    have h1 : (∑ j, multiplierPolynomial n c k j * P j).coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : e ≠ targetExponent2 n k := by unfold targetExponent2; split_ifs <;> omega
    rw [h1, if_neg h2, add_zero]

theorem constant_coeff_ne_zero_of_coprime (n : ℕ) (P : Fin 2 → K[X]) (hDegLe65 : ∀ j, (P j).natDegree ≤ n + 1)
    (hcop : IsCoprime (P 0) (P 1)) (htop : (P 0).coeff (n + 1) ≠ 0 ∨ (P 1).coeff (n + 1) ≠ 0)
    (c₀ : K) (c : CoeffIndex2 n → K) (hc0 : c ≠ 0) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) : c none ≠ 0 := by
  intro h0
  have hA : ∀ k j, multiplierPolynomial n c k j = 0 := by
    intro k
    have e := sum_coeffPoly_mul_eq_zero n P hDegLe65 c₀ c hc k
    rw [h0, mul_zero, map_zero, zero_mul, add_zero, Fin.sum_univ_two] at e
    have hd : ∀ j, (multiplierPolynomial n c k j).natDegree < n + 1 := fun j => Nat.lt_succ_of_le (coeffPoly_natDegree_le n c k j)
    rcases htop with h | h
    · have hNatDeg12 : (P 0).natDegree = n + 1 := le_antisymm (hDegLe65 0) (le_natDegree_of_ne_zero h)
      have hP0 : P 0 ≠ 0 := fun h' => h (by simp [h'])
      have h1 : multiplierPolynomial n c k 1 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [hNatDeg12]; exact hd 1)
        exact hcop.dvd_of_dvd_mul_right ⟨-(multiplierPolynomial n c k 0), by linear_combination e⟩
      have hCoordZero5 : multiplierPolynomial n c k 0 = 0 := by
        rw [h1, zero_mul, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hP0
      exact Fin.forall_fin_two.mpr ⟨hCoordZero5, h1⟩
    · have hNatDeg12 : (P 1).natDegree = n + 1 := le_antisymm (hDegLe65 1) (le_natDegree_of_ne_zero h)
      have hP1 : P 1 ≠ 0 := fun h' => h (by simp [h'])
      have hCoordZero5 : multiplierPolynomial n c k 0 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [hNatDeg12]; exact hd 0)
        exact hcop.symm.dvd_of_dvd_mul_right ⟨-(multiplierPolynomial n c k 1), by linear_combination e⟩
      have h1 : multiplierPolynomial n c k 1 = 0 := by
        rw [hCoordZero5, zero_mul, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hP1
      exact Fin.forall_fin_two.mpr ⟨hCoordZero5, h1⟩
  apply hc0
  funext o
  rcases o with _ | ⟨k, j, t⟩
  · exact h0
  · have := congrArg (fun p => p.coeff t) (hA k j)
    simpa [coeffPoly_coeff] using this

theorem exists_ne_zero_orthogonal_of_card_lt {ι κ : Type} [Fintype ι] [Fintype κ] (row : ι → κ → K)
    (h : Fintype.card ι < Fintype.card κ) : ∃ c : κ → K, c ≠ 0 ∧ ∀ i, row i ⬝ᵥ c = 0 := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of row)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this

end Field

section Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem log_height_monomials_le (n : ℕ) {v : Fin 2 → K} (hWitness : v ≠ 0) :
    logHeight (monomialVector n v) ≤ n * logHeight v := by
  have hLogHeightProd := logHeight_fun_prod_eq (K := K) (α := Fin n) (ι := fun _ => Fin 2) (x := fun _ => v)
    (fun _ => hWitness)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hLogHeightProd
  rw [← hLogHeightProd]
  have : monomialVector n v = (fun I : Fin n → Fin 2 => ∏ a, v (I a)) ∘
      (fun t : Fin (n + 1) => fun a : Fin n => if (a : ℕ) < t then 0 else 1) := by
    funext t
    have ht := t.isLt
    simp only [Function.comp, monomialVector]
    rw [Fin.prod_univ_eq_prod_range (fun a => v (if a < (t : ℕ) then 0 else 1)) n,
      Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [show (Finset.range n).filter (fun a => a < (t : ℕ)) = Finset.range t from by
        ext a; simp; omega]
      simp
    · rw [show (Finset.range n).filter (fun a => ¬ a < (t : ℕ)) = Finset.Ico (t : ℕ) n from by
        ext a; simp; omega]
      simp
  rw [this]
  exact logHeight_comp_le _ _

theorem log_height_le_of_coords_in_range_or_zero {α β : Type} [Finite α] [Finite β] (x : β → K) (y : α → K)
    (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b) : logHeight y ≤ logHeight x := by
  have : ∀ a, ∃ s : β ⊕ Unit, y a = Sum.elim x (0 : Unit → K) s := by
    intro a
    rcases h a with h | ⟨b, hb⟩
    · exact ⟨Sum.inr (), by simp [h]⟩
    · exact ⟨Sum.inl b, hb⟩
  choose g hg using this
  have hy : y = Sum.elim x (0 : Unit → K) ∘ g := funext hg
  rw [hy]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq x).le


end Height

section Main
variable {K : Type} [Field K] [NumberField K]

theorem degree_mul_log_height_le (h4 : Resultant3.exists_small_height_kernel_vector) (h0 : Resultant3.HomogeneousMapProperties) (n : ℕ) (f : HomogeneousMap2 K (n + 1)) (v : Fin 2 → K)
    (hWitness : v ≠ 0) :
    ((n : ℝ) + 1) * logHeight v ≤ finrank ℚ K * Real.log (((n : ℝ) + 1) * 2) +
      ((4 * n + 5) * coeffLogHeight (n + 1) ![f.F, f.G] + finrank ℚ K * (4 * n + 5) ^ 2) +
      logHeight (f.act2 v) := by
  obtain ⟨hP, hQ, hcop, htop, hSpec, hact, -, hnz, -⟩ := h0 K (n + 1) f
  set auxSize := coefficientVector (n + 1) ![f.F, f.G] with hVAux4
  set J := coeffLogHeight (n + 1) ![f.F, f.G] with hIndexJ
  have hHeightNonneg21 : 0 ≤ J := logHeight_nonneg _
  set PP : Fin 2 → K[X] := ![Resultant3.dehomogenize3 f.F, Resultant3.dehomogenize3 f.G] with hP4
  have hDegLe65 : ∀ j, (PP j).natDegree ≤ n + 1 := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hcoe : ∀ j (k : Fin (n + 1 + 1)), (PP j).coeff k = auxSize (j, k) :=
    Fin.forall_fin_two.mpr ⟨fun k => (hSpec k).1.symm, fun k => (hSpec k).2.symm⟩
  have hEvalAction : ∀ j, homogeneousEvaluation (n + 1) (PP j) v = f.act2 v j := by
    intro j
    rw [hact, homogeneousEvaluation, Finset.sum_range]
    simp only [hcoe]
  obtain ⟨p, hp⟩ : ∃ p, auxSize p ≠ 0 := by
    rcases htop with h | h
    · exact ⟨(0, Fin.last _), by rw [← hcoe]; exact h⟩
    · exact ⟨(1, Fin.last _), by rw [← hcoe]; exact h⟩
  set c₀ := auxSize p
  have hrows : ∀ i, logHeight (row n PP c₀ i) ≤ J := by
    intro i
    refine log_height_le_of_coords_in_range_or_zero auxSize _ fun o => ?_
    rcases o with _ | ⟨k', j, t⟩
    · simp only [row]
      split_ifs
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl rfl
    · simp only [row]
      split_ifs with h
      · by_cases hm : (i.2 : ℕ) - t ≤ n + 1
        · exact Or.inr ⟨(j, ⟨(i.2 : ℕ) - t, by omega⟩), hcoe j ⟨_, _⟩⟩
        · exact Or.inl (coeff_eq_zero_of_natDegree_lt ((hDegLe65 j).trans_lt (by omega)))
      · exact Or.inl rfl
  have hcard : Fintype.card (CoefficientRowIndex n) < Fintype.card (CoeffIndex2 n) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨c, hc0, hc⟩ := exists_ne_zero_orthogonal_of_card_lt (row n PP c₀) hcard
  obtain ⟨c', hCBound, hc', hCRel⟩ := h4 K (CoefficientRowIndex n) (CoeffIndex2 n) (row n PP c₀) J c hHeightNonneg21 hrows hc0 hc
  have hR : c' none ≠ 0 := constant_coeff_ne_zero_of_coprime n PP hDegLe65 hcop htop c₀ c' hCBound hc'
  set r : K := -(c₀ * c' none) with hr
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hp hR)
  have hPowCombo : ∀ k, r * v k ^ (n + (n + 1)) =
      ∑ j, (∑ t : Fin (n + 1), c' (some (k, j, t)) * monomialVector n v t) * f.act2 v j := by
    intro k
    have hk := sum_coeffPoly_mul_eq_zero n PP hDegLe65 c₀ c' hc' k
    have hk' : ∑ j, multiplierPolynomial n c' k j * PP j = C r * X ^ targetExponent2 n k := by
      rw [hr, map_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hk
    have h1 := congrArg (fun A => homogeneousEvaluation (n + (n + 1)) A v) hk'
    simp only [Fin.sum_univ_two, homogEval_add, homogEval_C_mul] at h1
    rw [homogEval_mul n (n + 1) _ _ (coeffPoly_natDegree_le n c' k 0) (hDegLe65 0), homogEval_mul n (n + 1) _ _ (coeffPoly_natDegree_le n c' k 1) (hDegLe65 1),
      hEvalAction, hEvalAction] at h1
    have hX : homogeneousEvaluation (n + (n + 1)) (X ^ targetExponent2 n k) v = v k ^ (n + (n + 1)) := by
      revert k; rw [Fin.forall_fin_two]
      refine ⟨by simp [targetExponent2, homogEval_X_pow], by simp [targetExponent2, homogEval_one]⟩
    have hA : ∀ j, homogeneousEvaluation n (multiplierPolynomial n c' k j) v = ∑ t : Fin (n + 1), c' (some (k, j, t)) * monomialVector n v t := by
      intro j; rw [homogeneousEvaluation, Finset.sum_range]; simp only [coeffPoly_coeff, monomialVector]
    rw [Fin.sum_univ_two, ← hA, ← hA, ← hX, h1]
  set g : Fin 2 × (Fin (n + 1) × Fin 2) → CoeffIndex2 n := fun q => some (q.1, q.2.2, q.2.1)
  set A := (r⁻¹ • c') ∘ g
  set z : Fin (n + 1) × Fin 2 → K := fun q => monomialVector n v q.1 * f.act2 v q.2
  have hAzEq : (fun k => ∑ i, A (k, i) * z i) = v ^ (n + (n + 1)) := by
    funext k
    rw [Pi.pow_apply, ← mul_right_inj' hr0, hPowCombo k]
    simp only [A, z, g, Function.comp, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have hLinMapHeight := logHeight_linearMap_apply_le A z
  rw [hAzEq, logHeight_pow, NumberField.totalWeight_eq_finrank] at hLinMapHeight
  have hLogHeightLe : logHeight A ≤ logHeight c' :=
    (logHeight_comp_le g _).trans (logHeight_smul_eq_logHeight c' (inv_ne_zero hr0)).le
  have hz : logHeight z = logHeight (monomialVector n v) + logHeight (f.act2 v) :=
    logHeight_fun_mul_eq (monomialVector_ne_zero n hWitness) (hnz v hWitness)
  have hm := log_height_monomials_le n hWitness
  have hCardIndex : (Fintype.card (CoeffIndex2 n) : ℝ) = 4 * n + 5 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardProd : (Nat.card (Fin (n + 1) × Fin 2) : ℝ) = ((n : ℝ) + 1) * 2 := by
    simp
  rw [hCardIndex] at hCRel
  rw [hCardProd, hz] at hLinMapHeight
  have hN : (((n + (n + 1) : ℕ)) : ℝ) * logHeight v = (n : ℝ) * logHeight v + ((n : ℝ) + 1) * logHeight v := by
    push_cast; ring
  linarith

theorem log_height_image_le (h0 : Resultant3.HomogeneousMapProperties) (n : ℕ) (f : HomogeneousMap2 K (n + 1)) (v : Fin 2 → K) (hWitness : v ≠ 0) :
    logHeight (f.act2 v) ≤ finrank ℚ K * Real.log ((n : ℝ) + 2) + coeffLogHeight (n + 1) ![f.F, f.G] +
      ((n : ℝ) + 1) * logHeight v := by
  obtain ⟨-, -, -, -, -, hact, -, -, -⟩ := h0 K (n + 1) f
  have hfv : f.act2 v = fun j => ∑ k, coefficientVector (n + 1) ![f.F, f.G] (j, k) * monomialVector (n + 1) v k :=
    funext fun j => hact v j
  have hLinMapHeight := logHeight_linearMap_apply_le (coefficientVector (n + 1) ![f.F, f.G]) (monomialVector (n + 1) v)
  rw [← hfv, NumberField.totalWeight_eq_finrank] at hLinMapHeight
  have hm := log_height_monomials_le (n + 1) hWitness
  have hc : (Nat.card (Fin (n + 1 + 1)) : ℝ) = (n : ℝ) + 2 := by simp; ring
  rw [hc] at hLinMapHeight
  push_cast at hm
  unfold coeffLogHeight
  linarith

theorem log_height_image_error_bound (h4 : Resultant3.exists_small_height_kernel_vector) (h0 : Resultant3.HomogeneousMapProperties) : Resultant3.LogHeightImageErrorBound := by
  intro de hde
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  refine ⟨(4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5, ?_⟩
  intro K _ _ f v hWitness
  have hL := degree_mul_log_height_le h4 h0 n f v hWitness
  have hU := log_height_image_le h0 n f v hWitness
  have hHeightNonneg21 : 0 ≤ coeffLogHeight (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have hSizeEq : Resultant3.budget f = finrank ℚ K + coeffLogHeight (n + 1) ![f.F, f.G] := rfl
  have hLogLe : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hLogLeSub : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hNNonneg : (0 : ℝ) ≤ n := by positivity
  rw [hSizeEq, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg hFinrankNonneg hNNonneg, mul_nonneg hHeightNonneg21 hNNonneg, mul_nonneg hFinrankNonneg (mul_nonneg hNNonneg hNNonneg),
      mul_nonneg hHeightNonneg21 (mul_nonneg hNNonneg hNNonneg), mul_le_mul_of_nonneg_left hLogLe hFinrankNonneg]
  · nlinarith [mul_nonneg hFinrankNonneg hNNonneg, mul_nonneg hHeightNonneg21 hNNonneg, mul_nonneg hFinrankNonneg (mul_nonneg hNNonneg hNNonneg),
      mul_nonneg hHeightNonneg21 (mul_nonneg hNNonneg hNNonneg), mul_le_mul_of_nonneg_left hLogLeSub hFinrankNonneg]

end Main
end TwoEmbeddingInterpolation.M
