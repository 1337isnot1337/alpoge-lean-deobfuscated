/- Reading edition
Expands determinant coefficients over permutations and exponent choices to bound degrees
and logarithmic heights of determinants and adjugates of polynomial matrices over number
fields.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements
import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open NumberField Height AdmissibleAbsValues Real Module Polynomial Finset Matrix StatementData

private lemma finite_mulSupport_max_one3 {K : Type} [Field K] [AdmissibleAbsValues K] (x : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  have h := AdmissibleAbsValues.hasFiniteMulSupport hx
  unfold Function.HasFiniteMulSupport at h ⊢
  refine h.subset fun v hWitness ↦ ?_
  simp only [Function.mem_mulSupport] at hWitness ⊢
  intro h1
  exact hWitness (by rw [h1, max_self])

private lemma mul_height_le_prod_of_local_bounds {K ι : Type} [Field K] [AdmissibleAbsValues K]
    (s : Finset ι) (z : ι → K) (x : K) {N : ℝ} (hN : 0 ≤ N)
    (hMaxBound15 : ∀ v : AbsoluteValue K ℝ, max (v x) 1 ≤ N * ∏ i ∈ s, max (v (z i)) 1)
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v →
      max (v x) 1 ≤ ∏ i ∈ s, max (v (z i)) 1) :
    mulHeight₁ x ≤ N ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (z i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ ↦
      finite_mulSupport_max_one3 (z i), ← Multiset.prod_map_prod, ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ hMaxBound15 v
  · exact finprod_le_finprod₀ (finite_mulSupport_max_one3 x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i ↦ finite_mulSupport_max_one3 (z i)) _)
      fun v ↦ hnon v.val (isNonarchimedean _ v.prop)

private lemma ht_sum_le_log_card_add_sum2 {F α ι : Type} [Field F] [NumberField F] (S : Finset α)
    (hS : S.Nonempty) (y : α → F) (s : Finset ι) (z : ι → F)
    (hy : ∀ v : AbsoluteValue F ℝ, ∀ a ∈ S, v (y a) ≤ ∏ i ∈ s, max (v (z i)) 1) :
    ht (∑ a ∈ S, y a) ≤ Real.log #S + ∑ i ∈ s, ht (z i) := by
  have hP : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ i ∈ s, max (v (z i)) 1 :=
    fun v ↦ Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have hS1 : (1 : ℝ) ≤ #S := by exact_mod_cast hS.card_pos
  have hMaxBound15 : ∀ v : AbsoluteValue F ℝ,
      max (v (∑ a ∈ S, y a)) 1 ≤ #S * ∏ i ∈ s, max (v (z i)) 1 := by
    intro v
    refine max_le ?_ ?_
    · calc v (∑ a ∈ S, y a) ≤ ∑ a ∈ S, v (y a) := v.sum_le S y
        _ ≤ ∑ _a ∈ S, ∏ i ∈ s, max (v (z i)) 1 := Finset.sum_le_sum fun a ha ↦ hy v a ha
        _ = #S * ∏ i ∈ s, max (v (z i)) 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    · nlinarith [hP v]
  have hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v →
      max (v (∑ a ∈ S, y a)) 1 ≤ ∏ i ∈ s, max (v (z i)) 1 := by
    intro v hWitness
    refine max_le ?_ (hP v)
    exact (hWitness.apply_sum_le_sup hS).trans (Finset.sup'_le hS _ fun a ha ↦ hy v a ha)
  have hmul := mul_height_le_prod_of_local_bounds s z (∑ a ∈ S, y a) (by positivity) hMaxBound15 hnon
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by rw [NumberField.totalWeight_eq_finrank]
  have hLogBound28 : logHeight₁ (∑ a ∈ S, y a) ≤
      finrank ℚ F * Real.log #S + ∑ i ∈ s, logHeight₁ (z i) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    calc Real.log (mulHeight₁ (∑ a ∈ S, y a))
        ≤ Real.log ((#S : ℝ) ^ totalWeight F * ∏ i ∈ s, mulHeight₁ (z i)) :=
          Real.log_le_log (mulHeight₁_pos _) hmul
      _ = finrank ℚ F * Real.log #S + ∑ i ∈ s, logHeight₁ (z i) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
            Real.log_prod (fun i _ ↦ (mulHeight₁_pos _).ne'), hw]
          simp [logHeight₁_eq_log_mulHeight₁]
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log #S) (finrank ℚ F : ℝ)]

private lemma coeff_det_eq_sum_permutations {R : Type} [CommRing R] (r e : ℕ) (A : Matrix (Fin r) (Fin r) R[X])
    (hA : ∀ i j, (A i j).natDegree ≤ e) (n : ℕ) :
    A.det.coeff n = ∑ p ∈ (univ : Finset (Equiv.Perm (Fin r))) ×ˢ
        Fintype.piFinset (fun _ : Fin r ↦ range (e + 1)),
      if ∑ i, p.2 i = n then
        ((Equiv.Perm.sign p.1 : ℤ) : R) * ∏ i, (A (p.1 i) i).coeff (p.2 i)
      else 0 := by
  have hExpand32 : ∀ i j, A i j = ∑ k ∈ range (e + 1), C ((A i j).coeff k) * X ^ k := by
    intro i j
    conv_lhs => rw [(A i j).as_sum_range' (e + 1) (Nat.lt_succ_of_le (hA i j))]
    simp_rw [← C_mul_X_pow_eq_monomial]
  rw [Matrix.det_apply, finsetSum_coeff, Finset.sum_product]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.prod_congr rfl fun i _ ↦ hExpand32 (σ i) i, Finset.prod_univ_sum, Finset.smul_sum,
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Units.smul_def,
    zsmul_eq_mul, ← C_eq_intCast, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  simp only [eq_comm]

private lemma abs_det_summand_le_prod_coeffs {F : Type} [Field F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
    (n : ℕ) (v : AbsoluteValue F ℝ) (p : Equiv.Perm (Fin r) × (Fin r → ℕ))
    (hp : p ∈ (univ : Finset (Equiv.Perm (Fin r))) ×ˢ
      Fintype.piFinset (fun _ : Fin r ↦ range (e + 1))) :
    v (if ∑ i, p.2 i = n then
        ((Equiv.Perm.sign p.1 : ℤ) : F) * ∏ i, (A (p.1 i) i).coeff (p.2 i) else 0) ≤
      ∏ t ∈ (univ ×ˢ univ ×ˢ range (e + 1) : Finset (Fin r × Fin r × ℕ)),
        max (v ((A t.1 t.2.1).coeff t.2.2)) 1 := by
  have hP : 1 ≤ ∏ t ∈ (univ ×ˢ univ ×ˢ range (e + 1) : Finset (Fin r × Fin r × ℕ)),
      max (v ((A t.1 t.2.1).coeff t.2.2)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  split_ifs with h
  swap
  · simp only [map_zero]; linarith
  have hSignVal : v ((Equiv.Perm.sign p.1 : ℤ) : F) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with h | h <;> simp [h]
  rw [map_mul, hSignVal, one_mul, map_prod]
  let g : Fin r → Fin r × Fin r × ℕ := fun i ↦ (p.1 i, i, p.2 i)
  have hg : ∀ i ∈ (univ : Finset (Fin r)), ∀ j ∈ (univ : Finset (Fin r)), g i = g j → i = j :=
    fun i _ j _ h ↦ congrArg (fun t : Fin r × Fin r × ℕ ↦ t.2.1) h
  have hsub : univ.image g ⊆ (univ ×ˢ univ ×ˢ range (e + 1) : Finset (Fin r × Fin r × ℕ)) := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    have hi := Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 i
    simp [g, hi]
  calc ∏ i, v ((A (p.1 i) i).coeff (p.2 i))
      ≤ ∏ i, max (v ((A (p.1 i) i).coeff (p.2 i))) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ le_max_left _ _
    _ = ∏ t ∈ univ.image g, max (v ((A t.1 t.2.1).coeff t.2.2)) 1 := by
        rw [Finset.prod_image hg]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ ↦ by positivity)
        fun _ _ _ ↦ le_max_right _ _

private theorem det_degree_and_height_bounds {F : Type} [Field F] [NumberField F] (r e : ℕ)
    (A : Matrix (Fin r) (Fin r) F[X]) (H : ℝ) (hH : 0 ≤ H)
    (hIndexWeightEq : ∀ i j, (A i j).natDegree ≤ e) (hCoeffHeight14 : ∀ i j n, ht ((A i j).coeff n) ≤ H) :
    A.det.natDegree ≤ r * e ∧ ∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H) := by
  have hk : ∀ p ∈ (univ : Finset (Equiv.Perm (Fin r))) ×ˢ
      Fintype.piFinset (fun _ : Fin r ↦ range (e + 1)), ∀ i, p.2 i ≤ e := by
    intro p hp i
    have hi := Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 i
    simp only [Finset.mem_range] at hi
    omega
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_det_eq_sum_permutations r e A hIndexWeightEq n]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [ite_eq_right_iff]
    intro hsum
    exfalso
    have : ∑ i, p.2 i ≤ r * e :=
      calc ∑ i, p.2 i ≤ ∑ _i : Fin r, e := Finset.sum_le_sum fun i _ ↦ hk p hp i
        _ = r * e := by simp
    omega
  · intro n
    rw [coeff_det_eq_sum_permutations r e A hIndexWeightEq n]
    have hS : ((univ : Finset (Equiv.Perm (Fin r))) ×ˢ
        Fintype.piFinset (fun _ : Fin r ↦ range (e + 1))).Nonempty :=
      ⟨(1, fun _ ↦ 0), by simp⟩
    refine (ht_sum_le_log_card_add_sum2 _ hS _ (univ ×ˢ univ ×ˢ range (e + 1))
      (fun t : Fin r × Fin r × ℕ ↦ (A t.1 t.2.1).coeff t.2.2)
      fun v p hp ↦ abs_det_summand_le_prod_coeffs r e A n v p hp).trans ?_
    have hSumBound : ∑ t ∈ (univ ×ˢ univ ×ˢ range (e + 1) : Finset (Fin r × Fin r × ℕ)),
        ht ((A t.1 t.2.1).coeff t.2.2) ≤ ((r * r * (e + 1) : ℕ) : ℝ) * H := by
      refine (Finset.sum_le_sum fun t _ ↦ hCoeffHeight14 t.1 t.2.1 t.2.2).trans (le_of_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, Finset.card_range]
      push_cast
      ring
    have hm : 2 ≤ r + e + 2 := by omega
    have hcard : #((univ : Finset (Equiv.Perm (Fin r))) ×ˢ
        Fintype.piFinset (fun _ : Fin r ↦ range (e + 1))) ≤ (r + e + 2) ^ (2 * r) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
        Fintype.card_fin]
      calc r.factorial * (e + 1) ^ r ≤ (r + e + 2) ^ r * (r + e + 2) ^ r :=
            Nat.mul_le_mul ((Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (by omega) r))
              (Nat.pow_le_pow_left (by omega) r)
        _ = (r + e + 2) ^ (2 * r) := by ring
    have hCardPos : (0 : ℝ) < #((univ : Finset (Equiv.Perm (Fin r))) ×ˢ
        Fintype.piFinset (fun _ : Fin r ↦ range (e + 1))) := by exact_mod_cast hS.card_pos
    have hLogBound28 : Real.log #((univ : Finset (Equiv.Perm (Fin r))) ×ˢ
        Fintype.piFinset (fun _ : Fin r ↦ range (e + 1))) ≤
          ((2 * r * (r + e + 2) : ℕ) : ℝ) := by
      calc Real.log #((univ : Finset (Equiv.Perm (Fin r))) ×ˢ
            Fintype.piFinset (fun _ : Fin r ↦ range (e + 1)))
          ≤ Real.log (((r + e + 2 : ℕ) : ℝ) ^ (2 * r)) :=
            Real.log_le_log hCardPos (by exact_mod_cast hcard)
        _ = (2 * r : ℕ) * Real.log ((r + e + 2 : ℕ) : ℝ) := by rw [Real.log_pow]
        _ ≤ (2 * r : ℕ) * ((r + e + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = ((2 * r * (r + e + 2) : ℕ) : ℝ) := by push_cast; ring
    have h1 : 2 * r * (r + e + 2) ≤ (r + e + 2) ^ 4 := by
      have : 2 * r ≤ (r + e + 2) * (r + e + 2) := Nat.mul_le_mul hm (by omega)
      calc 2 * r * (r + e + 2) ≤ (r + e + 2) * (r + e + 2) * (r + e + 2) :=
            Nat.mul_le_mul_right _ this
        _ ≤ (r + e + 2) * (r + e + 2) * (r + e + 2) * (r + e + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = (r + e + 2) ^ 4 := by ring
    have h2 : r * r * (e + 1) ≤ (r + e + 2) ^ 4 := by
      calc r * r * (e + 1) ≤ (r + e + 2) * (r + e + 2) * (r + e + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ ≤ (r + e + 2) * (r + e + 2) * (r + e + 2) * (r + e + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
        _ = (r + e + 2) ^ 4 := by ring
    have hDimBound : ((2 * r * (r + e + 2) : ℕ) : ℝ) ≤ ((r : ℝ) + e + 2) ^ 4 := by
      exact_mod_cast h1
    have h2' : ((r * r * (e + 1) : ℕ) : ℝ) * H ≤ ((r : ℝ) + e + 2) ^ 4 * H :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hH
    nlinarith

theorem det_adjugate_degree_height_bounds : DetAdjugateHeightBound := by
  intro F _ _ r e A H hH hIndexWeightEq hCoeffHeight14
  obtain ⟨h1, h2⟩ := det_degree_and_height_bounds r e A H hH hIndexWeightEq hCoeffHeight14
  refine ⟨h1, h2, fun i j ↦ ?_⟩
  rw [Matrix.adjugate_apply]
  refine det_degree_and_height_bounds r e _ H hH (fun k l ↦ ?_) (fun k l n ↦ ?_)
  · rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact hIndexWeightEq k l
  · rw [Matrix.updateRow_apply]
    split_ifs
    · have hSingleCoeff : ((Pi.single i (1 : F[X]) : Fin r → F[X]) l).coeff n = 0 ∨
          ((Pi.single i (1 : F[X]) : Fin r → F[X]) l).coeff n = 1 := by
        rw [Pi.single_apply]
        split_ifs
        · rw [coeff_one]
          split_ifs <;> simp
        · simp
      rcases hSingleCoeff with h | h <;> rw [h] <;> simp [ht, hH]
    · exact hCoeffHeight14 k l n

end ArithmeticResults.Curves2
