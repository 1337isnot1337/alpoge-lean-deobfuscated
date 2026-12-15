/- Reading edition
Bounds representation degrees and coefficient heights for polynomial linear combinations
of functions divided by a nonzero polynomial of degree at most one.
-/

module
public import P.Consequences.T.TupleAndPolynomialHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField StatementData Finset
open PolynomialCombinationBounds
namespace PolynomialCombinationBounds

section scaledCongruence
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem degree_compatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, auxiliaryBlockCompatibility⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hAH i j).trans hH, fun j => (hB8 j).trans hH, auxiliaryBlockCompatibility⟩

theorem degree_compatible_constant (t y : K) (c : F) : DegreeCompatible F t y 0 (ht c) (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_,
    by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_C]
      split_ifs
      · exact le_rfl
      · simp [ht_nonneg]
    · simp [ht_nonneg]
  · rw [coeff_one]
    split_ifs <;> simp [ht_nonneg]

theorem degree_compatible_parameter (t y : K) : DegreeCompatible F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp
  · rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · rw [coeff_one]
    split_ifs <;> simp

theorem coeff_height_sum_le2 {F : Type} [Field F] [NumberField F] (n : ℕ) {p : F[X]}
    {heightsBoundedBy : ℝ} (h : ∀ j, ht (p.coeff j) ≤ heightsBoundedBy) : truncatedCoeffHeight n p ≤ (n + 1) * heightsBoundedBy := by
  refine (polyHeight_le_sum_ht_coeff n p).trans ?_
  calc ∑ i : Fin (n + 1), ht (p.coeff i) ≤ ∑ _i : Fin (n + 1), heightsBoundedBy :=
        Finset.sum_le_sum fun i _ => h i
    _ = (n + 1) * heightsBoundedBy := by simp

theorem log_nat_mul_le_twice_log {a b L : ℕ} (ha : a ≤ L) (hb : b ≤ L) :
    Real.log ((a * b : ℕ)) ≤ 2 * Real.log (L : ℕ) := by
  rcases Nat.eq_zero_or_pos (a * b) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg L
    linarith
  · have h2 : a * b ≤ L ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul ha hb
    have h3 : Real.log ((L : ℝ) ^ 2) = 2 * Real.log (L : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h3]
    apply Real.log_le_log (by exact_mod_cast h)
    exact_mod_cast h2

theorem combination_height_inequalities {c g H Hc BoxInputIndex : ℝ} (hc : 0 ≤ c) (hg : 1 ≤ g) (hH : 0 ≤ H)
    (hHEstimate : 0 ≤ Hc) (hL : 0 ≤ BoxInputIndex) :
    2 * Hc + (c * ((g + 1) * H) + c * (2 * BoxInputIndex)) + 2 * BoxInputIndex ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * BoxInputIndex) ∧
      c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * BoxInputIndex)) + c * (2 * BoxInputIndex) ≤
        (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * BoxInputIndex) := by
  have hcg : 0 ≤ c * g := mul_nonneg hc (by linarith)
  have hGH2 : 0 ≤ (g + 1) * H := mul_nonneg (by linarith) hH
  constructor
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * BoxInputIndex) -
        (2 * Hc + (c * ((g + 1) * H) + c * (2 * BoxInputIndex)) + 2 * BoxInputIndex) =
        Hc * (c * g + c + (g - 1)) + (g + 1) * H * (c ^ 2 + c + 1) + 2 * (c + 1) ^ 2 * BoxInputIndex := by
      ring
    have t1 : 0 ≤ Hc * (c * g + c + (g - 1)) := mul_nonneg hHEstimate (by linarith)
    have t2 : 0 ≤ (g + 1) * H * (c ^ 2 + c + 1) :=
      mul_nonneg hGH2 (add_nonneg (add_nonneg (sq_nonneg c) hc) zero_le_one)
    have hEstimate13 : 0 ≤ 2 * (c + 1) ^ 2 * BoxInputIndex := mul_nonneg (by positivity) hL
    linarith
  · have e : (c + 1) * ((g + 1) * (Hc + (c + 1) * H) + 2 * (c + 2) * BoxInputIndex) -
        (c * ((g + 1) * Hc + c * ((g + 1) * H) + (g + 1) * H + (c + 2) * (2 * BoxInputIndex)) + c * (2 * BoxInputIndex)) =
        (g + 1) * Hc + (c + 1) * ((g + 1) * H) + 4 * BoxInputIndex := by
      ring
    have t1 : 0 ≤ (g + 1) * Hc := mul_nonneg (by linarith) hHEstimate
    have t2 : 0 ≤ (c + 1) * ((g + 1) * H) := mul_nonneg (by linarith) hGH2
    linarith

theorem degree_compatible_poly_sum_div_linear {ι : Type} [Fintype ι] {t y : K}
    (hStepError : Transcendental F t) {g : ℕ} (hg : 1 ≤ g) {H Hc : ℝ} (hH : 0 ≤ H) (hHEstimate : 0 ≤ Hc)
    (f : ι → K) (hf : ∀ l, DegreeCompatible F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (hPSpec : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (hENonneg : E ≠ 0) (hE : E.natDegree ≤ 1)
    (hApprox3 : ∀ j, ht (E.coeff j) ≤ Hc) :
    DegreeCompatible F t y ((Fintype.card ι + 2) * g + 1)
      ((Fintype.card ι + 1) * ((g + 1) * (Hc + (Fintype.card ι + 1) * H) +
        2 * (Fintype.card ι + 2) * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))))
      ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  choose A B hB hA hBAux hAH hB8 auxiliaryBlockCompatibility using hf
  obtain ⟨Q, hQ⟩ : ∃ Q : ι → F[X], Q = fun l => ∏ l', if l' = l then (1 : F[X]) else B l' :=
    ⟨_, rfl⟩
  have hLimit : aeval t E ≠ 0 := fun h => hStepError ⟨E, hENonneg, h⟩
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have hQRelation : ∀ l, Q l * B l = ∏ l', B l' := by
    intro l
    have h1 : B l = ∏ l', if l' = l then B l' else 1 := by simp
    rw [hQ, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l' _ => ?_
    split_ifs with h <;> simp [h]
  have hQAux : ∀ l, (Q l).natDegree ≤ Fintype.card ι * g := by
    intro l
    rw [hQ]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => by
      split_ifs <;> simp [hBAux]).trans (by simp))
  have hProdDeg : (∏ l', B l').natDegree ≤ Fintype.card ι * g :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun l' _ => hBAux l').trans
      (by simp))
  have hCoeffBound : ∀ i, (∑ l, C (P l * Q l) * A l).coeff i = ∑ l, P l * Q l * (A l).coeff i := by
    intro i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
  have hTermDeg : ∀ i l, (P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
    fun i l => natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
      (add_le_add (hP l) (hQAux l))) ((hA l).2 i))
  have hpQ : ∀ l, truncatedCoeffHeight (Fintype.card ι * g) (Q l) ≤ Fintype.card ι * ((g + 1) * H) +
      Fintype.card ι * Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) := by
    intro l
    have h := polyHeight_prod_le Finset.univ (fun l' => if l' = l then (1 : F[X]) else B l') g
      (fun l' _ => by split_ifs <;> simp [hBAux])
    rw [hcard] at h
    have h2 : ∑ l' ∈ Finset.univ, truncatedCoeffHeight g (if l' = l then (1 : F[X]) else B l') ≤
        ∑ _l' ∈ (Finset.univ : Finset ι), (g + 1) * H := by
      refine Finset.sum_le_sum fun l' _ => ?_
      split_ifs
      · exact coeff_height_sum_le2 g fun j => by rw [coeff_one]; split_ifs <;> simp [hH]
      · exact coeff_height_sum_le2 g (hB8 l')
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
    rw [hQ]
    beta_reduce at h ⊢
    linarith
  refine ⟨∑ l, C (P l * Q l) * A l, E * ∏ l, B l,
    mul_ne_zero hENonneg (Finset.prod_ne_zero_iff.mpr fun l _ => hB l), ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (natDegree_C_mul_le _ _).trans ((hA l).1.trans (by nlinarith))
  · rw [hCoeffBound i]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (hTermDeg i l).trans (by nlinarith)
  · exact natDegree_mul_le.trans (by nlinarith)
  · rw [hCoeffBound i]
    have hSumDeg : (∑ l, P l * Q l * (A l).coeff i).natDegree ≤ g + Fintype.card ι * g + g :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => hTermDeg i l
    have h1 := ht_coeff_le_polyHeight hSumDeg j
    have h2 := polyHeight_sum_le Finset.univ (fun l => P l * Q l * (A l).coeff i)
      (g + Fintype.card ι * g + g)
    rw [hcard] at h2
    have hLocalBound := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have lA2 : Real.log (((g + Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_nat_mul_le_twice_log (by nlinarith) (by nlinarith)
    have hBoundAux2 : Real.log (((g + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_nat_mul_le_twice_log (by nlinarith) (by nlinarith)
    have hInclusionBound : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_nat_mul_le_twice_log (by nlinarith) (by nlinarith)
    have lambdaNNReal : Real.log (((g + Fintype.card ι * g + g + 2) * (g + Fintype.card ι * g + g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_nat_mul_le_twice_log (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hPointwise : ∀ l, truncatedCoeffHeight (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        (g + 1) * Hc + Fintype.card ι * ((g + 1) * H) + (g + 1) * H +
          (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ))) := by
      intro l
      have m1 := polyHeight_mul_le (natDegree_mul_le.trans (add_le_add (hP l) (hQAux l)))
        ((hA l).2 i)
      have rho_inv_mul_rho := polyHeight_mul_le (hP l) (hQAux l)
      have q := hpQ l
      have p1 := coeff_height_sum_le2 g (hPSpec l)
      have a1 := coeff_height_sum_le2 g (fun j => hAH l i j)
      have hMulLe43 := mul_le_mul_of_nonneg_left hInclusionBound hc0
      linarith
    have hs : ∑ l ∈ Finset.univ, truncatedCoeffHeight (g + Fintype.card ι * g + g) (P l * Q l * (A l).coeff i) ≤
        ∑ _l ∈ (Finset.univ : Finset ι), ((g + 1) * Hc + Fintype.card ι * ((g + 1) * H) +
          (g + 1) * H + (Fintype.card ι + 2) * (2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)))) :=
      Finset.sum_le_sum fun l _ => hPointwise l
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
    have hMulLeAlt := mul_le_mul_of_nonneg_left lambdaNNReal hc0
    have hb := (combination_height_inequalities (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH hHEstimate hLocalBound).2
    linarith
  · have hN : (E * ∏ l', B l').natDegree ≤ 1 + Fintype.card ι * g :=
      natDegree_mul_le.trans (add_le_add hE hProdDeg)
    have h1 := ht_coeff_le_polyHeight hN j
    have h2 := polyHeight_mul_le hE hProdDeg
    have h3 := polyHeight_prod_le Finset.univ B g (fun l _ => hBAux l)
    rw [hcard] at h3
    have h4 : ∑ l ∈ Finset.univ, truncatedCoeffHeight g (B l) ≤ ∑ _l ∈ (Finset.univ : Finset ι), (g + 1) * H :=
      Finset.sum_le_sum fun l _ => coeff_height_sum_le2 g (hB8 l)
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h4
    have h5 := coeff_height_sum_le2 1 hApprox3
    norm_num at h5
    have hLocalBound := Real.log_natCast_nonneg ((Fintype.card ι + 2) * g + 2)
    have l1 : Real.log (((1 + 2) * (Fintype.card ι * g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_nat_mul_le_twice_log (by nlinarith) (by nlinarith)
    have routing_lower_bound : Real.log (((Fintype.card ι * g + 2) * (g + 2) : ℕ)) ≤
        2 * Real.log (((Fintype.card ι + 2) * g + 2 : ℕ)) :=
      log_nat_mul_le_twice_log (by nlinarith) (by nlinarith)
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have routing_index_count_le_two_pow_T := mul_le_mul_of_nonneg_left routing_lower_bound hc0
    have hb := (combination_height_inequalities (c := (Fintype.card ι : ℝ)) (g := (g : ℝ)) hc0
      (by exact_mod_cast hg) hH hHEstimate hLocalBound).1
    linarith
  · have key : ∀ l, aeval t (P l * Q l) * (aeval t (B l) * f l) =
        aeval t (∏ l', B l') * (aeval t (P l) * f l) := by
      intro l
      rw [← hQRelation l]
      simp only [map_mul]
      ring
    rw [eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C]
    simp only [← auxiliaryBlockCompatibility]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [key]
    rw [← Finset.mul_sum, map_mul]
    field_simp

theorem ht_coeff_x_mul_le {F : Type} [Field F] [NumberField F] {p : F[X]} {H : ℝ}
    (hH : 0 ≤ H) (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) : ht ((X * p).coeff j) ≤ H := by
  cases j with
  | zero => simpa [coeff_X_mul_zero] using hH
  | succ n => rw [coeff_X_mul]; exact hp n

theorem coeff_height_linear_mul_le {F : Type} [Field F] [NumberField F] {E p : F[X]}
    {H hVanish13 : ℝ} (hH : 0 ≤ H) (hE : E.natDegree ≤ 1) (hApprox3 : ∀ j, ht (E.coeff j) ≤ hVanish13)
    (hp : ∀ j, ht (p.coeff j) ≤ H) (j : ℕ) :
    ht ((E * p).coeff j) ≤ 2 * (H + hVanish13) + Real.log 2 := by
  have heEstimate := Polynomial.eq_X_add_C_of_natDegree_le_one hE
  have h2 : (C (E.coeff 1) * X + C (E.coeff 0)) * p = C (E.coeff 1) * (X * p) + C (E.coeff 0) * p := by
    ring
  rw [heEstimate, h2, coeff_add, coeff_C_mul, coeff_C_mul]
  have h3 := ht_add_le (E.coeff 1 * (X * p).coeff j) (E.coeff 0 * p.coeff j)
  have h4 := ht_mul_le (E.coeff 1) ((X * p).coeff j)
  have h5 := ht_mul_le (E.coeff 0) (p.coeff j)
  have h6 := ht_coeff_x_mul_le hH hp j
  linarith [hApprox3 0, hApprox3 1, hp j]

theorem degree_compatible_const_mul_div_linear {t y f₀ : K} (hStepError : Transcendental F t) {g : ℕ} {H hVanish13 : ℝ}
    (hH : 0 ≤ H) (hHNonneg2 : 0 ≤ hVanish13) (hf : DegreeCompatible F t y g H f₀) (c : F) (E : F[X]) (hENonneg : E ≠ 0)
    (hE : E.natDegree ≤ 1) (hApprox3 : ∀ j, ht (E.coeff j) ≤ hVanish13) :
    DegreeCompatible F t y (g + 1) (2 * (H + hVanish13) + ht c + Real.log 2) (algebraMap F K c * f₀ / aeval t E) := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, auxiliaryBlockCompatibility⟩ := hf
  have hLimit : aeval t E ≠ 0 := fun h => hStepError ⟨E, hENonneg, h⟩
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := ht_nonneg c
  refine ⟨C (C c) * A, E * B, mul_ne_zero hENonneg hB, ⟨?_, fun i => ?_⟩, ?_, fun i j => ?_,
    fun j => ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (Nat.le_succ g))
  · rw [coeff_C_mul]
    exact (natDegree_C_mul_le _ _).trans ((hA.2 i).trans (Nat.le_succ _))
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_C_mul, coeff_C_mul]
    have := ht_mul_le c ((A.coeff i).coeff j)
    linarith [hAH i j]
  · have := coeff_height_linear_mul_le hH hE hApprox3 hB8 j
    linarith
  · rw [eval₂_mul, eval₂_C, ← auxiliaryBlockCompatibility, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    field_simp

end scaledCongruence

end PolynomialCombinationBounds
end ArithmeticResults.Curves2
