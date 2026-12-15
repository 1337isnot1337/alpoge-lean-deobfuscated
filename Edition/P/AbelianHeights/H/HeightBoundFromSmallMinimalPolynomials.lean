/- Reading edition
Bounds absolute values of scaled roots of integer polynomials with small coefficients,
deduces a multiplicative height bound for algebraic tuples, and proves the logarithmic
height bound statement for parameter-free families.
-/

module
public import P.AbelianHeights.H.HeightGapAuxiliaryStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.H.HeightOfRootsWithHomogeneousCoefficients

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype

namespace heightBound11

theorem exists_univariate_of_isEmpty {τ : Type} [IsEmpty τ] {e : ℕ} {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0)
    (hb : Bounded2 e H) : ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ e ∧ (∀ k, |p.coeff k| ≤ 2 ^ e) ∧
      ∀ {K : Type} [CommRing K] (t : Option τ → K), aeval t H = Polynomial.aeval (t none) p := by
  classical
  have hs : ∀ s : Option τ →₀ ℕ, s = Finsupp.single none (s none) := by
    intro s
    refine Finsupp.ext fun o => ?_
    cases o with
    | none => simp
    | some t => exact isEmptyElim t
  have hCoeffZero : ∀ k, e < k → H.coeff (Finsupp.single none k) = 0 := by
    intro k hk
    by_contra hNonzero
    have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNonzero)
    rw [Finsupp.sum_single_index rfl] at h
    have := hb.1
    omega
  have hbound : ∀ s, (H.coeff s).natAbs ≤ 2 ^ e := by
    intro s
    by_cases hMemSupport5 : s ∈ H.support
    · exact le_trans (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hMemSupport5) hb.2
    · have : H.coeff s = 0 := by simpa [MvPolynomial.mem_support_iff] using hMemSupport5
      simp [this]
  set p : Polynomial ℤ := ∑ k ∈ Finset.range (e + 1),
    Polynomial.monomial k (H.coeff (Finsupp.single none k)) with hp
  have hcoeff : ∀ k, p.coeff k = H.coeff (Finsupp.single none k) := by
    intro k
    rw [hp, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact (hCoeffZero k (by omega)).symm
  have hHExpand : H = ∑ k ∈ Finset.range (e + 1),
      MvPolynomial.monomial (Finsupp.single none k) (H.coeff (Finsupp.single none k)) := by
    ext s
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [hs s]
    simp only [(Finsupp.single_injective _).eq_iff, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hCoeffZero _ (by omega)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hH
    ext s
    rw [hs s, ← hcoeff, h0]
    simp
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    exact hCoeffZero k (by exact_mod_cast hk)
  · intro k
    rw [hcoeff, Int.abs_eq_natAbs]
    exact_mod_cast hbound _
  · intro K _ t
    conv_lhs => rw [hHExpand]
    rw [hp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.aeval_monomial, Polynomial.aeval_monomial, Finsupp.prod_single_index (by simp)]

theorem abv_leadingCoeff_mul_root_le {L : Type} [Field L] [CharZero L] {e : ℕ} {q : Polynomial ℤ}
    (hq : q ≠ 0) (hIndexWeightEq : q.natDegree ≤ e) (hcoeff : ∀ k, |q.coeff k| ≤ 2 ^ e) {a : L}
    (ha : Polynomial.aeval a q = 0) (v : AbsoluteValue L ℝ) :
    v ((q.leadingCoeff : L) * a) ≤ 1 + e * 2 ^ (e * e) ∧
      (IsNonarchimedean v → v ((q.leadingCoeff : L) * a) ≤ 1) := by
  set n := q.natDegree
  set c := q.leadingCoeff
  have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hLeadCoeff : q.coeff n = c := Polynomial.coeff_natDegree
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero h0
    have h1 : ((q.coeff 0 : ℤ) : L) = 0 := by
      have h2 := ha
      rw [hconst, Polynomial.aeval_C] at h2
      simpa using h2
    apply hc0
    rw [← hLeadCoeff, h0]
    exact_mod_cast h1
  set b : ℕ → L := fun j => ((q.coeff j * c ^ (n - 1 - j) : ℤ) : L) with hb
  have hrel : ((c : L) * a) ^ n + ∑ j ∈ Finset.range n, b j * ((c : L) * a) ^ j = 0 := by
    have h := ha
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ] at h
    simp only [zsmul_eq_mul] at h
    have e1 : ((c : L) * a) ^ n = (c : L) ^ (n - 1) * ((q.coeff n : L) * a ^ n) := by
      rw [hLeadCoeff, mul_pow, show (c : L) ^ n = (c : L) ^ (n - 1) * c by rw [← pow_succ]; congr 1; omega]
      ring
    have e2 : ∀ j ∈ Finset.range n, b j * ((c : L) * a) ^ j = (c : L) ^ (n - 1) * ((q.coeff j : L) * a ^ j) := by
      intro j hj
      have hj := Finset.mem_range.mp hj
      have hPowSplit : (c : L) ^ (n - 1) = (c : L) ^ (n - 1 - j) * (c : L) ^ j := by
        rw [← pow_add]
        congr 1
        omega
      simp only [hb]
      push_cast
      rw [hPowSplit, mul_pow]
      ring
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, e1]
    linear_combination (c : L) ^ (n - 1) * h
  have hCoeffBound : ∀ j < n, |q.coeff j * c ^ (n - 1 - j)| ≤ 2 ^ (e * e) := by
    intro j hj
    rw [abs_mul, abs_pow]
    have hc' : |c| ≤ 2 ^ e := by rw [← hLeadCoeff]; exact hcoeff _
    calc |q.coeff j| * |c| ^ (n - 1 - j) ≤ 2 ^ e * (2 ^ e) ^ (n - 1 - j) := by
          gcongr
          exact hcoeff j
      _ = (2 ^ e) ^ (n - 1 - j + 1) := by ring
      _ ≤ (2 ^ e) ^ e := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      _ = 2 ^ (e * e) := by rw [← pow_mul]
  have hA : ∀ j < n, v (b j) ≤ (2 : ℝ) ^ (e * e) * 1 ^ (n - j) := by
    intro j hj
    rw [one_pow, mul_one]
    refine (ArithmeticCore.HeightUnderFieldExtension.absolute_value_int_cast_le v _).trans ?_
    rw [← Int.cast_abs]
    exact_mod_cast hCoeffBound j hj
  refine ⟨?_, fun hWitness => ?_⟩
  · have h := (ArithmeticCore.HeightUnderFieldExtension.abv_root_le_of_coeff_bound v (by positivity) zero_le_one hA hrel).1
    refine h.trans ?_
    rw [mul_one]
    have : (n : ℝ) ≤ e := by exact_mod_cast hIndexWeightEq
    gcongr
  · have hB : ∀ j < n, v (b j) ≤ 1 * 1 ^ (n - j) := by
      intro j _
      rw [one_pow, mul_one]
      exact hWitness.apply_intCast_le_one (by simp) v.map_one (fun a ↦ v.map_neg a)
    have h := (ArithmeticCore.HeightUnderFieldExtension.abv_root_le_of_coeff_bound v zero_le_one zero_le_one hB hrel).2 hWitness
    simpa using h

open AdmissibleAbsValues in
theorem mulHeight_le_of_small_polys {L ι : Type} [Field L] [CharZero L] [AdmissibleAbsValues L] [Fintype ι] {e : ℕ}
    (hι : Fintype.card ι ≤ e) (x : ι → L) (p : ι → Polynomial ℤ) (hp0 : ∀ l, p l ≠ 0)
    (hIndexWeightEq : ∀ l, (p l).natDegree ≤ e) (hcoeff : ∀ l k, |(p l).coeff k| ≤ 2 ^ e)
    (hAevalZero19 : ∀ l, Polynomial.aeval (x l) (p l) = 0) :
    mulHeight x ≤ ((2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e))) ^ totalWeight L := by
  classical
  set c : ι → L := fun l => (((p l).leadingCoeff : ℤ) : L) with hcEq
  have hc0 : ∀ l, c l ≠ 0 := fun l => by
    simpa [hcEq] using Polynomial.leadingCoeff_ne_zero.mpr (hp0 l)
  set N : L := ∏ l, c l with hN
  have hNNe : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hc0 l
  have hsplit : ∀ l, (N • x) l = (∏ l' ∈ Finset.univ.erase l, c l') * (c l * x l) := by
    intro l
    rw [Pi.smul_apply, smul_eq_mul, hN, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l)]
    ring
  have hAbsBound : ∀ (v : AbsoluteValue L ℝ) l, v (c l) ≤ 2 ^ e := by
    intro v l
    refine (ArithmeticCore.HeightUnderFieldExtension.absolute_value_int_cast_le v _).trans ?_
    rw [← Int.cast_abs, Polynomial.leadingCoeff]
    exact_mod_cast hcoeff l _
  have hValBound := fun v l => abv_leadingCoeff_mul_root_le (hp0 l) (hIndexWeightEq l) (hcoeff l) (hAevalZero19 l) v
  have hD : (1 : ℝ) ≤ 2 ^ (e * e) * (1 + e * 2 ^ (e * e)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_right (by positivity))
  have h := ArithmeticCore.HeightUnderFieldExtension.mul_height_le_of_local_bounds4 (K := L) (y := N • x) (w := fun _ : Unit => (1 : L))
    (T := 0) (Function.ne_iff.mpr ⟨(), one_ne_zero⟩) hD ?_ ?_
  · rwa [mulHeight_smul_eq_mulHeight x hNNe, pow_zero, mul_one] at h
  · intro v l
    rw [pow_zero, mul_one, hsplit, map_mul, map_prod]
    gcongr
    · calc ∏ l' ∈ Finset.univ.erase l, v (c l') ≤ ∏ _l' ∈ Finset.univ.erase l, (2 : ℝ) ^ e :=
            Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l' _ => hAbsBound v l'
        _ = (2 ^ e) ^ (Finset.univ.erase l).card := Finset.prod_const _
        _ ≤ (2 ^ e) ^ e := pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
            ((Finset.card_erase_le).trans (by simpa using hι))
        _ = 2 ^ (e * e) := by rw [← pow_mul]
    · exact (hValBound v l).1
  · intro v hWitness l
    rw [pow_zero, hsplit, map_mul, map_prod]
    refine mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun l' _ => ?_) (v.nonneg _)
      ((hValBound v l).2 hWitness)
    simp only [hcEq]
    exact hWitness.apply_intCast_le_one (by simp) v.map_one (fun a ↦ v.map_neg a)

theorem combined_bound_le_growth {G : ℕ → ℕ} (hG : Good G) (e : ℕ) :
    2 ^ (e * e) * (1 + e * 2 ^ (e * e)) ≤ G^[9] e := by
  have h0 : e ≤ G^[0] e := le_rfl
  have h1 : e * e ≤ G^[1] e := hG.val_prod_le_add h0 h0
  have h2 : 2 ^ (e * e) ≤ G^[2] e := hG.two_pow_le_growth h1
  have h3 : e * 2 ^ (e * e) ≤ G^[3] e := hG.val_prod_le_add (hG.up h0 (by norm_num)) h2
  have h4 : 1 + e * 2 ^ (e * e) ≤ G^[4] e :=
    hG.val_add_le (hG.up (le_trans (by norm_num) (hG.thousand_le_iterate e)) (by norm_num)) h3
  have h5 : 2 ^ (e * e) * (1 + e * 2 ^ (e * e)) ≤ G^[5] e := hG.val_prod_le_add (hG.up h2 (by norm_num)) h4
  exact hG.up h5 (by norm_num)

end heightBound11

open heightBound11 AdmissibleAbsValues in
public theorem height_bound_holds : heightBound11 := by
  intro G hG _ e E ι F _ _ _ w x hτ polyQBasis hEstimate
  classical
  haveI := hτ
  have hAevalZero19 : ∀ l, ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ e ∧ (∀ k, |p.coeff k| ≤ 2 ^ e) ∧
      Polynomial.aeval (x l) p = 0 := by
    intro l
    obtain ⟨H, hHNonneg, hErrorBound, hHSpec⟩ := polyQBasis.2.2 l
    obtain ⟨p, hp0, hpd, hpc, hpe⟩ := exists_univariate_of_isEmpty hHNonneg hErrorBound
    refine ⟨p, hp0, hpd, hpc, ?_⟩
    let f : Option E.τ → ι := fun o => o.elim l fun t => isEmptyElim t
    have h1 : aeval w (rename f H) = 0 := by
      have hwf : w ∘ f = fun o => o.elim (w l) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact isEmptyElim t
      rw [aeval_rename, hwf]
      exact hHSpec
    have h2 := hEstimate _ h1
    rw [aeval_rename, hpe] at h2
    simpa [f] using h2
  choose p hp0 hpd hpc hpr using hAevalZero19
  have hH := mulHeight_le_of_small_polys polyQBasis.2.1 x p hp0 hpd hpc hpr
  have hD : (0 : ℝ) < 2 ^ (e * e) * (1 + e * 2 ^ (e * e)) := by positivity
  have hC : (2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e)) ≤ (G^[9] e : ℝ) := by
    exact_mod_cast combined_bound_le_growth hG e
  rw [logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight x)
      ≤ Real.log (((2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e))) ^ totalWeight F) :=
        Real.log_le_log (mulHeight_pos x) hH
    _ = finrank ℚ F * Real.log ((2 : ℝ) ^ (e * e) * (1 + e * 2 ^ (e * e))) := by
        rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
    _ ≤ finrank ℚ F * (G^[9] e : ℝ) := by
        gcongr
        exact (Real.log_le_sub_one_of_pos hD).trans (by linarith)
    _ = (G^[9] e : ℝ) * finrank ℚ F := mul_comm _ _

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
