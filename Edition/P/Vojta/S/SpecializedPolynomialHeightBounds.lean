/- Reading edition
Specializes integer multivariate polynomials to one variable by substituting field values,
bounding degree, coefficient absolute values and root heights, with sharper nonarchimedean
estimates via ultrametric sums.
-/

import P.Vojta.C.CoordinateRatioHeightEstimates

noncomputable section

namespace ArithmeticCore.Vojta

open Module Coordinates4 BogomolovMiyaokaYauTheory CoordinateRatioHeights
open scoped Classical

namespace SpecializedPolynomialHeight

variable {κ k : Type} [Fintype κ] [Field k] (p : MvPolynomial (Option κ) ℤ) (a : κ → k)

def specializeToPolynomial : Polynomial k :=
  ∑ m ∈ p.support, Polynomial.monomial (m none) ((p.coeff m : k) * ∏ j, a j ^ m (some j))

theorem eval2_specialize_eq_aeval {k' : Type} [Field k'] (σ : k →+* k') (t : k') :
    (specializeToPolynomial p a).eval₂ σ t = MvPolynomial.aeval (fun o : Option κ => o.elim t (σ ∘ a)) p := by
  rw [specializeToPolynomial, Polynomial.eval₂_finsetSum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval₂_monomial, Fintype.prod_option]
  simp [mul_comm, mul_assoc]

theorem sum_exponents_le_total_degree3 {m : Option κ →₀ ℕ} (hm : m ∈ p.support) : m none + ∑ j, m (some j) ≤ p.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_option] at this

theorem natDegree_specialize_le2 : (specializeToPolynomial p a).natDegree ≤ p.totalDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hm => (Polynomial.natDegree_monomial_le _).trans
    ((Nat.le_add_right _ _).trans (sum_exponents_le_total_degree3 p hm))

theorem nonarch_sum_le_bound {ι : Type} {v : AbsoluteValue k ℝ} (hNonarch11 : IsNonarchimedean v) (s : Finset ι) (f : ι → k) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (fun c => v c ≤ B) (fun c d hc hd => (hNonarch11 c d).trans (max_le hc hd)) (by simpa using hB) h

theorem absolute_value_int_cast_bounds (v : AbsoluteValue k ℝ) (c : ℤ) : v c ≤ c.natAbs ∧ (IsNonarchimedean v → v c ≤ 1) := by
  have : v c = v (c.natAbs : k) := by
    obtain ⟨n, rfl | rfl⟩ := c.eq_nat_or_neg <;> simp
  rw [this]
  exact ⟨v.apply_nat_le_self _, fun hNonarch11 => hNonarch11.apply_natCast_le_one (by simp) (by simp)⟩

theorem specialized_coeff_bounds (v : AbsoluteValue k ℝ) (i : ℕ) : v ((specializeToPolynomial p a).coeff i) ≤
    (∑ m ∈ p.support, (p.coeff m).natAbs : ℕ) * max 1 (⨆ j, v (a j)) ^ p.totalDegree ∧
    (IsNonarchimedean v → v ((specializeToPolynomial p a).coeff i) ≤ max 1 (⨆ j, v (a j)) ^ p.totalDegree) := by
  have h : ∀ m ∈ p.support, v ((Polynomial.monomial (m none) ((p.coeff m : k) * ∏ j, a j ^ m (some j))).coeff i) ≤
      v (p.coeff m) * max 1 (⨆ j, v (a j)) ^ p.totalDegree := fun m hm => by
    rw [Polynomial.coeff_monomial]
    split_ifs
    · rw [map_mul, map_prod]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (le_max_left _ _)
        ((Nat.le_add_left _ _).trans (sum_exponents_le_total_degree3 p hm)))) (v.nonneg _)
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => ?_
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (le_max_of_le_right (le_ciSup (Finite.bddAbove_range fun j => v (a j)) j)) _
    · rw [map_zero]; positivity
  rw [specializeToPolynomial, Polynomial.finsetSum_coeff]
  refine ⟨(v.sum_le _ _).trans ?_, fun hNonarch11 => nonarch_sum_le_bound hNonarch11 _ _ (by positivity) fun m hm => (h m hm).trans ?_⟩
  · rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => (h m hm).trans (mul_le_mul_of_nonneg_right (absolute_value_int_cast_bounds v _).1 (by positivity))
  · exact mul_le_of_le_one_left (by positivity) ((absolute_value_int_cast_bounds v _).2 hNonarch11)

theorem leading_coeff_mul_max_root_le (v : AbsoluteValue k ℝ) {q : Polynomial k} {y : k} (hy : q.eval y = 0) {B : ℝ}
    (h : ∀ i, v (q.coeff i) ≤ B) : v q.leadingCoeff * max 1 (v y) ≤ (q.natDegree + 1) * B ∧
      (IsNonarchimedean v → v q.leadingCoeff * max 1 (v y) ≤ B) := by
  have hB : 0 ≤ B := (v.nonneg _).trans (h 0)
  have hd : 0 ≤ q.natDegree * B := by positivity
  rcases le_or_gt (v y) 1 with h1 | h1
  · rw [max_eq_left h1, mul_one]
    have : v q.leadingCoeff ≤ B := h _
    exact ⟨by linarith, fun _ => this⟩
  have p1 : 0 < v y := one_pos.trans h1
  have hValPos := v.pos_iff.1 p1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hy
  have e : q.leadingCoeff * y = -∑ i ∈ Finset.range q.natDegree, q.coeff i * y ^ i * (y / y ^ q.natDegree) := by
    rw [← Finset.sum_mul, eq_neg_of_add_eq_zero_left hy, Polynomial.leadingCoeff]
    field_simp
  have t : ∀ i ∈ Finset.range q.natDegree, v (q.coeff i * y ^ i * (y / y ^ q.natDegree)) ≤ B := fun i hi => by
    rw [mul_assoc, ← mul_div_assoc, ← pow_succ, map_mul, map_div₀, map_pow, map_pow]
    exact (mul_le_of_le_one_right (v.nonneg _) ((div_le_one (by positivity)).2
      (pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)))).trans (h i)
  rw [max_eq_right h1.le, ← map_mul, e, v.map_neg]
  refine ⟨(v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B t).trans ?_), fun hNonarch11 => nonarch_sum_le_bound hNonarch11 _ _ hB t⟩
  rw [Finset.card_range, nsmul_eq_mul]
  linarith

theorem specialized_root_log_bound {y : k} (h0 : specializeToPolynomial p a ≠ 0) (hy : (specializeToPolynomial p a).eval y = 0) (v : AbsoluteValue k ℝ) :
    Real.log (v (specializeToPolynomial p a).leadingCoeff) + Real.log (max 1 (v y)) ≤
      p.totalDegree * Real.log (max 1 (⨆ j, v (a j))) + (polynomialSize3 p + 1) ^ 2 ∧ (IsNonarchimedean v →
    Real.log (v (specializeToPolynomial p a).leadingCoeff) + Real.log (max 1 (v y)) ≤
      p.totalDegree * Real.log (max 1 (⨆ j, v (a j)))) := by
  have p1 := v.pos (Polynomial.leadingCoeff_ne_zero.2 h0)
  rw [← Real.log_mul p1.ne' (by positivity), ← Real.log_pow]
  refine ⟨?_, fun hNonarch11 => Real.log_le_log (by positivity) ((leading_coeff_mul_max_root_le v hy fun i => (specialized_coeff_bounds p a v i).2 hNonarch11).2 hNonarch11)⟩
  have h1 := (leading_coeff_mul_max_root_le v hy fun i => (specialized_coeff_bounds p a v i).1).1
  have h2 : (((specializeToPolynomial p a).natDegree : ℝ) + 1) * (∑ m ∈ p.support, (p.coeff m).natAbs : ℕ) ≤ (polynomialSize3 p + 1) ^ 2 := by
    have := natDegree_specialize_le2 p a
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (by unfold polynomialSize3; omega) (by unfold polynomialSize3; omega)
  rw [← mul_assoc] at h1
  have h3 := Real.log_le_log (by positivity) (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
  rw [Real.log_mul (x := _ ^ 2) (by positivity) (by positivity)] at h3
  have := Real.log_le_self (x := ((polynomialSize3 p : ℝ) + 1) ^ 2) (by positivity)
  linarith

end SpecializedPolynomialHeight

open SpecializedPolynomialHeight in
theorem coefficientHeight_holds : RootBoundsOfRationalPlacesAndData := by
  intro hP hAux κ _ p σ a y t hy ht'
  have := Fintype.ofFinite κ
  have hD : p.totalDegree ≤ polynomialSize3 p := Nat.le_add_right _ _
  refine ⟨?_, fun F _ _ _ hF => ?_⟩
  · have h0 : specializeToPolynomial p a ≠ 0 := fun h => ht' (by rw [← eval2_specialize_eq_aeval, h, Polynomial.eval₂_zero])
    have hy' : (specializeToPolynomial p a).eval y = 0 := (eval2_specialize_eq_aeval p a (RingHom.id _) y).trans hy
    obtain ⟨E, _, _, _, T, hE⟩ := exists_number_field_supporting_family hP (Option (Option κ))
      fun o => o.elim (specializeToPolynomial p a).leadingCoeff fun o => o.elim y a
    have hA := (hP.sum E T (Fin 1) ![y] fun i => by simpa using hE (some none)).2
    have hH := (hP.sum E T κ a fun i => hE (some (some i))).2
    have := height_le_of_local_log_bounds hAux T (p := 1) (q := 0) (n := p.totalDegree) (e := (polynomialSize3 p + 1) ^ 2) (hE none) hA.symm hH.symm hH.symm
      fun v => by simpa using specialized_root_log_bound p a h0 hy' v
    have h1 : 0 ≤ ht a := height_nonneg24 _
    have h2 : (p.totalDegree : ℝ) ≤ (polynomialSize3 p + 1) ^ 2 := by
      exact_mod_cast hD.trans (by nlinarith)
    have := mul_le_mul_of_nonneg_right h2 h1
    linarith
  · choose a' ha using hF
    obtain rfl : a = algebraMap F Qbar ∘ a' := funext fun j => (ha j).symm
    refine ⟨specializeToPolynomial p a', fun h => ht' ?_, (natDegree_specialize_le2 p a').trans hD, (eval2_specialize_eq_aeval p a' _ y).trans hy⟩
    have := eval2_specialize_eq_aeval p a' (σ.comp (algebraMap F Qbar)) t
    rw [h, Polynomial.eval₂_zero] at this
    exact this.symm

end ArithmeticCore.Vojta
