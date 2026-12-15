/- Reading edition
Defines a ring seminorm from minimal weighted coefficient sums of integer polynomial
presentations, proves its subadditivity and submultiplicativity, and shows how inverting
an integer clears denominators with controlled polynomial bounds.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

private def monomialDegree {σ : Type} (m : σ →₀ ℕ) : ℕ := m.sum fun _ e => e

private lemma monomialDegree_add {σ : Type} (a b : σ →₀ ℕ) : monomialDegree (a + b) = monomialDegree a + monomialDegree b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma monomialDegree_option {σ : Type} (m : Option σ →₀ ℕ) : monomialDegree m = m none + monomialDegree m.some :=
  Finsupp.sum_option_index m _ (fun _ => rfl) (fun _ _ _ => rfl)

private def weightedCoeffNorm {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs * c ^ monomialDegree m

private lemma lossWeight_eq_sum_of_subset {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : weightedCoeffNorm c P = ∑ m ∈ S, (P.coeff m).natAbs * c ^ monomialDegree m := by
  unfold weightedCoeffNorm
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

private lemma lossWeight_add_le {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    weightedCoeffNorm c (P + Q) ≤ weightedCoeffNorm c P + weightedCoeffNorm c Q := by
  classical
  rw [lossWeight_eq_sum_of_subset c (P + Q) (support_add (p := P) (q := Q)),
    lossWeight_eq_sum_of_subset c P Finset.subset_union_left, lossWeight_eq_sum_of_subset c Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

private lemma lossWeight_zero {σ : Type} (c : ℕ) : weightedCoeffNorm c (0 : MvPolynomial σ ℤ) = 0 := by
  simp [weightedCoeffNorm]

private lemma lossWeight_sum_le {σ ι : Type} (c : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    weightedCoeffNorm c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weightedCoeffNorm c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lossWeight_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (lossWeight_add_le c _ _).trans (Nat.add_le_add_left ih _)

private lemma lossWeight_monomial {σ : Type} (c : ℕ) (m : σ →₀ ℕ) (a : ℤ) :
    weightedCoeffNorm c (monomial m a) = a.natAbs * c ^ monomialDegree m := by
  classical
  rw [lossWeight_eq_sum_of_subset c _ support_monomial_subset]
  simp

private lemma weightedCoeffNorm_neg {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : weightedCoeffNorm c (-P) = weightedCoeffNorm c P := by
  simp [weightedCoeffNorm]

private lemma lossWeight_mul_le {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    weightedCoeffNorm c (P * Q) ≤ weightedCoeffNorm c P * weightedCoeffNorm c Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (lossWeight_sum_le c _ _).trans ?_
  rw [weightedCoeffNorm, weightedCoeffNorm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (lossWeight_sum_le c _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, lossWeight_monomial, monomialDegree_add, Int.natAbs_mul, pow_add]
  exact le_of_eq (by ring)

section Seminorm

variable {R σ : Type} [CommRing R] (γ : σ → R)

private def representationCosts (a : R) : Set ℕ := {n | ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ weightedCoeffNorm 2 P ≤ n}

private lemma sInf_costs_le {a : R} {P : MvPolynomial σ ℤ} (h : aeval γ P = a) :
    sInf (representationCosts γ a) ≤ weightedCoeffNorm 2 P :=
  Nat.sInf_le ⟨P, h, le_rfl⟩

private lemma exists_minimal_representation (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ weightedCoeffNorm 2 P ≤ sInf (representationCosts γ a) := by
  obtain ⟨P, hP⟩ := hγ a
  exact Nat.sInf_mem (s := representationCosts γ a) ⟨_, P, hP, le_rfl⟩

private lemma sInf_costs_neg_le (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    sInf (representationCosts γ (-a)) ≤ sInf (representationCosts γ a) := by
  obtain ⟨P, hP, hw⟩ := exists_minimal_representation γ hγ a
  refine (sInf_costs_le γ (P := -P) (by rw [map_neg, hP])).trans ?_
  rwa [weightedCoeffNorm_neg]

private def presentationSeminorm (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) : RingSeminorm R where
  toFun a := ((sInf (representationCosts γ a) : ℕ) : ℝ)
  map_zero' := by
    have h := sInf_costs_le γ (P := 0) (map_zero _)
    rw [lossWeight_zero] at h
    simp [Nat.le_zero.mp h]
  add_le' a b := by
    obtain ⟨P, hP, hwP⟩ := exists_minimal_representation γ hγ a
    obtain ⟨Q, hQ, hQBound38⟩ := exists_minimal_representation γ hγ b
    have h := sInf_costs_le γ (P := P + Q) (by rw [map_add, hP, hQ])
    exact_mod_cast h.trans ((lossWeight_add_le 2 P Q).trans (Nat.add_le_add hwP hQBound38))
  neg' a := by
    have h := sInf_costs_neg_le γ hγ (-a)
    rw [neg_neg] at h
    exact_mod_cast le_antisymm (sInf_costs_neg_le γ hγ a) h
  mul_le' a b := by
    obtain ⟨P, hP, hwP⟩ := exists_minimal_representation γ hγ a
    obtain ⟨Q, hQ, hQBound38⟩ := exists_minimal_representation γ hγ b
    have h := sInf_costs_le γ (P := P * Q) (by rw [map_mul, hP, hQ])
    exact_mod_cast h.trans ((lossWeight_mul_le 2 P Q).trans (Nat.mul_le_mul hwP hQBound38))

private lemma presentationSeminorm_apply (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    presentationSeminorm γ hγ a = ((sInf (representationCosts γ a) : ℕ) : ℝ) := rfl

end Seminorm

private lemma bounded_of_lossWeight_le {σ : Type} {P : MvPolynomial σ ℤ} {s : ℕ} (h : weightedCoeffNorm 2 P ≤ 2 ^ s) :
    Bounded2 s P := by
  refine ⟨Finset.sup_le fun m hm => ?_, ?_⟩
  · have hc : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm)
    have hm' : 2 ^ monomialDegree m ≤ 2 ^ s :=
      calc 2 ^ monomialDegree m ≤ (P.coeff m).natAbs * 2 ^ monomialDegree m := Nat.le_mul_of_pos_left _ hc
        _ ≤ weightedCoeffNorm 2 P := Finset.single_le_sum (f := fun m => (P.coeff m).natAbs * 2 ^ monomialDegree m)
            (fun _ _ => Nat.zero_le _) hm
        _ ≤ 2 ^ s := h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hm'
  · refine le_trans (Finset.sum_le_sum fun m _ => ?_) h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private lemma prod_option_elim {R σ : Type} [CommRing R] (x : σ → R) (t : R) (m : Option σ →₀ ℕ) :
    (m.prod fun o e => (fun o => o.elim t x) o ^ e) = t ^ m none * m.some.prod fun i e => x i ^ e :=
  Finsupp.prod_option_index m _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma exists_cleared_denominator {σ : Type} (N s : ℕ) (P : MvPolynomial (Option σ) ℤ) (hP : Bounded2 s P) :
    ∃ P₀ : MvPolynomial σ ℤ, Bounded2 (s * (N + 1)) P₀ ∧
      ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 →
        aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P := by
  have hSuppDegLe : ∀ m ∈ P.support, monomialDegree m ≤ s := fun m hm => (le_totalDegree hm).trans hP.1
  refine ⟨∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have h := hSuppDegLe m hm
    rw [monomialDegree_option] at h
    exact (show monomialDegree m.some ≤ s by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hN : (N + 1) ^ s ≤ 2 ^ (N * s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have hw : weightedCoeffNorm 1 (∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none))) ≤
        (N + 1) ^ s * 2 ^ s := by
      refine (lossWeight_sum_le 1 _ _).trans ?_
      calc ∑ m ∈ P.support, weightedCoeffNorm 1 (monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)))
          ≤ ∑ m ∈ P.support, (N + 1) ^ s * (P.coeff m).natAbs := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [lossWeight_monomial, one_pow, mul_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              mul_comm]
            exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le _ _)))
        _ = (N + 1) ^ s * ∑ m ∈ P.support, (P.coeff m).natAbs := by rw [Finset.mul_sum]
        _ ≤ (N + 1) ^ s * 2 ^ s := Nat.mul_le_mul_left _ hP.2
    have h1 : ∀ Q : MvPolynomial σ ℤ, ∑ a ∈ Q.support, (Q.coeff a).natAbs = weightedCoeffNorm 1 Q := by
      intro Q; simp [weightedCoeffNorm]
    rw [h1]
    refine hw.trans ((Nat.mul_le_mul_right _ hN).trans (le_of_eq ?_))
    rw [← pow_add]
    ring_nf
  · intro R _ x t h
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hk : m none ≤ s := by
      have := hSuppDegLe m hm
      rw [monomialDegree_option] at this
      omega
    have key : (N : R) ^ s * t ^ m none = (N : R) ^ (s - m none) := by
      have hs : (N : R) ^ s = (N : R) ^ (s - m none) * (N : R) ^ m none := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hs, mul_assoc, ← mul_pow, h, one_pow, mul_one]
    rw [prod_option_elim]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination (-((P.coeff m : R) * m.some.prod fun i e => x i ^ e)) * key

theorem polynomial_lift_and_denominator_bounds : PolynomialLiftAndDenominatorBounds := by
  refine ⟨fun R σ _ γ hγ => ⟨presentationSeminorm γ hγ, ?_, fun i => ?_, fun a s ha => ?_⟩,
    fun σ N s P hP => exists_cleared_denominator N s P hP⟩
  · rw [presentationSeminorm_apply]
    have h := sInf_costs_le γ (P := 1) (map_one _)
    have h1 : weightedCoeffNorm 2 (1 : MvPolynomial σ ℤ) = 1 := by
      rw [← C_1, C_apply, lossWeight_monomial]
      simp [monomialDegree]
    rw [h1] at h
    exact_mod_cast h
  · rw [presentationSeminorm_apply]
    have h := sInf_costs_le γ (P := X i) (aeval_X γ i)
    have h2 : weightedCoeffNorm 2 (X i : MvPolynomial σ ℤ) = 2 := by
      rw [X, lossWeight_monomial]
      simp [monomialDegree]
    rw [h2] at h
    exact_mod_cast h
  · rw [presentationSeminorm_apply] at ha
    obtain ⟨P, hP, hw⟩ := exists_minimal_representation γ hγ a
    have ha' : sInf (representationCosts γ a) ≤ 2 ^ s := by exact_mod_cast ha
    refine ⟨P, ?_, hP⟩
    have hb := bounded_of_lossWeight_le (hw.trans ha')
    exact ⟨hb.1.trans (Nat.le_succ s), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))⟩

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
