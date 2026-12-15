/- Reading edition
Combines polynomial degree, derivative coefficient, and Laurent series estimates to bound
the seminorm of a derivative discriminant witness using forty additional growth
iterations.
-/

import P.GeometricBounds.Q.QuarticIterationBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.logGrowthBound
open QuarticIterationBounds

variable {R : Type} [CommRing R] {g : ℕ}

private theorem seminorm_nat_cast_le (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : R) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : R) + 1) ≤ ν (k : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem le_two_pow_self5 (s : ℕ) : s ≤ 2 ^ s := Nat.lt_two_pow_self.le

private theorem mul_le_ex_of_le_add_two {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_ex_comp_apply_rev (k m s : ℕ) : ex^[k] (ex^[m] s) = ex^[m + k] s := by
  rw [← Function.iterate_add_apply, Nat.add_comm]

private theorem finsupp_sum_fin_two (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem total_degree_X_pow_le (i : Fin 2) (k : ℕ) : (X i ^ k : MvPolynomial (Fin 2) R).totalDegree ≤ k := by
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem weighted_leading_total_degree_le {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial (Fin 2) R}
    (hF : HasWeightedLeadingTerms a b F) : F.totalDegree ≤ b := by
  have hG : (F - X 1 ^ a + X 0 ^ b).totalDegree ≤ b := by
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    have hw := hF m hm
    rw [finsupp_sum_fin_two]
    by_contra hc
    have h1 : b * a ≤ (m 0 + m 1) * a := Nat.mul_le_mul_right a (not_le.mp hc).le
    have h2 : m 1 * a ≤ m 1 * b := Nat.mul_le_mul_left (m 1) hab
    nlinarith
  have hF' : F = (F - X 1 ^ a + X 0 ^ b) + X 1 ^ a - X 0 ^ b := by ring
  rw [hF']
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le hG ((total_degree_X_pow_le 1 a).trans hab))) (total_degree_X_pow_le 0 b))

private theorem total_degree_pderiv_one_le (F : MvPolynomial (Fin 2) R) : (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  conv_lhs => unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m + Finsupp.single 1 1 ∈ F.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    intro h
    rw [h, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree hm'
  rw [finsupp_sum_fin_two] at this ⊢
  simp only [Finsupp.add_apply, Finsupp.single_apply] at this
  simp at this
  omega

private theorem pderiv_coeff_seminorm_bound (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {F : MvPolynomial (Fin 2) R} {E : ℕ}
    (hIndexWeightEq : F.totalDegree ≤ 2 ^ E) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ E) (m : Fin 2 →₀ ℕ) :
    ν ((pderiv 1 F).coeff m) ≤ 2 ^ (2 * E) := by
  rw [coeff_pderiv]
  by_cases h0 : F.coeff (m + Finsupp.single 1 1) = 0
  · rw [h0, zero_mul, map_zero]
    positivity
  · have hm' : m + Finsupp.single 1 1 ∈ F.support := mem_support_iff.2 h0
    have hdm := le_totalDegree hm'
    rw [finsupp_sum_fin_two] at hdm
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hdm
    simp at hdm
    have hk : m 1 + 1 ≤ 2 ^ E := by omega
    have hn : ν ((m 1 : R) + 1) ≤ 2 ^ E := by
      have := seminorm_nat_cast_le ν hν (m 1 + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hk)
    calc ν (F.coeff (m + Finsupp.single 1 1) * ((m 1 : R) + 1))
        ≤ ν (F.coeff (m + Finsupp.single 1 1)) * ν ((m 1 : R) + 1) := map_mul_le_mul ν _ _
      _ ≤ 2 ^ E * 2 ^ E := mul_le_mul (hc _) hn (by positivity) (by positivity)
      _ = 2 ^ (2 * E) := by rw [← pow_add, two_mul]

private theorem is_linear_approach_mono (additionLawsExistIff : SeminormBoundRules) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : HasBoundedCoeffs ν s y)
    (hs : s ≤ s') : HasBoundedCoeffs ν s' y :=
  ((additionLawsExistIff R ν hν).2.1 s y h).1 s' hs

private theorem norm_add_bound (additionLawsExistIff : SeminormBoundRules) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} (hs : 1 ≤ s) {y z : R⸨X⸩}
    (hy : HasBoundedCoeffs ν s y) (hz : HasBoundedCoeffs ν s z) : HasBoundedCoeffs ν (2 * s) (y + z) := by
  have h := (additionLawsExistIff R ν hν).2.2.1 (Fin 2) Finset.univ ![y, z] s
    (by simpa using (Nat.pow_le_pow_right (by norm_num) hs : 2 ^ 1 ≤ 2 ^ s))
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

private theorem linear_approach_nat_substitution (additionLawsExistIff : SeminormBoundRules) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {C : SaturatedFiltration R g} {a s : ℕ} (hs : 1 ≤ s)
    (has_transfer : a ≤ s) (b : Fin a → ℕ) (hb : ∀ h, b h ≤ s) (hf : ∀ j ≤ a, HasBoundedCoeffs ν s (C.f j)) :
    HasBoundedCoeffs ν (8 * s) (C.subst_computed_inputs fun h => (b h : R)) := by
  have hSmulBound : ∀ h ∈ (Finset.univ : Finset (Fin a)), HasBoundedCoeffs ν (2 * s) ((b h : R) • C.f h) := by
    intro h _
    refine ((additionLawsExistIff R ν hν).2.1 s _ (hf h h.2.le)).2.2.2.1 _ ?_
    exact (seminorm_nat_cast_le ν hν _).trans (by exact_mod_cast (hb h).trans (le_two_pow_self5 s))
  have hsum := (additionLawsExistIff R ν hν).2.2.1 (Fin a) Finset.univ (fun h => (b h : R) • C.f h) (2 * s)
    (by simp; exact has_transfer.trans ((le_two_pow_self5 s).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) hSmulBound
  have h := norm_add_bound additionLawsExistIff hν (by omega) (is_linear_approach_mono additionLawsExistIff hν (hf a le_rfl) (by omega : s ≤ 2 * (2 * s))) hsum
  exact is_linear_approach_mono additionLawsExistIff hν h (by omega)

private theorem linear_approach_aeval_pderiv (additionLawsExistIff : SeminormBoundRules) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hIndexWeightEq : F.totalDegree ≤ s) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s)
    (hy : HasBoundedCoeffs ν s y) (hz : HasBoundedCoeffs ν s z) : HasBoundedCoeffs ν (ex^[6] s) (aeval ![y, z] (pderiv 1 F)) := by
  have h3 : s ≤ ex^[3] s := iterate_ex_le_of_le (Nat.zero_le 3) s
  have h4 : 2 * ex^[3] s ≤ ex^[4] s := by
    rw [show ex^[4] s = ex (ex^[3] s) from Function.iterate_succ_apply' ex 3 s]
    exact mul_le_ex_of_le_add_two (by omega)
  have hd : (pderiv 1 F).totalDegree ≤ ex^[4] s :=
    (total_degree_pderiv_one_le F).trans (hIndexWeightEq.trans (h3.trans (iterate_ex_le_of_le (by norm_num) s)))
  have hcd : ∀ m, ν ((pderiv 1 F).coeff m) ≤ 2 ^ ex^[4] s := fun m =>
    (pderiv_coeff_seminorm_bound ν hν (hIndexWeightEq.trans (h3.trans (le_two_pow_self5 _))) hc m).trans
      (pow_le_pow_right₀ (by norm_num) h4)
  have hsLeIterFour : s ≤ ex^[4] s := iterate_ex_le_of_le (Nat.zero_le 4) s
  have := (additionLawsExistIff R ν hν).2.2.2.1 (ex^[4] s) y z (pderiv 1 F) (is_linear_approach_mono additionLawsExistIff hν hy hsLeIterFour) (is_linear_approach_mono additionLawsExistIff hν hz hsLeIterFour) hd hcd
  have e : ex (ex (ex^[4] s)) = ex^[6] s := by rw [← iterate_ex_comp_apply_rev 2 4 s]; rfl
  rwa [e] at this

theorem derivative_discriminant_bound (hWittAux2 : MonicPairRelationBounds) (hHeightScale4 : SeminormBoundRules) {C : SaturatedFiltration R g} (hg : 0 < g) {t : R}
    {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R} (hd : C.IsDerivativeDiscriminantWitness t b b' d)
    (h₁ : IsMonicPole (2 * g) (C.f (2 * g))) (h₂ : IsMonicPole (2 * g + 1) (C.f (2 * g + 1)))
    (h₃ : IsMonicPole (4 * g + 2) (C.subst_computed_inputs fun h => (b h : R))) (h₄ : IsMonicPole (4 * g + 3) (C.subst_computed_inputs fun h => (b' h : R)))
    (h₅ : ∀ F₁, IsSemigroupRelation (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      IsMonicPole (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)))
    (h₆ : ∀ F₂, IsSemigroupRelation (4 * g + 2) (4 * g + 3) (C.subst_computed_inputs fun h => (b h : R)) (C.subst_computed_inputs fun h => (b' h : R)) F₂ →
      ∀ y : R⸨X⸩, IsMonicPole (4 * g ^ 2 - 1) y →
      IsMonicPole (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.subst_computed_inputs fun h => (b h : R), C.subst_computed_inputs fun h => (b' h : R)] (pderiv 1 F₂) +
        y * C.f (12 * (4 * g ^ 2 - 1) + 1)))
    (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (n : ℕ) (hn : 10000 * g ^ 4 ≤ ex^[n] g)
    (hf : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, HasBoundedCoeffs ν (ex^[n] g) (C.f j)) (ht : ν t ≤ 2 ^ ex^[n] g)
    (hb : ∀ h, b h ≤ ex^[n] g) (hb' : ∀ h, b' h ≤ ex^[n] g) :
    ν d ≤ 2 ^ ex^[n + 40] g := by
  obtain ⟨F₁, F₂, F₃, y, hF₁, hF₂, rfl, hySpec, rfl⟩ := hd
  set s₀ := ex^[n] g with hs₀
  set s₁ := ex s₀ with hs₁
  have hg2 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have hSqLe16 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have hTenThousandLeBase : 10000 ≤ s₀ := by omega
  have hBaseLeNext : s₀ ≤ s₁ := iterate_ex_le_of_le (Nat.zero_le 1) s₀
  have hEightBaseLeNext : 8 * s₀ ≤ s₁ := mul_le_ex_of_le_add_two (by omega)
  have hM : 4 * g + 3 ≤ 12 * (4 * g ^ 2 - 1) + 1 := by omega
  have hf₁ : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, HasBoundedCoeffs ν s₁ (C.f j) := fun j hj => is_linear_approach_mono hHeightScale4 hν (hf j hj) hBaseLeNext
  have hfb : HasBoundedCoeffs ν s₁ (C.subst_computed_inputs fun h => (b h : R)) :=
    is_linear_approach_mono hHeightScale4 hν (linear_approach_nat_substitution hHeightScale4 hν (by omega) (by omega) b hb (fun j hj => hf j (by omega))) hEightBaseLeNext
  have hCombinationBound : HasBoundedCoeffs ν s₁ (C.subst_computed_inputs fun h => (b' h : R)) :=
    is_linear_approach_mono hHeightScale4 hν (linear_approach_nat_substitution hHeightScale4 hν (by omega) (by omega) b' hb' (fun j hj => hf j (by omega))) hEightBaseLeNext
  have hCoprimeTwoG : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₁ : 2 * g * (2 * g + 1) ≤ s₁ := by
    have : 2 * g * (2 * g + 1) = 4 * g ^ 2 + 2 * g := by ring
    omega
  have hLastCoeffBound : HasBoundedCoeffs ν s₁ (C.f (2 * g)) := hf₁ (2 * g) (by omega)
  have hApproachSucc : HasBoundedCoeffs ν s₁ (C.f (2 * g + 1)) := hf₁ (2 * g + 1) (by omega)
  have hc₁ := ((hWittAux2 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) hCoprimeTwoG h₁ h₂).2 F₁ hF₁).2.2 ν s₁ hν
    hLastCoeffBound hApproachSucc hab₁
  have hy₀ := linear_approach_aeval_pderiv hHeightScale4 hν ((weighted_leading_total_degree_le (by omega) hF₁.1).trans (by omega)) hc₁
    hLastCoeffBound hApproachSucc
  have hBaseLeIterSix : s₀ ≤ ex^[6] s₁ := hBaseLeNext.trans (iterate_ex_le_of_le (Nat.zero_le 6) s₁)
  have hTwiceSixLeSeven : 2 * ex^[6] s₁ ≤ ex^[7] s₁ := by
    rw [show ex^[7] s₁ = ex (ex^[6] s₁) from Function.iterate_succ_apply' ex 6 s₁]
    exact mul_le_ex_of_le_add_two (by omega)
  have hy : HasBoundedCoeffs ν (ex^[7] s₁) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) :=
    is_linear_approach_mono hHeightScale4 hν (((hHeightScale4 R ν hν).2.1 _ _ hy₀).2.2.2.1 t
      (ht.trans (pow_le_pow_right₀ (by norm_num) hBaseLeIterSix))) hTwiceSixLeSeven
  have hCoprimeFourG : (4 * g + 2).Coprime (4 * g + 3) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₂ : (4 * g + 2) * (4 * g + 3) ≤ s₁ := by
    have : (4 * g + 2) * (4 * g + 3) = 16 * g ^ 2 + 20 * g + 6 := by ring
    omega
  have hc₂ := ((hWittAux2 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) hCoprimeFourG h₃ h₄).2 F₂ hF₂).2.2 ν s₁ hν
    hfb hCombinationBound hab₂
  have hw₀ := linear_approach_aeval_pderiv hHeightScale4 hν ((weighted_leading_total_degree_le (by omega) hF₂.1).trans (by omega)) hc₂ hfb hCombinationBound
  have hSixLeSeven : ex^[6] s₁ ≤ ex^[7] s₁ := iterate_ex_le_of_le (by norm_num) s₁
  have hNextLeIterSeven : s₁ ≤ ex^[7] s₁ := iterate_ex_le_of_le (Nat.zero_le 7) s₁
  have hTwiceSevenSuccLeEight : 2 * ex^[7] s₁ + 1 ≤ ex^[8] s₁ := by
    rw [show ex^[8] s₁ = ex (ex^[7] s₁) from Function.iterate_succ_apply' ex 7 s₁]
    have := mul_le_ex_of_le_add_two (c := 3) (x := ex^[7] s₁) (by omega)
    omega
  have hCombinedBound := ((hHeightScale4 R ν hν).2.1 _ _ hy).2.2.2.2.1 _ (is_linear_approach_mono hHeightScale4 hν (hf₁ _ le_rfl) hNextLeIterSeven)
  have hw : HasBoundedCoeffs ν (2 * ex^[8] s₁) (aeval ![C.subst_computed_inputs fun h => (b h : R), C.subst_computed_inputs fun h => (b' h : R)] (pderiv 1 F₂) +
      t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)) :=
    norm_add_bound hHeightScale4 hν (by omega) (is_linear_approach_mono hHeightScale4 hν hw₀ (hSixLeSeven.trans (by omega))) (is_linear_approach_mono hHeightScale4 hν hCombinedBound hTwiceSevenSuccLeEight)
  have hTwiceEightLeNine : 2 * ex^[8] s₁ ≤ ex^[9] s₁ := by
    rw [show ex^[9] s₁ = ex (ex^[8] s₁) from Function.iterate_succ_apply' ex 8 s₁]
    exact mul_le_ex_of_le_add_two (by omega)
  set A := 4 * g ^ 2 - 1 with hA
  have hAPos : 0 < A := by omega
  have hCoprimeA : A.Coprime (13 * A + 1) := (Nat.coprime_mul_right_add_right A 1 13).2 (Nat.coprime_one_right _)
  have hFirstPolyBound := h₅ F₁ hF₁
  have hSecondPolyBound := h₆ F₂ hF₂ _ hFirstPolyBound
  have hNextLeIterNine : s₁ ≤ ex^[9] s₁ := iterate_ex_le_of_le (Nat.zero_le 9) s₁
  have hProductLeIterNine : A * (13 * A + 1) ≤ ex^[9] s₁ := by
    have e1 : A * (13 * A + 1) ≤ 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) = 208 * g ^ 4 + 4 * g ^ 2 := by ring
    omega
  have hc₃ := ((hWittAux2 R A (13 * A + 1) _ _ hAPos (by omega) hCoprimeA hFirstPolyBound hSecondPolyBound).2 F₃ hySpec).2.2 ν (ex^[9] s₁) hν
    (is_linear_approach_mono hHeightScale4 hν hy (iterate_ex_le_of_le (by norm_num) s₁)) (is_linear_approach_mono hHeightScale4 hν hw hTwiceEightLeNine) hProductLeIterNine 0
  refine hc₃.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [iterate_ex_comp_apply_rev, hs₁, show ex s₀ = ex^[1] s₀ from rfl, iterate_ex_comp_apply_rev, hs₀, iterate_ex_comp_apply_rev]
  exact iterate_ex_le_of_le (by omega) g

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.logGrowthBound
