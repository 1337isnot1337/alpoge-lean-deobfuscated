/- Reading edition
Proves analytic dependence, factorization, conditional separability and the root scaling
formula for the polynomial obtained by adjoining marked linear factors.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Polynomial

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding

variable {k d n : ℕ}

private lemma monicPolynomial_coeff_eq_self {D : ℕ} {P : ℂ[X]} (hP : P.Monic) (hD : P.natDegree = D) :
    monicPolyOfCoeffs (fun i : Fin D => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum, hD]
  rw [monicPolyOfCoeffs, ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) D]

private lemma monicPolynomial_monic_natDegree (b : Fin d → ℂ) : (monicPolyOfCoeffs b).Monic ∧ (monicPolyOfCoeffs b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [monicPolyOfCoeffs, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma combined_polynomial_factorization (u : MarkedPlanePresentation k d n) :
    monicPolyOfCoeffs (markedPolynomialCoeff (d + n) u) = monicPolyOfCoeffs u.1.2 * ∏ i, (X - C (u.2 i).1) := by
  obtain ⟨hm, hd⟩ := monicPolynomial_monic_natDegree u.1.2
  have hp : (∏ i, (X - C (u.2 i).1)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine monicPolynomial_coeff_eq_self (hm.mul hp) ?_
  rw [hm.natDegree_mul hp, hd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

private def HasAnalyticCoefficients {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ[X]) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun u => (f u).coeff j) univ

private lemma HasAnalyticCoefficients.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ[X]) :
    HasAnalyticCoefficients (fun _ : E => p) := fun _ => analyticOnNhd_const

private lemma HasAnalyticCoefficients.C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) : HasAnalyticCoefficients (fun u => C (g u)) := by
  intro j
  simp only [coeff_C]
  split_ifs
  · exact hg
  · exact analyticOnNhd_const

private lemma HasAnalyticCoefficients.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : HasAnalyticCoefficients f) (hg : HasAnalyticCoefficients g) : HasAnalyticCoefficients (fun u => f u + g u) := by
  intro j
  simp only [coeff_add]
  exact (hf j).add (hg j)

private lemma HasAnalyticCoefficients.sub2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : HasAnalyticCoefficients f) (hg : HasAnalyticCoefficients g) : HasAnalyticCoefficients (fun u => f u - g u) := by
  intro j
  simp only [coeff_sub]
  exact (hf j).sub (hg j)

private lemma HasAnalyticCoefficients.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : HasAnalyticCoefficients f) (hg : HasAnalyticCoefficients g) : HasAnalyticCoefficients (fun u => f u * g u) := by
  intro j
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hf x.1).mul (hg x.2)

private lemma HasAnalyticCoefficients.finset_sum13 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, HasAnalyticCoefficients (f i)) : HasAnalyticCoefficients (fun u => ∑ i ∈ s, f i u) := by
  intro j
  simp only [finsetSum_coeff]
  exact Finset.analyticOnNhd_fun_sum s fun i hi => hf i hi j

private lemma HasAnalyticCoefficients.finset_prod8 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, HasAnalyticCoefficients (f i)) : HasAnalyticCoefficients (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasAnalyticCoefficients.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma analytic_combined_coefficients (D : ℕ) : AnalyticOnNhd ℂ (markedPolynomialCoeff D : MarkedPlanePresentation k d n → Fin D → ℂ) univ := by
  have hm : HasAnalyticCoefficients (fun u : MarkedPlanePresentation k d n => monicPolyOfCoeffs u.1.2) := by
    unfold monicPolyOfCoeffs
    refine (HasAnalyticCoefficients.const _).add (HasAnalyticCoefficients.finset_sum13 _ fun i _ => ?_)
    refine (HasAnalyticCoefficients.C ?_).mul (HasAnalyticCoefficients.const _)
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : HasAnalyticCoefficients (fun u : MarkedPlanePresentation k d n => ∏ i, (X - C (u.2 i).1)) := by
    refine HasAnalyticCoefficients.finset_prod8 _ fun i _ => (HasAnalyticCoefficients.const _).sub2 (HasAnalyticCoefficients.C ?_)
    intro u _
    exact analyticAt_fst.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ × ℂ) i).analyticAt _ |>.comp analyticAt_snd)
  exact AnalyticOnNhd.pi fun i => (hm.mul hp) i

private lemma combined_product_separable (hCellsAtInfinity : RootMonodromy.RootCoveringProps) (hk : 0 < k) (u : MarkedPlanePresentation k d n)
    (hu : u.Good) : (monicPolyOfCoeffs u.1.2 * ∏ i, (X - C (u.2 i).1)).Separable := by
  obtain ⟨⟨hnorm, hsep⟩, hon, hinj⟩ := hu
  refine hsep.mul ((separable_prod_X_sub_C_iff).2 hinj) (IsCoprime.prod_right fun i _ => ?_)
  have hF : (u.1.F (u.2 i).1).Separable := (hon i).2.1
  have hNorm := (hCellsAtInfinity k d hk).2.2 u.1 |>.2.2.2.1 _ hF
  obtain ⟨m, hm, hmProp⟩ := hnorm (u.2 i).1
  obtain ⟨r, h1, h2⟩ := (hm.and hNorm).exists
  have hRootMultZero : (monicPolyOfCoeffs u.1.2).rootMultiplicity (u.2 i).1 = 0 := by omega
  have hNotRoot : ¬(monicPolyOfCoeffs u.1.2).IsRoot (u.2 i).1 := fun h =>
    (monicPolynomial_monic_natDegree u.1.2).1.ne_zero (rootMultiplicity_eq_zero_iff.1 hRootMultZero h)
  exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm

private lemma scale_combined_factorization {D : ℕ} (hD : D = d + n) (l : ℂ) (b : Fin d → ℂ) (a : Fin n → ℂ)
    (y : Fin D → ℂ) (h : monicPolyOfCoeffs b * ∏ i, (X - C (a i)) = ∏ i, (X - C (y i))) :
    monicPolyOfCoeffs (fun i : Fin d => l ^ (d - i : ℕ) * b i) * ∏ i, (X - C (l * a i)) = ∏ i, (X - C (l * y i)) := by
  subst hD
  rcases eq_or_ne l 0 with rfl | hl
  · have hb : (fun i : Fin d => (0 : ℂ) ^ (d - i : ℕ) * b i) = 0 := by
      ext i
      simp [Nat.sub_ne_zero_of_lt i.2]
    rw [hb]
    simp [monicPolyOfCoeffs, pow_add]
  · set q : ℂ[X] := C l⁻¹ * X
    have hLinComp : ∀ c : ℂ, X - C (l * c) = C l * (X - C c).comp q := fun c => by
      simp only [q, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1,
        one_mul]
    have hMonicScale : monicPolyOfCoeffs (fun i : Fin d => l ^ (d - i : ℕ) * b i) = C l ^ d * (monicPolyOfCoeffs b).comp q := by
      rw [monicPolyOfCoeffs, monicPolyOfCoeffs, add_comp, X_pow_comp, sum_comp, mul_add, Finset.mul_sum]
      congr 1
      · simp only [q, ← mul_assoc, ← mul_pow, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comp, C_comp, X_pow_comp, pow_sub₀ l hl i.2.le]
        have e : C l ^ d * (C (b i) * q ^ (i : ℕ)) = C (l ^ d * b i * l⁻¹ ^ (i : ℕ)) * X ^ (i : ℕ) := by
          simp only [q, map_mul, map_pow, mul_pow]
          ring
        rw [e, inv_pow]
        congr 2
        ring
    have hcomp : (monicPolyOfCoeffs b).comp q * ∏ i, (X - C (a i)).comp q = ∏ i, (X - C (y i)).comp q := by
      rw [← prod_comp, ← prod_comp, ← mul_comp, h]
    simp_rw [hMonicScale, hLinComp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    ring

theorem combined_polynomial_properties : CombinedPolynomialStep := by
  intro hMain k d n D hk hD
  subst hD
  refine ⟨analytic_combined_coefficients _, fun u => ⟨combined_polynomial_factorization u, fun hu => ?_, fun κ y hy => ?_⟩⟩
  · rw [combined_polynomial_factorization]
    exact combined_product_separable hMain.hCellsAtInfinity hk u hu
  · rw [combined_polynomial_factorization] at hy ⊢
    have := scale_combined_factorization rfl (κ ^ k) u.1.2 (fun i => (u.2 i).1) y hy
    simpa [MarkedPlanePresentation.scale_transfer_props, WeightedPlaneAndMonicCoefficients.scale_transfer_props, pow_mul] using this

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
