/- Reading edition
Duplicate excerpt showing Fricke function values and Weierstrass difference ratios at the
j = 0 or 1728 CM points form a finite algebraic set, with valuation extension.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart3
public import P.Consequences.R.RamificationSumOverPrimesAbovePart3
public import P.Consequences.M.ModularJAtEllipticFixedPointsPart3
public import P.Consequences.M.ModularJInvariantUnderSLTwoPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma modular_reduction_inv_mul_eq_one_both (p : ℕ) (γ : SL(2, ℤ)) :
    γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 ∧
      (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B = 1 →
      A.map ((↑) : ℤ → ZMod p) * B.map ((↑) : ℤ → ZMod p) = 1 := by
    intro A B h
    have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
    simpa [map_mul, RingHom.mapMatrix_apply] using this
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  · rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma fricke_function_smul (hFrickeInv : frickeInvariance) (k : Fin 3) (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    frickeFunction k p a (γ • τ) = frickeFunction k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ := by
  have h := hFrickeInv k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ
  rwa [Matrix.mulVec_mulVec, (modular_reduction_inv_mul_eq_one_both p γ).1, Matrix.one_mulVec] at h

private def nonzeroVectorPerm {p : ℕ} (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : M' * M = 1)
    (h₂ : M * M' = 1) : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0} where
  toFun i := ⟨M *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₁, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  invFun i := ⟨M' *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₂, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  left_inv i := Subtype.ext (by
    change M' *ᵥ (M *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec])
  right_inv i := Subtype.ext (by
    change M *ᵥ (M' *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec])

private lemma modularJ_referencePoint {c : ℕ} (hc : c = 0 ∨ c = 1728) : modularJ (ellipticReferencePoint c) = c := by
  rcases hc with rfl | rfl
  · have h : ellipticReferencePoint 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [ellipticReferencePoint, UpperHalfPlane.ρ]
    rw [h, modular_j_rho_eq_zero]
    simp
  · have h : ellipticReferencePoint 1728 = UpperHalfPlane.I := by simp [ellipticReferencePoint]
    rw [h, modular_j_I_eq_1728]
    norm_num

private lemma torsionWeierstrassP_zero (p : ℕ) (τ : ℍ) : torsionWeierstrassP p 0 τ = 0 := by
  simp [torsionWeierstrassP, torsionPoint, PeriodPair.weierstrassP_zero]

private lemma is_integral_rat_of_mem_cyclotomic_integers (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : z ∈ cyclotomicIntegers p) : IsIntegral ℚ z := by
  have hζ : IsIntegral ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    rw [h]
    exact isIntegral_one
  have hle : cyclotomicIntegers p ≤ (integralClosure ℚ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma isIntegral_of_root_monic {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hc : ∀ n, IsIntegral ℚ (Q.coeff n)) {x : ℂ} (hx : Q.eval x = 0) : IsIntegral ℚ x := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (integralClosure ℚ ℂ) ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have h : IsIntegral (integralClosure ℚ ℂ) x :=
    ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩
  exact isIntegral_trans x h

private lemma isIntegral_frickeFunction (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hSymmPoly : SymmetricFunctionsPolynomialInJ)
    (p : ℕ) [Fact p.Prime] {τ₀ : ℍ} (hj : IsIntegral ℚ (modularJ τ₀)) (k : Fin 3)
    (v : Fin 2 → ZMod p) : IsIntegral ℚ (frickeFunction k p v τ₀) := by
  by_cases hWitness : v = 0
  · subst hWitness
    have h : frickeFunction k p 0 τ₀ = 0 := by fin_cases k <;> simp [frickeFunction, torsionWeierstrassP_zero]
    rw [h]
    exact isIntegral_zero
  let F : {v : Fin 2 → ZMod p // v ≠ 0} → ℍ → ℂ := fun i τ =>
    frickeScale k p * frickeFunction k p i.1 τ
  have hβ : ∀ i : {v : Fin 2 → ZMod p // v ≠ 0}, ∃ β : ℕ → ℂ,
      (∀ n, β n ∈ cyclotomicIntegers p) ∧ HasShiftedQExpansion p p (F i) β := fun i => hFrickeExp k p i.1 i.2
  choose β hBetaMem17 hBetaSpec15 using hβ
  have hRewrite2 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0},
      ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ := by
    intro γ
    obtain ⟨h₁, h₂⟩ := modular_reduction_inv_mul_eq_one_both p γ
    refine ⟨nonzeroVectorPerm _ _ h₁ h₂, fun i τ => ?_⟩
    simp only [F, nonzeroVectorPerm, Equiv.coe_fn_mk]
    rw [fricke_function_smul hFrickeInv]
  have hsym := hSymmPoly (cyclotomicIntegers p) ⊤ {v : Fin 2 → ZMod p // v ≠ 0} F p p
    (fun i n => ⟨β i n, hBetaMem17 i n⟩) (Fact.out : p.Prime).pos hRewrite2 (fun _ _ => Submodule.mem_top)
    (fun i τ => (hBetaSpec15 i).2 τ)
  set s := Finset.univ.val.map fun i => F i τ₀ with hs
  have hesymm : ∀ m, IsIntegral ℚ (s.esymm m) := by
    intro m
    obtain ⟨P, -, -, hP⟩ := hsym m
    rw [hP τ₀, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem (integralClosure ℚ ℂ) fun n _ => ?_
    exact Subalgebra.mul_mem _ (is_integral_rat_of_mem_cyclotomic_integers p (P.coeff n).2)
      (Subalgebra.pow_mem _ hj _)
  have hRoot5 : IsIntegral ℚ (F ⟨v, hWitness⟩ τ₀) := by
    refine isIntegral_of_root_monic (Q := (s.map fun a => Polynomial.X - Polynomial.C a).prod)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a)
      (fun n => ?_) ?_
    · by_cases hn : n ≤ Multiset.card s
      · rw [Multiset.prod_X_sub_C_coeff s hn]
        exact (isIntegral_one.neg.pow _).mul (hesymm _)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact isIntegral_zero
    · refine Polynomial.isRoot_of_mem_roots ?_
      rw [Polynomial.roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have hm : (frickeScale k p : ℂ) ≠ 0 := by
    simp [frickeScale, (Fact.out : p.Prime).ne_zero]
  have h : frickeFunction k p v τ₀ = ((frickeScale k p : ℚ)⁻¹ : ℚ) • F ⟨v, hWitness⟩ τ₀ := by
    rw [Rat.smul_def]
    simp only [F]
    push_cast
    field_simp
  rw [h]
  exact hRoot5.smul _

private lemma finite_nthRoot_preimage {V : Set ℂ} (hV : V.Finite) {n : ℕ} (hn : 0 < n) :
    {y : ℂ | y ^ n ∈ V}.Finite := by
  refine (hV.biUnion fun z _ => (Polynomial.nthRoots n z).toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨y ^ n, hy, (Polynomial.mem_nthRoots hn).2 rfl⟩

private lemma wpDifferenceRatio_cm_cases {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728) (hIndexJ : latticeJ τ = c)
    (p : ℕ) (a b : Fin 2 → ZMod p) :
    wpDifferenceRatio p a b τ = 0 ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 2 = frickeFunction 1 p a τ ∧ y₂ ^ 2 = frickeFunction 1 p b τ ∧
        wpDifferenceRatio p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 4)) ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 3 = frickeFunction 2 p a τ ∧ y₂ ^ 3 = frickeFunction 2 p b τ ∧
        wpDifferenceRatio p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 2)) := by
  have hDeltaDef2 : latticeDiscriminant τ = (latticeC4 τ ^ 3 - latticeC6 τ ^ 2) / 1728 := rfl
  have hR : wpDifferenceRatio p a b τ = (torsionWeierstrassP p a τ - torsionWeierstrassP p b τ) ^ 12 / latticeDiscriminant τ ^ 2 := rfl
  have h1 : frickeFunction 1 p a τ = latticeC4 τ ^ 2 * torsionWeierstrassP p a τ ^ 2 / latticeDiscriminant τ := rfl
  have hFirst : frickeFunction 1 p b τ = latticeC4 τ ^ 2 * torsionWeierstrassP p b τ ^ 2 / latticeDiscriminant τ := rfl
  have h2 : frickeFunction 2 p a τ = latticeC6 τ * torsionWeierstrassP p a τ ^ 3 / latticeDiscriminant τ := rfl
  have h2' : frickeFunction 2 p b τ = latticeC6 τ * torsionWeierstrassP p b τ ^ 3 / latticeDiscriminant τ := rfl
  have hJ' : latticeC4 τ ^ 3 / latticeDiscriminant τ = c := hIndexJ
  generalize latticeDiscriminant τ = D at hDeltaDef2 hR h1 hFirst h2 h2' hJ'
  generalize latticeC4 τ = C₄ at hDeltaDef2 h1 hFirst hJ'
  generalize latticeC6 τ = C₆ at hDeltaDef2 h2 h2'
  generalize torsionWeierstrassP p a τ = xa at hR h1 h2
  generalize torsionWeierstrassP p b τ = stageCost at hR hFirst h2'
  rw [hR, h1, hFirst, h2, h2']
  by_cases hD : D = 0
  · left
    simp [hD]
  rcases hc with rfl | rfl
  · have hCFourZero : C₄ = 0 := by simpa [hD] using hJ'
    have hCSixSq : C₆ ^ 2 = -1728 * D := by
      rw [hDeltaDef2, hCFourZero]
      ring
    have hCSixNeZero : C₆ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination hCSixSq / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₆) (by norm_num : 0 < 3)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD hCSixNeZero
    right; right
    refine ⟨xa / s, stageCost / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow,    show s ^ 12 = (s ^ 3) ^ 4 by ring, hs]
      field_simp
      rw [show C₆ ^ 4 = (C₆ ^    2) ^ 2 by ring, hCSixSq]
      ring
  · have h3 : C₄ ^ 3 = 1728 * D := by
      field_simp at hJ'
      push_cast at hJ'
      linear_combination hJ'
    have hCSixSq : C₆ = 0 := by
      have h : C₆ ^ 2 = 0 := by
        linear_combination 1728 * hDeltaDef2 + h3
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have hCFourZero : C₄ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination -h3 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₄ ^ 2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD fun h => hCFourZero (pow_eq_zero_iff (by norm_num) |>.1 h)
    right; left
    refine ⟨xa / s, stageCost / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow, show s ^ 12 = (s ^ 2) ^ 6 by ring, hs]
      field_simp
      rw [show C₄ ^ 12 = (C₄ ^ 3) ^ 4 by ring, h3]
      ring

theorem cm_values_finite_algebraic (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hWpUnits : wpDifferenceUnits)
    (hOrbitPoly : orbitPolynomialIntegral) (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hIndexJ : latticeJEqJ) (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : c = 0 ∨ c = 1728) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧ ∀ (γ : SL(2, ℤ)) (k : Fin 3)
      (a b : Fin 2 → ZMod p), frickeFunction k p a (γ • ellipticReferencePoint c) ∈ S ∧
        wpDifferenceRatio p a b (γ • ellipticReferencePoint c) ∈ S := by
  have hj : modularJ (ellipticReferencePoint c) = c := modularJ_referencePoint hc
  have hIntegralQ : IsIntegral ℚ (modularJ (ellipticReferencePoint c)) := by
    rw [hj, ← map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap
  have hint : ∀ k v, IsIntegral ℚ (frickeFunction k p v (ellipticReferencePoint c)) :=
    isIntegral_frickeFunction hFrickeInv hFrickeExp hSymmPoly p hIntegralQ
  set V : Set ℂ := Set.range fun q : Fin 3 × (Fin 2 → ZMod p) =>
    frickeFunction q.1 p q.2 (ellipticReferencePoint c) with hV
  have hStructure : V.Finite := Set.finite_range _
  have hIntegrand : ∀ z ∈ V, IsIntegral ℚ z := by
    rintro _ ⟨q, rfl⟩
    exact hint q.1 q.2
  have hChartMem : ∀ (γ : SL(2, ℤ)) k a, frickeFunction k p a (γ • ellipticReferencePoint c) ∈ V := fun γ k a =>
    ⟨(k, ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a), (fricke_function_smul hFrickeInv k p γ a _).symm⟩
  let D : ℕ → ℂ → Set ℂ := fun n r => (fun y : ℂ × ℂ => (y.1 - y.2) ^ 12 * r) ''
    ({y : ℂ | y ^ n ∈ V} ×ˢ {y : ℂ | y ^ n ∈ V})
  have hDf : ∀ n r, 0 < n → (D n r).Finite := fun n r hn =>
    ((finite_nthRoot_preimage hStructure hn).prod (finite_nthRoot_preimage hStructure hn)).image _
  have hNondeg4 : ∀ n r, 0 < n → IsIntegral ℚ r → ∀ z ∈ D n r, IsIntegral ℚ z := by
    rintro n r hn hr _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ((((hIntegrand _ hy₁).of_pow hn).sub ((hIntegrand _ hy₂).of_pow hn)).pow 12).mul hr
  have hr : ∀ m : ℕ, IsIntegral ℚ (1 / 1728 ^ m : ℂ) := fun m => by
    have h := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 1 / 1728 ^ m)
    simpa using h
  refine ⟨V ∪ D 2 (1 / 1728 ^ 4) ∪ D 3 (1 / 1728 ^ 2) ∪ {0}, ?_, ?_, ?_⟩
  · exact ((hStructure.union (hDf 2 _ (by norm_num))).union (hDf 3 _ (by norm_num))).union
      (Set.finite_singleton 0)
  · rintro s (((hs | hs) | hs) | hs)
    · exact (hIntegrand s hs).isAlgebraic
    · exact (hNondeg4 2 _ (by norm_num) (hr 4) s hs).isAlgebraic
    · exact (hNondeg4 3 _ (by norm_num) (hr 2) s hs).isAlgebraic
    · rw [Set.mem_singleton_iff.1 hs]
      exact isAlgebraic_zero
  · intro γ k a b
    refine ⟨Or.inl (Or.inl (Or.inl (hChartMem γ k a))), ?_⟩
    have hTransform10 : latticeJ (γ • ellipticReferencePoint c) = c := by rw [hIndexJ, modular_j_smul_eq, hj]
    rcases wpDifferenceRatio_cm_cases hc hTransform10 p a b with h | ⟨y₁, y₂, h₁, h₂, h⟩ | ⟨y₁, y₂, h₁, h₂, h⟩
    · exact Or.inr h
    · refine Or.inl (Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩))
      · change y₁ ^ 2 ∈ V
        rw [h₁]
        exact hChartMem γ 1 a
      · change y₂ ^ 2 ∈ V
        rw [h₂]
        exact hChartMem γ 1 b
    · refine Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩)
      · change y₁ ^ 3 ∈ V
        rw [h₁]
        exact hChartMem γ 2 a
      · change y₂ ^ 3 ∈ V
        rw [h₂]
        exact hChartMem γ 2 b

theorem exists_subfield_extending_valuation {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (S : Set ℂ) (hS : S.Finite) (hAlgebraic37 : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), S ⊆ K ∧
      ValuationExtendsPrimeOrder ι w K hK v' := by
  set E : IntermediateField ℚ ℂ := ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S with hE
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (hAlgebraic37 s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have hEmbedding4 : ∀ x : L, ι x ∈ E := fun x => le_sup_left (a := ι.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra L E := (ι.codRestrict E hEmbedding4).toAlgebra
  have := w.isMaximal
  obtain ⟨Q, hQ2, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  let W : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ2.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have hIntegral10 : LiesAbovePrime2 W w := hQl.over.symm
  have he : 0 < relativeRamificationIndex (F := L) W := W.asIdeal.ramificationIdx_pos (𝓞 L)
  set e := relativeRamificationIndex (F := L) W with heDef2
  set c : ℝ≥0 := 2 ^ ((e : ℝ)⁻¹) with hc
  have hc1 : 1 < c := NNReal.one_lt_rpow (by norm_num) (by positivity)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  let inputCoord : Valuation E ℝ≥0 := (W.valuation E).map (WithZeroMulInt.toNNReal hc0)
    (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  let g : E.toSubfield →+* E := RingHom.id E
  refine ⟨E.toSubfield, hEmbedding4, inputCoord.comap g, fun s hs => le_sup_right (a := ι.toRatAlgHom.fieldRange)
    (IntermediateField.subset_adjoin ℚ S hs), ?_⟩
  intro x hx
  have hy : W.valuation E (algebraMap L E x) ≠ 0 := by simp [hx]
  change WithZeroMulInt.toNNReal hc0 (W.valuation E (algebraMap L E x)) = _
  rw [WithZeroMulInt.toNNReal_neg_apply hc0 hy]
  have hlog : (WithZero.unzero hy).toAdd = WithZero.log (W.valuation E (algebraMap L E x)) := by
    conv_rhs => rw [← WithZero.coe_unzero hy]
    rfl
  have hValEq : WithZero.log (W.valuation E (algebraMap L E x)) = -projectiveVanishingOrder W (algebraMap L E x) := by
    simp [projectiveVanishingOrder]
  rw [hlog, hValEq, vanishing_order_algebraMap_eq_mul_ramification hIntegral10 x, hc, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_intCast]
  congr 1
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  rfl

end ArithmeticResults
