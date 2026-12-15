/- Reading edition
Proves integrality of products and derivatives of integral polynomials, and combines
uniformizer division and separable residue lemmas to produce Hensel data for Gauss
valuations.
-/

module
public import P.AbelianHeights.G.GaussValuationAndResidueStatements
public import P.AbelianHeights.R.ResidueReductionHenselLemmas
public import P.AbelianHeights.G.GaussValuationProof

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite.gaussValuationHenselData
open NumberField IsDedekindDomain
open scoped Polynomial

theorem le_exp_neg_one_of_lt_one3 {x : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hx : x < 1) :
    x ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log hx0] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega

section Ring
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring K)

theorem aeval_mem_of_integral_coeffs2 {q : F[X]} (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) {x : K}
    (hx : x ∈ O) : Polynomial.aeval x q ∈ O := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hq i)) (pow_mem hx i)

theorem mem_valuationSubring_of_monic_root2 {g : F[X]} (hg : g.Monic) (hc : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1)
    {θ : K} (hθ : Polynomial.aeval θ g = 0) : θ ∈ O := by
  have hlifts : g.map (algebraMap F K) ∈ Polynomial.lifts (algebraMap O K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (O.valuation_le_one_iff _).1 (hc k)⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts (hg.map _)
  have hI : IsIntegral O θ := ⟨q, hqm, by
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, hθ]⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hI
  rw [← hy]
  exact y.2

theorem mul_coeff_integral {p q : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) (i : ℕ) :
    O.valuation (algebraMap F K ((p * q).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_mul, map_sum]
  exact sum_mem fun x _ => by
    rw [map_mul]
    exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) ((O.valuation_le_one_iff _).1 (hq _))

theorem derivative_coeff_integral {p : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (i : ℕ) : O.valuation (algebraMap F K ((Polynomial.derivative p).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_derivative, map_mul]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) (by simpa using natCast_mem O (i + 1))

end Ring

theorem eq_one_of_mul_eq_one_of_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : b = 1 :=
  le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)

theorem of_sufficient_conditions (hG : GaussValuationEval) (hS : UniformizerDivisionAtSimpleRoot) (hR : SeparableResiduePolynomials) :
    gaussValuationHenselData := by
  intro L K _ _ _ _ n u θ w f A B D O hadj hMon hRoot hBezout hf hB hDBound hDAux hSubMem hValIff hrank
  set F := IntermediateField.adjoin L (Set.range u) with hF
  let uInF : Fin n → F := fun i => ⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial (Fin n) L →ₐ[L] F := MvPolynomial.aeval uInF
  have hψ : ∀ P, algebraMap F K (ψ P) = MvPolynomial.aeval u P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, ψ, MvPolynomial.aeval_X]; rfl
  have hcmp : ∀ a b : L, O.valuation (algebraMap L K a) ≤ O.valuation (algebraMap L K b) ↔
      w.valuation L a ≤ w.valuation L b := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have h1 : 0 < O.valuation (algebraMap L K b) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
    have h2 : 0 < w.valuation L b := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hb
    rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
      O.valuation_le_one_iff, hValIff]
  have hlt : ∀ c : L, O.valuation (algebraMap L K c) < 1 ↔ w.valuation L c < 1 := by
    intro c
    have h := hcmp 1 c
    simp only [map_one] at h
    exact lt_iff_lt_of_le_iff_le h
  have hGApplied := hG L K n u w O hSubMem hValIff fun q hqMem hq x hx hxi => (hrank q hqMem hq).2 x hx hxi
  have hValSurj : ∀ y : F, ∃ c : L, O.valuation (algebraMap F K y) = O.valuation (algebraMap L K c) := by
    intro y
    obtain ⟨r, hr, s, hs, hy⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    have hy' : algebraMap F K y = MvPolynomial.aeval u P / MvPolynomial.aeval u Q := hy
    rw [hy']
    rcases eq_or_ne P 0 with rfl | hP
    · exact ⟨0, by simp⟩
    rcases eq_or_ne Q 0 with rfl | hQ
    · exact ⟨0, by simp⟩
    obtain ⟨d, -, -, hWitness⟩ := hGApplied P hP
    obtain ⟨d', -, -, hv'⟩ := hGApplied Q hQ
    exact ⟨P.coeff d / Q.coeff d', by rw [map_div₀, map_div₀, map_div₀, hWitness, hv']⟩
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  have hPiLt : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  set piF : F := algebraMap L F π with hPiF
  have hMapPiEq : algebraMap F K piF = algebraMap L K π := (IsScalarTower.algebraMap_apply L F K π).symm
  have hPiBaseNeZero : piF ≠ 0 := (map_ne_zero _).2 hPiNeZero
  have hPiValLt : O.valuation (algebraMap F K piF) < 1 := by rw [hMapPiEq]; exact (hlt π).2 hPiLt
  have hPiValNe : O.valuation (algebraMap F K piF) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hPiBaseNeZero
  have hValLtOne4 : ∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K piF) := by
    intro y hy
    obtain ⟨c, hc⟩ := hValSurj y
    rw [hc] at hy ⊢
    rw [hMapPiEq, hcmp]
    have hw := (hlt c).1 hy
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    rw [hπ]
    exact le_exp_neg_one_of_lt_one3 ((Valuation.ne_zero_iff _).2 hc0) hw
  have hrk : ∀ x : K, x ≠ 0 → ∃ m : ℕ, O.valuation (algebraMap F K piF) ^ m ≤ O.valuation x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hrank π hPiNeZero hPiLt).1 x⁻¹
    refine ⟨k, ?_⟩
    have h := (O.valuation_le_one_iff _).2 hk
    have hx0 : 0 < O.valuation x := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hx
    simp only [map_mul, map_pow, map_inv₀] at h
    rw [← div_eq_mul_inv, div_le_one₀ hx0] at h
    rw [hMapPiEq]
    exact h
  set g : F[X] := f.map (ψ : MvPolynomial (Fin n) L →+* F) with hg
  have hgCoeffLe : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1 := by
    intro i
    rw [hg, Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (f.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (hSubMem (f.coeff i)).2 (hf i)
  have hgm : g.Monic := hMon.map _
  have hcomp : (algebraMap F K).comp (ψ : MvPolynomial (Fin n) L →+* F) =
      (MvPolynomial.aeval u).toRingHom := RingHom.ext hψ
  have hAevalG : Polynomial.aeval θ g = 0 := by
    rw [Polynomial.aeval_def, hg, Polynomial.eval₂_map, hcomp]
    exact hRoot
  have hThetaMem : θ ∈ O := mem_valuationSubring_of_monic_root2 O hgm hgCoeffLe hAevalG
  have hD0 : D ≠ 0 := by
    obtain ⟨d, hd⟩ := hDAux
    rintro rfl
    simp at hd
  have hValAevalD : O.valuation (MvPolynomial.aeval u D) = 1 := by
    obtain ⟨d, -, hmax, hWitness⟩ := hGApplied D hD0
    obtain ⟨d₀, hd₀⟩ := hDAux
    have hCoeffD : w.valuation L (D.coeff d) = 1 := le_antisymm (hDBound d) (hd₀ ▸ hmax d₀)
    rw [hWitness]
    refine le_antisymm ?_ ?_
    · have h := (hcmp (D.coeff d) 1).2 (by rw [hCoeffD, map_one])
      simpa using h
    · have h := (hcmp 1 (D.coeff d)).2 (by rw [hCoeffD, map_one])
      simpa using h
  set B' : F[X] := B.map (ψ : MvPolynomial (Fin n) L →+* F) with hB'
  have hBCoeffLe : ∀ i, O.valuation (algebraMap F K (B'.coeff i)) ≤ 1 := by
    intro i
    rw [hB', Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (B.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (hSubMem (B.coeff i)).2 (hB i)
  have hProdEq : Polynomial.aeval θ B' * Polynomial.aeval θ (Polynomial.derivative g) = MvPolynomial.aeval u D := by
    have h := congrArg (fun p => Polynomial.aeval θ (p.map (ψ : MvPolynomial (Fin n) L →+* F))) hBezout
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      map_add, map_mul, Polynomial.aeval_C] at h
    rw [← hg, ← hB', hAevalG, mul_zero, zero_add] at h
    rw [h]
    exact hψ D
  have hunit : O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 := by
    refine eq_one_of_mul_eq_one_of_le_one ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs2 O hBCoeffLe hThetaMem))
      ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs2 O (derivative_coeff_integral O hgCoeffLe) hThetaMem)) ?_
    rw [← map_mul, hProdEq, hValAevalD]
  have hgen : ∀ x : K, ∃ h : F[X], x = Polynomial.aeval θ h := by
    have hIntegral : IsIntegral F θ := ⟨g, hgm, by rw [← Polynomial.aeval_def]; exact hAevalG⟩
    have htop : IntermediateField.adjoin F {θ} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := L), hF,
        IntermediateField.adjoin_adjoin_left]
      exact hadj
    intro x
    have hx : x ∈ (IntermediateField.adjoin F {θ}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntegral.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨h, hh⟩ := hx
    exact ⟨h, hh.symm⟩
  have hS2 := hS F K O piF θ g hPiBaseNeZero hValLtOne4 hgm hgCoeffLe hAevalG hunit
  have hInduction : ∀ N : ℕ, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      Polynomial.aeval θ h ≠ 0 → O.valuation (algebraMap F K piF) ^ N ≤ O.valuation (Polynomial.aeval θ h) →
      ∃ k : ℕ, O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K piF) ^ k := by
    intro N
    induction N with
    | zero =>
      intro h hI _ hle
      refine ⟨0, ?_⟩
      rw [pow_zero] at hle ⊢
      exact le_antisymm ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs2 O hI hThetaMem)) hle
    | succ N ih =>
      intro h hI hhSpec hle
      by_cases h1 : O.valuation (Polynomial.aeval θ h) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hValLtOne19 : O.valuation (Polynomial.aeval θ h) < 1 :=
        lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs2 O hI hThetaMem)) h1
      obtain ⟨t, r, -, hr, htv, hFactorEq18⟩ := hS2 h hI hValLtOne19
      have hValFactor : O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K piF) * O.valuation (Polynomial.aeval θ r) := by
        have h' := congrArg O.valuation hFactorEq18
        rw [map_mul, map_mul, htv, one_mul] at h'
        exact h'
      have hr0 : Polynomial.aeval θ r ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at hValFactor
        exact hhSpec ((Valuation.zero_iff _).1 hValFactor)
      have hle' : O.valuation (algebraMap F K piF) ^ N ≤ O.valuation (Polynomial.aeval θ r) := by
        rw [hValFactor, pow_succ, mul_comm] at hle
        exact (mul_le_mul_iff_right₀ (zero_lt_iff.2 hPiValNe)).1 hle
      obtain ⟨k, hk⟩ := ih r hr hr0 hle'
      exact ⟨k + 1, by rw [hValFactor, hk, pow_succ, mul_comm]⟩
  have hpres : ∀ m : ℕ, ∀ x ∈ O, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      algebraMap F K (piF ^ m) * x = Polynomial.aeval θ h →
      ∃ h' t : F[X], (∀ i, O.valuation (algebraMap F K (h'.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h' := by
    intro m
    induction m with
    | zero =>
      intro x _ h hI hFactorEq18
      refine ⟨h, 1, hI, fun i => ?_, by simp, by rw [← hFactorEq18]; simp⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    | succ m ih =>
      intro x hx h hI hFactorEq18
      have hPiPowLt : O.valuation (algebraMap F K (piF ^ (m + 1))) < 1 := by
        rw [map_pow, map_pow]
        exact pow_lt_one₀ zero_le' hPiValLt (Nat.succ_ne_zero m)
      have hValLtOne19 : O.valuation (Polynomial.aeval θ h) < 1 := by
        rw [← hFactorEq18, map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)).trans_lt hPiPowLt
      obtain ⟨t₁, r, ht₁, hr, hStepRelation, hrEq⟩ := hS2 h hI hValLtOne19
      have hPiNe : algebraMap F K piF ≠ 0 := (map_ne_zero _).2 hPiBaseNeZero
      have hEqR : algebraMap F K (piF ^ m) * (x * Polynomial.aeval θ t₁) = Polynomial.aeval θ r := by
        apply mul_left_cancel₀ hPiNe
        rw [← hrEq, ← hFactorEq18, pow_succ, map_mul]
        ring
      have hx' : x * Polynomial.aeval θ t₁ ∈ O := mul_mem hx (aeval_mem_of_integral_coeffs2 O ht₁ hThetaMem)
      obtain ⟨h', t, hh', ht, htv, hInductionEq⟩ := ih _ hx' r hr hEqR
      refine ⟨h', t₁ * t, hh', mul_coeff_integral O ht₁ ht, ?_, ?_⟩
      · rw [map_mul, map_mul, hStepRelation, htv, one_mul]
      · rw [map_mul, ← mul_assoc, hInductionEq]
  have hden : ∀ y : F, ∃ k : ℕ, O.valuation (algebraMap F K (piF ^ k * y)) ≤ 1 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have hyNe : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy
    obtain ⟨k, hk⟩ := hrk (algebraMap F K y)⁻¹ (inv_ne_zero hyNe)
    refine ⟨k, ?_⟩
    have hy0 : O.valuation (algebraMap F K y) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hyNe
    rw [map_inv₀] at hk
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (algebraMap F K piF) ^ k * O.valuation (algebraMap F K y)
        ≤ (O.valuation (algebraMap F K y))⁻¹ * O.valuation (algebraMap F K y) :=
          mul_le_mul_of_nonneg_right hk zero_le'
      _ = 1 := inv_mul_cancel₀ hy0
  choose kf hkf using hden
  have hRepr : ∀ x ∈ O, ∃ h t : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h := by
    intro x hx
    obtain ⟨h₀, hh₀⟩ := hgen x
    set m := h₀.support.sup fun i => kf (h₀.coeff i)
    have hI₀ : ∀ i, O.valuation (algebraMap F K ((Polynomial.C (piF ^ m) * h₀).coeff i)) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ h₀.support
      · have hle : kf (h₀.coeff i) ≤ m := Finset.le_sup (f := fun i => kf (h₀.coeff i)) hi
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, map_mul]
        refine mul_le_one' ?_ (hkf _)
        rw [map_pow, map_pow]
        exact pow_le_one' hPiValLt.le _
      · rw [Polynomial.notMem_support_iff.1 hi, mul_zero, map_zero, map_zero]
        exact zero_le'
    exact hpres m x hx _ hI₀ (by rw [map_mul, Polynomial.aeval_C, ← hh₀])
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    have key : ∀ y ∈ O, y ≠ 0 → ∃ k : ℕ, O.valuation y = O.valuation (algebraMap F K piF) ^ k := by
      intro y hy hy0
      obtain ⟨h, t, hI, -, htv, hFactorEq18⟩ := hRepr y hy
      have hWitness : O.valuation y = O.valuation (Polynomial.aeval θ h) := by rw [← hFactorEq18, map_mul, htv, mul_one]
      have hAevalNe : Polynomial.aeval θ h ≠ 0 := by
        rw [← hFactorEq18]
        refine mul_ne_zero hy0 fun h0 => ?_
        rw [h0, map_zero] at htv
        exact zero_ne_one htv
      obtain ⟨N, hN⟩ := hrk _ hAevalNe
      obtain ⟨k, hk⟩ := hInduction N h hI hAevalNe hN
      exact ⟨k, hWitness.trans hk⟩
    by_cases hXMem17 : x ∈ O
    · obtain ⟨k, hk⟩ := key x hXMem17 hx0
      exact ⟨π ^ k, by rw [hk, map_pow, map_pow, hMapPiEq]⟩
    · have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hXMem17
      obtain ⟨k, hk⟩ := key x⁻¹ hxi (inv_ne_zero hx0)
      refine ⟨(π ^ k)⁻¹, ?_⟩
      rw [map_inv₀] at hk
      rw [map_inv₀, map_inv₀, map_pow, map_pow, ← hMapPiEq, ← hk, inv_inv]
  · obtain ⟨q, hq, hqLower, hqRest⟩ := hR F K O θ g hgm hgCoeffLe hAevalG hunit hRepr x hx
    refine ⟨q.map (algebraMap F K), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Polynomial.coeff_map, ← O.valuation_le_one_iff]
      exact hq i
    · rw [Polynomial.coeff_map]
      exact (q.coeff i).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hqLower
    · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hqRest

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite.gaussValuationHenselData

namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite

public theorem gauss_valuation_hensel_data : gaussValuationHenselData :=
  gaussValuationHenselData.of_sufficient_conditions gaussValuationHenselData.gauss_valuation_eval_eq_max_coeff gaussValuationHenselData.uniformizer_division_simple_root
    gaussValuationHenselData.separable_residue_polynomials

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound.scaledChartsAwayFromFinite
