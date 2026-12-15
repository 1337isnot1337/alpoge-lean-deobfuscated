/- Reading edition
Shows logarithmic derivatives along dual derivations lie in a valuation ring after
multiplying by a bounded power of l, via uniformizer factorizations, primitive scalings
and discrete valuation ring structure.
-/

module
public import P.AbelianHeights.G.GaussValuationAndDlogDenominators

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open IsDedekindDomain NumberField

variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']

private lemma exists_dual_derivations10 [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K') :
    ∃ D : Fin n → Derivation L' K' K', ∀ i k, D i (u k) = if i = k then 1 else 0 := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : IsScalarTower L' P K' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hPK, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  let f : Fin n → TensorProduct P K' Ω[P⁄L'] →ₗ[K'] K' := fun i =>
    LinearMap.liftBaseChange K'
      ((Algebra.linearMap P K') ∘ₗ (KaehlerDifferential.mvPolynomialBasis L' (Fin n)).coord i)
  refine ⟨fun i => ((f i) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm.toLinearMap).compDer
      (KaehlerDifferential.D L' K'), fun i k => ?_⟩
  have hu' : u k = algebraMap P K' (MvPolynomial.X k) := by rw [hPK, MvPolynomial.aeval_X]
  change f i ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm
    (KaehlerDifferential.D L' K' (u k))) = _
  rw [hu', KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [f, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Module.Basis.coord_apply, Algebra.linearMap_apply]
  erw [KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  rw [Finsupp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma wedge_coeff_eq_det {n : ℕ} (u : Fin n → K') (D : Fin n → Derivation L' K' K')
    (hD : ∀ i k, D i (u k) = if i = k then 1 else 0) (ω : Fin n → Ω[K'⁄L']) (e : K')
    (h : exteriorPower.ιMulti K' n ω =
      e • exteriorPower.ιMulti K' n (fun j => KaehlerDifferential.D L' K' (u j))) :
    e = (Matrix.of fun j i => (D i).liftKaehlerDifferential (ω j)).det := by
  let φ : Ω[K'⁄L'] →ₗ[K'] (Fin n → K') :=
    LinearMap.pi fun i => (D i).liftKaehlerDifferential
  let F : Ω[K'⁄L'] [⋀^Fin n]→ₗ[K'] K' := (Matrix.detRowAlternating).compLinearMap φ
  have key := congrArg (exteriorPower.alternatingMapLinearEquiv F) h
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at key
  have hOne10 : F (fun j => KaehlerDifferential.D L' K' (u j)) = 1 := by
    have : (fun j => φ (KaehlerDifferential.D L' K' (u j))) = (1 : Matrix (Fin n) (Fin n) K') := by
      ext j i
      simp [φ, Derivation.liftKaehlerDifferential_comp_D, hD, Matrix.one_apply, eq_comm]
    simp only [F, AlternatingMap.compLinearMap_apply, this]
    exact Matrix.det_one
  rw [hOne10, smul_eq_mul, mul_one] at key
  rw [← key]
  rfl

private lemma pow_mul_det_mem {n : ℕ} (O : ValuationSubring K') (c : K')
    (M : Matrix (Fin n) (Fin n) K') (hM : ∀ i j, c * M i j ∈ O) : c ^ n * M.det ∈ O := by
  rw [Matrix.det_apply', Finset.mul_sum]
  refine O.sum_mem fun σ _ => ?_
  rw [mul_left_comm]
  refine O.mul_mem _ _ (intCast_mem O _) ?_
  have : c ^ n * ∏ i, M (σ i) i = ∏ i, c * M (σ i) i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this]
  exact O.prod_mem fun i _ => hM _ _

private lemma derivation_mem_adjoin_of_generators3 {n : ℕ} (u : Fin n → K') (D : Derivation L' K' K')
    (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K')) {y : K'}
    (hy : y ∈ IntermediateField.adjoin L' (Set.range u)) :
    D y ∈ IntermediateField.adjoin L' (Set.range u) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h := hD k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> rw [h]
    · exact zero_mem _
    · exact one_mem _
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

private lemma exists_unit_coeff_pow2 [NumberField L'] {n : ℕ}
    (w' : HeightOneSpectrum (𝓞 L')) (P : MvPolynomial (Fin n) L')
    (hP : ∀ d, w'.valuation L' (P.coeff d) ≤ 1) (hP1 : ∃ d, w'.valuation L' (P.coeff d) = 1)
    (k : ℕ) : ∃ d, w'.valuation L' ((P ^ k).coeff d) = 1 := by
  classical
  set R := (w'.valuation L').valuationSubring
  have hunit : ∀ a : R, IsUnit a ↔ w'.valuation L' a = 1 := by
    intro a
    constructor
    · intro h
      obtain ⟨b, hb⟩ := h.exists_right_inv
      have hMulCastOne : (a : L') * (b : L') = 1 := congrArg (fun x : R => (x : L')) hb
      have hab := congrArg (w'.valuation L') hMulCastOne
      rw [map_mul, map_one] at hab
      refine le_antisymm a.2 ?_
      calc (1 : _) = w'.valuation L' a * w'.valuation L' b := hab.symm
        _ ≤ w'.valuation L' a := mul_le_of_le_one_right' b.2
    · intro h
      have ha0 : (a : L') ≠ 0 := by
        intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
      have hinv : (a : L')⁻¹ ∈ R := by
        show w'.valuation L' (a : L')⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (⟨(a : L')⁻¹, hinv⟩ : R) (Subtype.ext (mul_inv_cancel₀ ha0))
  obtain ⟨prePoly, hPR⟩ : P ∈ (MvPolynomial.map R.subtype).range := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun c hc => ?_
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP d⟩, rfl⟩
  obtain ⟨d, hd⟩ := hP1
  have hNonzero : MvPolynomial.map (IsLocalRing.residue R) prePoly ≠ 0 := by
    intro h0
    have h1 : IsLocalRing.residue R (prePoly.coeff d) = 0 := by
      simpa [MvPolynomial.coeff_map] using congrArg (fun p => p.coeff d) h0
    rw [IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    refine h1 ((hunit _).mpr ?_)
    rw [← hd, ← hPR, MvPolynomial.coeff_map]
    rfl
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.mp (pow_ne_zero k hNonzero)
  refine ⟨e, ?_⟩
  rw [← map_pow, MvPolynomial.coeff_map, Ne, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, hunit] at he
  rw [← hPR, ← map_pow, MvPolynomial.coeff_map]
  exact he

private lemma inv_aeval_mem_of_primitive [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hO : integralAtPlace w' u O) (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    (P : MvPolynomial (Fin n) L') (hP : ∀ d, w'.valuation L' (P.coeff d) ≤ 1)
    (hP1 : ∃ d, w'.valuation L' (P.coeff d) = 1) : (MvPolynomial.aeval u P)⁻¹ ∈ O := by
  by_contra h
  obtain ⟨k, hk⟩ := hrank _ ((hO P).mpr hP) h
  have hmem : MvPolynomial.aeval u (MvPolynomial.C q⁻¹ * P ^ k) ∈ O := by
    rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]; exact hk
  obtain ⟨d, hd⟩ := exists_unit_coeff_pow2 w' P hP hP1 k
  have h2 := (hO _).mp hmem d
  rw [MvPolynomial.coeff_C_mul, map_mul, hd, mul_one, map_inv₀] at h2
  have hValNeZero : w'.valuation L' q ≠ 0 := (w'.valuation L').ne_zero_iff.mpr hq
  exact absurd hqw (not_lt.mpr ((inv_le_one₀ (zero_lt_iff.mpr hValNeZero)).mp h2))

private lemma aeval_and_deriv_mem [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K')
    (hO : integralAtPlace w' u O) (hMemIff23 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (D : Derivation L' K' K') (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K'))
    (P : MvPolynomial (Fin n) L') (hP : ∀ d, w'.valuation L' (P.coeff d) ≤ 1) :
    MvPolynomial.aeval u P ∈ O ∧ D (MvPolynomial.aeval u P) ∈ O := by
  classical
  have hmul : ∀ a b : K', (a ∈ O ∧ D a ∈ O) → (b ∈ O ∧ D b ∈ O) →
      (a * b ∈ O ∧ D (a * b) ∈ O) := by
    rintro a b ⟨ha, hDaMem⟩ ⟨hb, hDbMem⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha hDbMem) (mul_mem hb hDaMem)
  have hOne10 : (1 : K') ∈ O ∧ D 1 ∈ O :=
    ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  have hPow10 : ∀ (x : K') (m : ℕ), (x ∈ O ∧ D x ∈ O) → (x ^ m ∈ O ∧ D (x ^ m) ∈ O) := by
    intro x m hx
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hu : ∀ k, u k ∈ O ∧ D (u k) ∈ O := by
    intro k
    refine ⟨?_, ?_⟩
    · have h := (hO (MvPolynomial.X k)).mpr fun d => by
        rw [MvPolynomial.coeff_X]; split_ifs <;> simp
      simpa using h
    · have h := hD k
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h <;> rw [h]
      exacts [zero_mem O, one_mem O]
  rw [MvPolynomial.as_sum P, map_sum]
  refine Finset.sum_induction _ (fun x => x ∈ O ∧ D x ∈ O)
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩)
    ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  refine hmul _ _ ⟨(hMemIff23 _).mpr (hP d), by rw [Derivation.map_algebraMap]; exact zero_mem O⟩ ?_
  rw [Finsupp.prod]
  exact Finset.prod_induction _ (fun x => x ∈ O ∧ D x ∈ O) hmul hOne10 fun k _ => hPow10 _ _ (hu k)

private lemma exists_primitive_scaling [NumberField L'] {n : ℕ} (w' : HeightOneSpectrum (𝓞 L'))
    (P : MvPolynomial (Fin n) L') (hP : P ≠ 0) :
    ∃ (c : L') (P₀ : MvPolynomial (Fin n) L'), c ≠ 0 ∧ P = MvPolynomial.C c * P₀ ∧
      (∀ d, w'.valuation L' (P₀.coeff d) ≤ 1) ∧ ∃ d, w'.valuation L' (P₀.coeff d) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := P.support.exists_max_image (fun d => w'.valuation L' (P.coeff d))
    (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hP))
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
  have hWitness : 0 < w'.valuation L' (P.coeff d₀) :=
    zero_lt_iff.mpr ((w'.valuation L').ne_zero_iff.mpr hc)
  refine ⟨P.coeff d₀, MvPolynomial.C (P.coeff d₀)⁻¹ * P, hc, ?_, fun d => ?_, d₀, ?_⟩
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · exact (inv_mul_le_one₀ hWitness).mpr (hmax d hd)
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, mul_zero]; exact zero_le
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]

private lemma logDeriv_div8 (D : Derivation L' K' K') {a b : K'} (ha : a ≠ 0)
    (hb : b ≠ 0) : (a / b)⁻¹ * D (a / b) = a⁻¹ * D a - b⁻¹ * D b := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private lemma logDeriv_const_mul (D : Derivation L' K' K') {c : L'} (hc : c ≠ 0) {a : K'}
    (ha : a ≠ 0) :
    (algebraMap L' K' c * a)⁻¹ * D (algebraMap L' K' c * a) = a⁻¹ * D a := by
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc
  rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, Algebra.smul_def]
  field_simp

private lemma exists_uniformizer_factorization3 [NumberField L'] (w' : HeightOneSpectrum (𝓞 L')) {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1 : ℤ)) {c : L'} (hc : c ≠ 0) :
    ∃ (k : ℤ) (e : L'), w'.valuation L' e = 1 ∧ c = π ^ k * e := by
  have hWitness : w'.valuation L' c ≠ 0 := (w'.valuation L').ne_zero_iff.mpr hc
  have hPiNe13 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := -WithZero.log (w'.valuation L' c)
  refine ⟨k, (π ^ k)⁻¹ * c, ?_, ?_⟩
  · have hPow10 : WithZero.exp (-1 : ℤ) ^ k = WithZero.exp (WithZero.log (w'.valuation L' c)) := by
      rw [← WithZero.exp_zsmul]; congr 1; simp [k]
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hPow10, WithZero.exp_log hWitness, inv_mul_cancel₀ hWitness]
  · rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hPiNe13), one_mul]

private lemma exists_uniformizer_unit_decomp [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hu : AlgebraicIndependent L' u) (hO : integralAtPlace w' u O)
    (hMemIff23 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    {π : L'} (hπ : w'.valuation L' π = WithZero.exp (-1 : ℤ)) {y : K'}
    (hy : y ∈ IntermediateField.adjoin L' (Set.range u)) (hy0 : y ≠ 0) :
    ∃ (m : ℤ) (U : K'), U ∈ O ∧ U⁻¹ ∈ O ∧ y = algebraMap L' K' π ^ m * U := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) L') a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsNe6 : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have hp0 : p ≠ 0 := by
    rintro rfl; rw [map_zero, zero_div] at hy'; exact hy0 hy'
  have key : ∀ P : MvPolynomial (Fin n) L', P ≠ 0 → ∃ (k : ℤ) (U : K'), U ∈ O ∧ U⁻¹ ∈ O ∧
      MvPolynomial.aeval u P = algebraMap L' K' π ^ k * U := by
    intro P hP
    obtain ⟨c, P₀, hc, rfl, hP₀, hP₁⟩ := exists_primitive_scaling w' P hP
    obtain ⟨k, e, he, rfl⟩ := exists_uniformizer_factorization3 w' hπ hc
    have hEMem : algebraMap L' K' e ∈ O := (hMemIff23 e).mpr he.le
    have hEInvMem : (algebraMap L' K' e)⁻¹ ∈ O := by
      rw [← map_inv₀, hMemIff23, map_inv₀, he, inv_one]
    refine ⟨k, algebraMap L' K' e * MvPolynomial.aeval u P₀,
      mul_mem hEMem (aeval_and_deriv_mem u w' O hO hMemIff23 0 (fun _ => by simp) P₀ hP₀).1,
      ?_, ?_⟩
    · rw [mul_inv]; exact mul_mem hEInvMem (inv_aeval_mem_of_primitive u w' q O hO hq hqw hrank P₀ hP₀ hP₁)
    · rw [map_mul, MvPolynomial.aeval_C, map_mul, map_zpow₀, mul_assoc]
  obtain ⟨k, U, hU, hU', hpFactor⟩ := key p hp0
  obtain ⟨k', V, hV, hV', hsFactor⟩ := key s hs0
  have hPiNe13 : algebraMap L' K' π ≠ 0 := by
    rw [map_ne_zero]; rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hV0 : V ≠ 0 := by rintro rfl; rw [mul_zero] at hsFactor; exact hsNe6 hsFactor
  refine ⟨k - k', U * V⁻¹, mul_mem hU hV', by rw [mul_inv, inv_inv]; exact mul_mem hU' hV, ?_⟩
  rw [hy', hpFactor, hsFactor, zpow_sub₀ hPiNe13]
  field_simp

private lemma isDVR_comap_adjoin [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hu : AlgebraicIndependent L' u) (hO : integralAtPlace w' u O)
    (hMemIff23 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O) :
    IsDiscreteValuationRing
      (O.comap (algebraMap (IntermediateField.adjoin L' (Set.range u)) K')) := by
  classical
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  set F := IntermediateField.adjoin L' (Set.range u)
  set ϖ := algebraMap L' K' π
  have hPiNeZero2 : ϖ ≠ 0 := by
    rw [map_ne_zero]; rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hPiMem : ϖ ∈ O := (hMemIff23 π).mpr (by rw [hπ, WithZero.exp_le_one_iff]; norm_num)
  have hPiInvNotMem : ϖ⁻¹ ∉ O := by
    rw [← map_inv₀, hMemIff23, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_one_iff]
    norm_num
  have hPiMemF : ϖ ∈ F := IntermediateField.algebraMap_mem F π
  have factor : ∀ y ∈ F, y ∈ O → y ≠ 0 →
      ∃ (m : ℕ) (U : K'), U ∈ O ∧ U⁻¹ ∈ O ∧ y = ϖ ^ m * U := by
    intro y hy hyMemF hy0
    obtain ⟨m, U, hU, hU', rfl⟩ := exists_uniformizer_unit_decomp u w' q O hu hO hMemIff23 hq hqw hrank hπ hy hy0
    have hUNeZero : U ≠ 0 := right_ne_zero_of_mul hy0
    by_cases hm : 0 ≤ m
    · refine ⟨m.toNat, U, hU, hU', ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg hm]
    · exfalso
      have hmem : ϖ ^ m ∈ O := by
        have h : ϖ ^ m = ϖ ^ m * U * U⁻¹ := by field_simp
        rw [h]; exact mul_mem hyMemF hU'
      rw [← map_zpow₀, hMemIff23, map_zpow₀, hπ, ← WithZero.exp_zsmul, WithZero.exp_le_one_iff] at hmem
      simp only [smul_eq_mul, mul_neg, mul_one, Left.neg_nonpos_iff] at hmem
      exact hm hmem
  set R := O.comap (algebraMap F K')
  have hcoe : ∀ x : R, ((x : F) : K') ∈ O := fun x => x.2
  have hunit : ∀ x : R, ((x : F) : K') ≠ 0 → ((x : F) : K')⁻¹ ∈ O → IsUnit x := by
    intro x hx0 hx
    let xinv : R := ⟨⟨((x : F) : K')⁻¹, inv_mem (x : F).2⟩, hx⟩
    exact IsUnit.of_mul_eq_one xinv (Subtype.ext (Subtype.ext (mul_inv_cancel₀ hx0)))
  have hNonzero : ∀ x : R, x ≠ 0 → ((x : F) : K') ≠ 0 := by
    intro x hx h; exact hx (Subtype.ext (Subtype.ext h))
  let uniformizer : R := ⟨⟨ϖ, hPiMemF⟩, hPiMem⟩
  have hirr : Irreducible uniformizer := by
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · obtain ⟨b, hb⟩ := h.exists_right_inv
      have h1 : ϖ * ((b : F) : K') = 1 := congrArg (fun z : R => ((z : F) : K')) hb
      exact hPiInvNotMem (inv_eq_of_mul_eq_one_right h1 ▸ hcoe b)
    · have hab' : ϖ = ((a : F) : K') * ((b : F) : K') := congrArg (fun z : R => ((z : F) : K')) hab
      have ha0 : ((a : F) : K') ≠ 0 := left_ne_zero_of_mul (hab' ▸ hPiNeZero2)
      have hbNeZero : ((b : F) : K') ≠ 0 := right_ne_zero_of_mul (hab' ▸ hPiNeZero2)
      obtain ⟨i, U₁, hU₁, hU1InvMem, hai⟩ := factor _ (a : F).2 (hcoe a) ha0
      obtain ⟨j, U₂, hU₂, hU2InvMem, hbj⟩ := factor _ (b : F).2 (hcoe b) hbNeZero
      by_contra hnot
      rw [not_or] at hnot
      have hi : i ≠ 0 := by
        rintro rfl
        exact hnot.1 (hunit a ha0 (by rw [hai, pow_zero, one_mul]; exact hU1InvMem))
      have hj : j ≠ 0 := by
        rintro rfl
        exact hnot.2 (hunit b hbNeZero (by rw [hbj, pow_zero, one_mul]; exact hU2InvMem))
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have h1 : ϖ * (ϖ * (ϖ ^ i' * ϖ ^ j' * U₁ * U₂)) = ϖ * 1 := by
        rw [mul_one]
        conv_rhs => rw [hab', hai, hbj]
        simp only [Nat.succ_eq_add_one, pow_succ]
        ring
      have h2 := mul_left_cancel₀ hPiNeZero2 h1
      refine hPiInvNotMem ?_
      rw [inv_eq_of_mul_eq_one_right h2]
      exact mul_mem (mul_mem (mul_mem (pow_mem hPiMem _) (pow_mem hPiMem _)) hU₁) hU₂
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨uniformizer, hirr, fun {x} hx => ?_⟩
  obtain ⟨m, U, hU, hU', hxm⟩ := factor _ (x : F).2 (hcoe x) (hNonzero x hx)
  have hUMemF : U ∈ F := by
    have h : U = ((x : F) : K') * (ϖ ^ m)⁻¹ := by
      rw [hxm]; field_simp
    rw [h]; exact mul_mem (x : F).2 (inv_mem (pow_mem hPiMemF _))
  let unitU : Rˣ := ⟨⟨⟨U, hUMemF⟩, hU⟩, ⟨⟨U⁻¹, inv_mem hUMemF⟩, hU'⟩,
    Subtype.ext (Subtype.ext (mul_inv_cancel₀ (right_ne_zero_of_mul (hxm ▸ hNonzero x hx)))),
    Subtype.ext (Subtype.ext (inv_mul_cancel₀ (right_ne_zero_of_mul (hxm ▸ hNonzero x hx))))⟩
  refine ⟨m, unitU, Subtype.ext (Subtype.ext ?_)⟩
  rw [hxm]
  rfl

private lemma logDeriv_mem_of_adjoin [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hu : AlgebraicIndependent L' u) (hO : integralAtPlace w' u O)
    (hMemIff23 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    (D : Derivation L' K' K') (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K')) {y : K'}
    (hy : y ∈ IntermediateField.adjoin L' (Set.range u)) (hy0 : y ≠ 0) : y⁻¹ * D y ∈ O := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) L') a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsNe6 : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have hpu : MvPolynomial.aeval u p ≠ 0 := by
    intro h; rw [h, zero_div] at hy'; exact hy0 hy'
  have hp0 : p ≠ 0 := by rintro rfl; exact hpu (map_zero _)
  have key : ∀ P : MvPolynomial (Fin n) L', P ≠ 0 → MvPolynomial.aeval u P ≠ 0 →
      (MvPolynomial.aeval u P)⁻¹ * D (MvPolynomial.aeval u P) ∈ O := by
    intro P hP hPCond
    obtain ⟨c, P₀, hc, rfl, hP₀, hP₁⟩ := exists_primitive_scaling w' P hP
    rw [map_mul, MvPolynomial.aeval_C] at hPCond ⊢
    rw [logDeriv_const_mul D hc (right_ne_zero_of_mul hPCond)]
    exact mul_mem (inv_aeval_mem_of_primitive u w' q O hO hq hqw hrank P₀ hP₀ hP₁)
      (aeval_and_deriv_mem u w' O hO hMemIff23 D hD P₀ hP₀).2
  rw [hy', logDeriv_div8 D hpu hsNe6]
  exact sub_mem (key p hp0 hpu) (key s hs0 hsNe6)

private lemma scaled_logDeriv_mem [NumberField L'] (h : derivationDenominatorBound)
    {n δ l : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K') (hl : l.Prime)
    (hValLtOne20 : w'.valuation L' (l : L') < 1) (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K')
    (hδ : Module.finrank (IntermediateField.adjoin L' (Set.range u)) K' ≤ δ)
    (hO : integralAtPlace w' u O) (hMemIff23 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    (D : Derivation L' K' K') (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K')) (x : K') (hx : x ≠ 0) :
    (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O := by
  have hlNeZero : (l : L') ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have hlMem : (l : K') ∈ O := by
    rw [← map_natCast (algebraMap L' K'), hMemIff23]; exact hValLtOne20.le
  have hl' : (l : K')⁻¹ ∉ O := by
    rw [← map_natCast (algebraMap L' K'), ← map_inv₀, hMemIff23, map_inv₀, not_le]
    exact one_lt_inv_iff₀.mpr ⟨(w'.valuation L').pos_iff.mpr hlNeZero, hValLtOne20⟩
  exact h L' K' δ l hl _ O
    (isDVR_comap_adjoin u w' q O hu hO hMemIff23 hq hqw hrank) hfin hδ hlMem hl' D
    (fun y hy => derivation_mem_adjoin_of_generators3 u D hD hy)
    (fun y hy hy0 =>
      logDeriv_mem_of_adjoin u w' q O hu hO hMemIff23 hq hqw hrank D hD hy hy0)
    x hx

theorem dlog_bound_of_deriv_bound : dlogBoundOfDerivBound := by
  intro hloc L' K' _ _ _ _ n δ l u w' q O hl hValLtOne20 hu hfin hδ hO hMemIff23 hq hqw hWeight7 hrank v e h
  obtain ⟨D, hD⟩ := exists_dual_derivations10 u hu hfin
  have he := wedge_coeff_eq_det u D hD _ e h
  have hIteEq : (if δ < l then 0 else n * (2 * padicValNat l δ.factorial + 2)) =
      (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * n := by
    split_ifs <;> ring
  rw [hIteEq, pow_mul, he]
  refine pow_mul_det_mem O _ _ fun j i => ?_
  simp only [Matrix.of_apply, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
  refine scaled_logDeriv_mem hloc u w' q O hl hValLtOne20 hu hfin hδ hO hMemIff23 hq hqw hrank (D i)
    (fun k => ?_) (v j) (v j).ne_zero
  rw [hD]; split_ifs <;> simp

end ArithmeticCore.AbelianHeights2
