/- Reading edition
Collects lemmas on derivations, subring closures and fraction rings, then combines bounded
derivation charts, splitting specializations, finite base change and integral
specialization to show derivation charts imply scaled charts.
-/

module
public import P.AbelianHeights.D.DerivationChartComponentStatements
public import P.AbelianHeights.B.BoundedDerivationChartExistence
public import P.AbelianHeights.U.UnitSpecializationOverPlaces
public import P.AbelianHeights.F.FiniteBaseChangeOverNumberField
public import P.AbelianHeights.I.IntegralSpecializationExistence

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled

open IsDedekindDomain NumberField

section Extension6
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

private lemma derivation_ext_of_eq_on_basis [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K')
    {M : Type} [AddCommGroup M] [Module K' M] [Module L' M] [IsScalarTower L' K' M]
    (D₁ D₂ : Derivation L' K' M) (h : ∀ i, D₁ (u i) = D₂ (u i)) : D₁ = D₂ := by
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
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  set D := D₁ - D₂ with hD
  have hP : ∀ p : P, D (algebraMap P K' p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [hPK, MvPolynomial.aeval_C]
      exact D.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, Derivation.leibniz, hp, smul_zero, add_zero, hPK (MvPolynomial.X i),
        MvPolynomial.aeval_X]
      rw [hD, Derivation.sub_apply, h, sub_self, smul_zero]
  letI : Module P M := Module.compHom M (algebraMap P K')
  haveI : IsScalarTower P K' M := ⟨fun p x m => mul_smul (algebraMap P K' p) x m⟩
  let D' : Derivation P K' M :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun p x => by
        change D (algebraMap P K' p * x) = algebraMap P K' p • D x
        rw [Derivation.leibniz, hP, smul_zero, add_zero]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext x
  have hx : D x = 0 := by
    change D' x = 0
    rw [← Derivation.liftKaehlerDifferential_comp_D D',
      Subsingleton.elim (KaehlerDifferential.D P K' x) 0, map_zero]
  rw [hD, Derivation.sub_apply, sub_eq_zero] at hx
  exact hx

end Extension6

section GeometricBoundProperties
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma derivation_mem_closure {R₀ : Type} [CommRing R₀] [Algebra R₀ K]
    (D : Derivation R₀ K K) {S : Set K} {T : Subring K} (hST : Subring.closure S ≤ T)
    (hS : ∀ s ∈ S, D s ∈ T) : ∀ x ∈ Subring.closure S, D x ∈ T := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => rw [map_zero]; exact T.zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact T.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact T.neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact T.add_mem (T.mul_mem (hST hx') hy) (T.mul_mem (hST hy') hx)

private lemma aeval_mem_of_integral_coeffs3 (w : HeightOneSpectrum (𝓞 L)) {g : ℕ} (u : Fin g → K) (T : Subring K)
    (hc : integralConstants w ⊆ (T : Set K)) (hu : ∀ i, u i ∈ T) (p : MvPolynomial (Fin g) L)
    (hp : ∀ d, w.valuation L (p.coeff d) ≤ 1) : MvPolynomial.aeval u p ∈ T := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc ⟨_, hp d, rfl⟩) (prod_mem fun i _ => pow_mem (hu i) _)

private lemma isFractionRing_of_fractions (T : Subring K)
    (h : ∀ x : K, ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r) : IsFractionRing T K := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.ext hxy]⟩⟩
  · have hy : ((y : T) : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 hy
  · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := h z
    exact ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hs0 (congrArg Subtype.val h0)⟩),
      hrs⟩

private lemma fraction_add_mem {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x + y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', hsNe4, hBoundE2⟩ := hy
  refine ⟨r * s' + r' * s, T.add_mem (T.mul_mem hr hs') (T.mul_mem hr' hs), s * s', T.mul_mem hs hs',
    mul_ne_zero hs0 hsNe4, ?_⟩
  rw [← hxs, ← hBoundE2]; ring

private lemma fraction_mul_mem {T : Subring K} {x y : K} (hx : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ x * s = r)
    (hy : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ y * s = r) : ∃ r ∈ T, ∃ s ∈ T, s ≠ 0 ∧ (x * y) * s = r := by
  obtain ⟨r, hr, s, hs, hs0, hxs⟩ := hx
  obtain ⟨r', hr', s', hs', hsNe4, hBoundE2⟩ := hy
  refine ⟨r * r', T.mul_mem hr hr', s * s', T.mul_mem hs hs', mul_ne_zero hs0 hsNe4, ?_⟩
  rw [← hxs, ← hBoundE2]; ring

end GeometricBoundProperties

private lemma valuation_le_one_iff_of_isAbovePlace {L E : Type} [Field L] [NumberField L] [Field E]
    [NumberField E] [Algebra L E] {w : HeightOneSpectrum (𝓞 L)} {baseDegree4 : HeightOneSpectrum (𝓞 E)}
    (h : IsAbovePlace2 w baseDegree4) (c : L) :
    baseDegree4.valuation E (algebraMap L E c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L E c ≠ 0 := (map_ne_zero _).2 hc
  have h' := h c⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 hc'),
    inv_lt_one₀ ((Valuation.pos_iff _).2 hc)] at h'
  rw [← not_lt, ← not_lt, h']

set_option maxHeartbeats 1000000 in
theorem derivation_chart_implies_scaled_of_parts (hS : boundedDerivationChartExists) (hU : splittingSpecializationExists) (hC : finiteBaseChangePreserves)
    (hP : integralSpecializationExists) : derivationChartImpliesScaled := by
  intro hLog hSpec L K _ _ _ _ g δ l w u hl hLogAux _ halg hu hfin hδ hBound
  classical
  set e := 2 * padicValNat l δ.factorial + 2 with he
  obtain ⟨D, hD⟩ := exists_dual_derivations10 u hu hfin
  obtain ⟨h, m, b, P, hh, hm, hb, hP2, hfr, hst⟩ := hS hLog L K g δ l w u D hl hLogAux hu hfin hδ
    (fun i j => by rw [hD]; exact if_congr eq_comm rfl rfl)
  obtain ⟨E, _, baseDegree4, u₀, hLiesOver, hu0, hGens, hsplit⟩ :=
    hU L g m w h P (AlgebraicClosure K) hh hm fun k => (hP2 k).1
  haveI : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite ℚ L E
  obtain ⟨hcomp, hSpan, huMem, hFinDim, -⟩ := hC L K (AlgebraicClosure K) E g δ u halg hu hfin hδ
  set adjoinedField := IntermediateField.adjoin E (Set.range (algebraMap K (AlgebraicClosure K))) with hKAux4
  set φ : K →+* adjoinedField := (algebraMap K (AlgebraicClosure K)).codRestrict adjoinedField
    (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩) with hφ
  letI : Algebra K adjoinedField := φ.toAlgebra
  have hAlgCompat : ∀ c : L, φ (algebraMap L K c) = algebraMap E adjoinedField (algebraMap L E c) :=
    fun c => RingHom.congr_fun hcomp.1 c
  have hPhiInj : Function.Injective φ := φ.injective
  set h' := h.map (algebraMap L E) with hPrimeDef2
  set P' := fun k => (P k).map (MvPolynomial.map (algebraMap L E)) with hPPrimeDef
  have hPhiAeval : φ (MvPolynomial.aeval u h) = MvPolynomial.aeval (φ ∘ u) h' := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hcomp.1, ← MvPolynomial.eval₂_map,
      ← MvPolynomial.aeval_def]
  have hCompEq : (MvPolynomial.aeval (φ ∘ u)).toRingHom.comp (MvPolynomial.map (algebraMap L E)) =
      φ.comp (MvPolynomial.aeval u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact (hAlgCompat c).symm
    · intro i
      simp
  have hRoots : ∀ k, ((P' k).map (MvPolynomial.aeval (φ ∘ u)).toRingHom).eval (φ (b k)) = 0 := by
    intro k
    rw [hPPrimeDef, Polynomial.map_map, hCompEq, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.eval_map, (hP2 k).2.2, map_zero]
  have hCoeffInt : ∀ d, baseDegree4.valuation E (h'.coeff d) ≤ 1 := fun d => by
    rw [hPrimeDef2, MvPolynomial.coeff_map, valuation_le_one_iff_of_isAbovePlace hLiesOver]; exact hh d
  set R := chartRing4 baseDegree4 (φ ∘ u) (MvPolynomial.aeval (φ ∘ u) h') (φ ∘ b) with hR
  obtain ⟨ev, hEvCoeffs, hEvGenerators, hEvSpec⟩ := hP E adjoinedField g m baseDegree4 (φ ∘ u) h' (φ ∘ b) P' u₀ huMem hCoeffInt hu0 hGens
    fun k => ⟨(hP2 k).1.map _, fun i d => by
      rw [hPPrimeDef]
      simp only [Polynomial.coeff_map, MvPolynomial.coeff_map]
      rw [valuation_le_one_iff_of_isAbovePlace hLiesOver]; exact (hP2 k).2.1 i d, hRoots k, hsplit k⟩
  have base_coord_mem_kappa : ∀ c : E, baseDegree4.valuation E c ≤ 1 → algebraMap E adjoinedField c ∈ R := fun c hc =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
  have encoded_value_mem_field : ∀ i, φ (u i) ∈ R := fun i =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have mem_inv : (MvPolynomial.aeval (φ ∘ u) h')⁻¹ ∈ R :=
    Subring.subset_closure (Or.inl (Or.inr rfl))
  have permuted_coordinate_mem_generators : ∀ k, φ (b k) ∈ R := fun k => Subring.subset_closure (Or.inr ⟨k, rfl⟩)
  have hLeComap : chartRing4 w u (MvPolynomial.aeval u h) b ≤ R.comap φ := by
    refine Subring.closure_le.2 ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · change φ (algebraMap L K c) ∈ R
      rw [hAlgCompat]
      exact base_coord_mem_kappa _ ((valuation_le_one_iff_of_isAbovePlace hLiesOver c).2 hc)
    · exact encoded_value_mem_field i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      change φ (MvPolynomial.aeval u h)⁻¹ ∈ R
      rw [map_inv₀, hPhiAeval]; exact mem_inv
    · exact permuted_coordinate_mem_generators k
  obtain ⟨D₀, hD0⟩ := exists_dual_derivations10 (L' := E) (φ ∘ u) huMem hFinDim
  haveI : IsScalarTower L K adjoinedField := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply L K (AlgebraicClosure K) c
  have hDCompat : ∀ j x, D₀ j (φ x) = φ (D j x) := by
    intro j x
    have := derivation_ext_of_eq_on_basis u hu hfin
      (((D₀ j).restrictScalars L).compAlgebraMap K) ((Algebra.linearMap K adjoinedField).compDer (D j))
      (fun i => by
        change D₀ j (φ (u i)) = φ (D j (u i))
        rw [show φ (u i) = (φ ∘ u) i from rfl, hD0, hD]
        split_ifs <;> simp)
    exact congrArg (fun d : Derivation L K adjoinedField => d x) this
  set D' : Fin g → Derivation E adjoinedField adjoinedField := fun j => ((l : adjoinedField) ^ e) • D₀ j with hD'
  have hDOnU : ∀ i j, D' j (φ (u i)) = if i = j then (l : adjoinedField) ^ e else 0 := by
    intro i j
    rw [hD', Derivation.smul_apply, show φ (u i) = (φ ∘ u) i from rfl, hD0, smul_eq_mul]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  have hDerivMem4 : ∀ j i, D' j (φ (u i)) ∈ R := by
    intro j i
    rw [hDOnU]
    split_ifs
    · exact pow_mem (natCast_mem R l) e
    · exact R.zero_mem
  have hDConst : ∀ j (c : E), D' j (algebraMap E adjoinedField c) = 0 := fun j c => (D' j).map_algebraMap c
  have hClosureLe : Subring.closure (integralConstants baseDegree4 ∪ Set.range (φ ∘ u)) ≤ R := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · exact base_coord_mem_kappa c hc
    · exact encoded_value_mem_field i
  have hAevalMem : MvPolynomial.aeval (φ ∘ u) h' ∈
      Subring.closure (integralConstants baseDegree4 ∪ Set.range (φ ∘ u)) :=
    aeval_mem_of_integral_coeffs3 baseDegree4 (φ ∘ u) _ (fun x hx => Subring.subset_closure (Or.inl hx))
      (fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)) h' hCoeffInt
  have hDPreserves : ∀ j, ∀ r ∈ R, D' j r ∈ R := by
    intro j
    refine derivation_mem_closure (D' j) le_rfl ?_
    rintro x (((⟨c, hc, rfl⟩ | ⟨i, rfl⟩) | hx) | ⟨k, rfl⟩)
    · rw [hDConst]; exact R.zero_mem
    · exact hDerivMem4 j i
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Derivation.leibniz_inv, smul_eq_mul]
      refine R.mul_mem (R.neg_mem (pow_mem mem_inv 2)) ?_
      refine derivation_mem_closure (D' j) hClosureLe ?_ _ hAevalMem
      rintro y (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · rw [hDConst]; exact R.zero_mem
      · exact hDerivMem4 j i
    · change D' j (φ (b k)) ∈ R
      rw [hD', Derivation.smul_apply, hDCompat, smul_eq_mul,
        show ((l : adjoinedField) ^ e) = φ ((l : K) ^ e) by rw [map_pow, map_natCast], ← map_mul]
      exact hLeComap (hst j k)
  have hFrac : ∀ x : adjoinedField, ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r := by
    intro x
    obtain ⟨n, c, y, rfl⟩ := hSpan x
    refine Finset.sum_induction _ (fun x : adjoinedField => ∃ r ∈ R, ∃ s ∈ R, s ≠ 0 ∧ x * s = r)
      (fun _ _ => fraction_add_mem) ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [zero_mul]⟩ ?_
    intro i _
    refine fraction_mul_mem ?_ ?_
    · obtain ⟨a, d, hd, hFracEq⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (c i)
      have hdNe : algebraMap (𝓞 E) E d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 (nonZeroDivisors.ne_zero hd)
      refine ⟨algebraMap E adjoinedField (algebraMap (𝓞 E) E a), base_coord_mem_kappa _ (baseDegree4.valuation_le_one a),
        algebraMap E adjoinedField (algebraMap (𝓞 E) E d), base_coord_mem_kappa _ (baseDegree4.valuation_le_one d),
        (map_ne_zero _).2 hdNe, ?_⟩
      rw [← hFracEq, ← map_mul, div_mul_cancel₀ _ hdNe]
    · obtain ⟨r, hr, s, hs, hs0, hrs⟩ := hfr (y i)
      exact ⟨φ r, hLeComap hr, φ s, hLeComap hs, (map_ne_zero _).2 hs0, by rw [← map_mul, hrs]⟩
  have hlMem : (l : 𝓞 E) ∈ baseDegree4.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 hLogAux
    have h2 := (hLiesOver (l : L)).2 h1
    rw [map_natCast] at h2
    exact (baseDegree4.valuation_lt_one_iff_mem (K := E) (l : 𝓞 E)).1 (by simpa using h2)
  let u' : Fin g → R := fun i => ⟨φ (u i), encoded_value_mem_field i⟩
  obtain ⟨O, hO⟩ := hSpec E adjoinedField g l e baseDegree4 R u' D' ev hl hlMem huMem (isFractionRing_of_fractions R hFrac)
    hFinDim (fun c hc => ⟨base_coord_mem_kappa c hc, hEvCoeffs c hc _⟩) hEvSpec (fun i j => hDOnU i j) hDPreserves
  refine hBound E adjoinedField baseDegree4 hcomp hLiesOver ⟨fun i => ev (u' i), O, fun i => hEvSpec _, ?_⟩
  convert hO using 3
  rw [he]
  push_cast
  ring

end ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled

namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem derivation_chart_implies_scaled_holds : derivationChartImpliesScaled :=
  derivationChartImpliesScaled.derivation_chart_implies_scaled_of_parts derivationChartImpliesScaled.bounded_derivation_chart_exists_holds derivationChartImpliesScaled.exists_good_specialization2
    derivationChartImpliesScaled.finite_base_change_preserves_holds derivationChartImpliesScaled.integral_specialization_holds

end ArithmeticCore.AbelianHeights2.Neron2
