/- Reading edition
Builds weighted homogeneous presentations of theta functions, proves radical,
localization, and étale lemmas for integer polynomial rings, and uses a regular pair of
characteristics to construct a nonempty family of charts.
-/

module
public import P.AbelianHeights.N.NormalThetaEtaleChartCoverPart2
public import P.AbelianHeights.C.CyclotomicThetaJacobianConditionsPart2
public import P.AbelianHeights.I.IntegralRadicalMembershipLiftsPart2
public import P.AbelianHeights.N.NormalPresentationPointEvaluationPart2
public import P.AbelianHeights.C.CyclotomicThetaFiberRegularityPart2
public import P.Arithmetic.S.ScaledCoordinateDerivationsFromJacobians
public import P.AdditionalResults.E.EtaleSmoothLocalizationCovers
public import P.AdditionalResults.K.KaehlerSpanOnEtaleCover
public import P.AdditionalResults.K.KaehlerDifferentialCramerRelations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

open MvPolynomial

private theorem exists_weighted_presentations (P : NormalThetaPresentation g M) {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → SiegelChartAlgebra g) (F' : κ → SiegelChartAlgebra g) (d d' : ℕ)
    (hF : ∀ i, F i ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d (F i))
    (hF' : ∀ j, F' j ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d' (F' j)) :
    ∃ c : ℕ, 0 < c ∧ ∃ W : ι → MvPolynomial P.PresentationVariable2 ℤ, (∀ i, (W i).IsWeightedHomogeneous P.lossWeight d) ∧
      (∀ i, aeval P.generator4 (W i) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F i)) ∧
      ∃ D : κ → MvPolynomial P.PresentationVariable2 ℤ, (∀ j, (D j).IsWeightedHomogeneous P.lossWeight d') ∧
        ∀ j, aeval P.generator4 (D j) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F' j) := by
  classical
  choose n G hn hG e using fun i => P.exists_homogeneous_int_presentation (hF i).1 (hF i).2
  choose n' G' hn' hG' e' using fun j => P.exists_homogeneous_int_presentation (hF' j).1 (hF' j).2
  have hdvd : ∀ i, n i ∣ (∏ i, n i) * ∏ j, n' j := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hDvdProd : ∀ j, n' j ∣ (∏ i, n i) * ∏ j, n' j := fun j =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  refine ⟨(∏ i, n i) * ∏ j, n' j,
    Nat.mul_pos (Finset.prod_pos fun i _ => hn i) (Finset.prod_pos fun j _ => hn' j),
    fun i => C ((((∏ i, n i) * ∏ j, n' j) / n i : ℕ) : ℤ) * G i, fun i => (hG i).C_mul _, fun i => ?_,
    fun j => C ((((∏ i, n i) * ∏ j, n' j) / n' j : ℕ) : ℤ) * G' j, fun j => (hG' j).C_mul _, fun j => ?_⟩
  · rw [map_mul, aeval_C, e i, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hdvd i)]
  · rw [map_mul, aeval_C, e' j, algebraMap_int_eq, eq_intCast, Int.cast_natCast, ← mul_assoc, ← Nat.cast_mul,
      Nat.div_mul_cancel (hDvdProd j)]

private theorem exists_weighted_char_generators (P : NormalThetaPresentation g M) (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsParityLift σ) (h₂ : thetaProductLinearCombination M n₂ ≠ 0)
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (hAdmissibleSigma : IsParityLift σ₀)
    (h₀ : (selectedThetaProduct M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ), (∀ k, (ch k).IsWeightedHomogeneous P.lossWeight (4 ^ g)) ∧
      (∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
        aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n)) ∧
      (∀ k, aeval P.generator4 (ch k) ≠ 0) ∧
      (∀ σ, IsParityLift σ → (selectedThetaProduct M σ).1 ≠ 0 → ∃ k,
        aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ).1) ∧
      ∃ k₁ k₂, aeval P.generator4 (ch k₁) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 ∧
        aeval P.generator4 (ch k₂) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) := by
  classical
  let weightFun : Option {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M //
      IsParityLift σ ∧ (selectedThetaProduct M σ).1 ≠ 0} → (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have hWeightNonzero : ∀ o σ, weightFun o σ ≠ 0 → IsParityLift σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [weightFun, hs] at h
  have hte : ∀ σ', thetaProductLinearCombination M (weightFun (some σ')) = (selectedThetaProduct M σ'.1).1 := by
    intro σ'
    simp [weightFun, thetaProductLinearCombination]
  have hnz : ∀ o, thetaProductLinearCombination M (weightFun o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M //
    IsParityLift σ ∧ (selectedThetaProduct M σ).1 ≠ 0})
  refine ⟨_, fun k => thetaProductPolynomial (weightFun (e.symm k)), fun k => P.thetaProductPolynomial_homogeneous _,
    fun k => ⟨_, hWeightNonzero _, P.aeval_thetaProductPolynomial _⟩, fun k => ?_, fun σ hσ hNeZero46 => ⟨e (some ⟨σ, hσ, hNeZero46⟩), ?_⟩,
    e (some ⟨σ₀, hAdmissibleSigma, h₀⟩), e none, ?_, ?_⟩
  · rw [P.aeval_thetaProductPolynomial]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_thetaProductPolynomial, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_thetaProductPolynomial, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_thetaProductPolynomial]
    rfl

private theorem ringHom_C_int_eq {σ S : Type*} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ) :
    f (C n) = f' (C n) :=
  RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n

private theorem C_mul_mem_of_dvd {σ : Type*} {J : Ideal (MvPolynomial σ ℤ)} {a N : ℤ} (h : a ∣ N)
    {y : MvPolynomial σ ℤ} (hy : C a * y ∈ J) : C N * y ∈ J := by
  obtain ⟨q, rfl⟩ := h
  rw [C_mul, mul_comm (C a), mul_assoc]
  exact J.mul_mem_left _ hy

private theorem quotient_mem_radical_span {σ ι : Type*} (I : Ideal (MvPolynomial σ ℤ)) (v : ι → MvPolynomial σ ℤ)
    {x : MvPolynomial σ ℤ} (hx : x ∈ (I ⊔ Ideal.span (Set.range v)).radical) :
    Ideal.Quotient.mk I x ∈ (Ideal.span (Set.range fun i => Ideal.Quotient.mk I (v i))).radical := by
  have h := Ideal.map_radical_le (f := Ideal.Quotient.mk I) (Ideal.mem_map_of_mem _ hx)
  rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp] at h

private theorem span_localization_eq_top {R ι : Type*} [CommRing R] (v : ι → R) {t : R}
    (ht : t ∈ (Ideal.span (Set.range v)).radical) :
    Ideal.span (Set.range fun i => algebraMap R (Localization.Away t) (v i)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  have h := Ideal.mem_map_of_mem (algebraMap R (Localization.Away t)) hn
  rw [Ideal.map_span, ← Set.range_comp] at h
  refine Ideal.eq_top_of_isUnit_mem _ h ?_
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit t).pow n

private theorem exists_ne_zero_of_mem_radical {R ι : Type*} [CommRing R] (φ : R →+* ℂ) (v : ι → R) {x : R}
    (hx : x ∈ (Ideal.span (Set.range v)).radical) (hφ : φ x ≠ 0) : ∃ i, φ (v i) ≠ 0 := by
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range v) ≤ RingHom.ker φ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  exact hφ ((RingHom.ker_isPrime φ).radical_le_iff.2 hle hx)

private theorem etale_localization_base_change {R ι : Type} [CommRing R] (t u : R) (x : ι → R)
    (h : (aeval fun i => algebraMap R (Localization.Away u) (x i) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away u).toRingHom.Etale) :
    (aeval fun i => algebraMap (Localization.Away t)
        (Localization.Away (algebraMap R (Localization.Away t) u))
        (algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι ℤ →ₐ[ℤ] Localization.Away (algebraMap R (Localization.Away t) u)).toRingHom.Etale := by
  have h' := CotangentLifting.aeval_etale_away_of_mem_radical (A := ℤ) x (fun _ : Unit => u) (u * t)
    (Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))) fun _ => h
  have : IsLocalization.Away (u * t) (Localization.Away (algebraMap R (Localization.Away t) u)) :=
    IsLocalization.Away.mul (S := Localization.Away t) _ t u
  let e := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t))
    (Localization.Away (algebraMap R (Localization.Away t) u))
  have he : (e.toAlgHom.toRingHom).Etale := RingHom.Etale.of_bijective e.bijective
  have h'' := RingHom.Etale.stableUnderComposition _ _ h' he
  convert h'' using 1
  refine MvPolynomial.ringHom_ext (fun n => ringHom_C_int_eq _ _ n) (fun i => ?_)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_X]
  rw [← IsScalarTower.algebraMap_apply]
  exact (e.commutes (x i)).symm

private theorem localized_chart_presentation (P : NormalThetaPresentation g M) {c : ℕ}
    (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    {Ψ : Type} (U : Ψ → P.differenceQuotient) (fr : Ψ → Frame g M)
    (hU : ∀ l, (aeval fun i : ExtendedSymmetricIndex g => algebraMap P.differenceQuotient (Localization.Away (U l))
      (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (fr l i)))) :
        MvPolynomial (ExtendedSymmetricIndex g) ℤ →ₐ[ℤ] Localization.Away (U l)).toRingHom.Etale)
    {denom7 : MvPolynomial P.PresentationVariable2 ℤ} (hNotMem37 : denom7 ∉ P.relationIdeal2)
    (ht : Ideal.Quotient.mk P.relationIdeal2 denom7 ∈ (Ideal.span (Set.range U)).radical)
    [Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))]
    (f : Frame g M) (hf : W f ∉ P.relationIdeal2) {localizer : MvPolynomial P.PresentationVariable2 ℤ} (hProdNotMem : localizer ∉ P.relationIdeal2)
    (hfu : (aeval fun i : ExtendedSymmetricIndex g => algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 localizer))
      (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f i)))) :
        MvPolynomial (ExtendedSymmetricIndex g) ℤ →ₐ[ℤ] Localization.Away (Ideal.Quotient.mk P.relationIdeal2 localizer)).toRingHom.Etale) :
    Nonempty (SlotRelation.JacobianCoordinates ℤ
      (fun s => algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
        (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f s)))))
      (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (Ideal.Quotient.mk P.relationIdeal2 (W f)))) := by
  classical
  have hFormallySmooth : Algebra.FormallySmooth ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) := inferInstance
  let ι : P.differenceQuotient →+* FunctionField3 g := Ideal.Quotient.lift P.relationIdeal2 (aeval P.generator4).toRingHom fun a ha => ha
  have hι : ∀ G, ι (Ideal.Quotient.mk P.relationIdeal2 G) = aeval P.generator4 G := fun G => rfl
  have hInjective : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hNonzero : ∀ G, G ∉ P.relationIdeal2 → aeval P.generator4 G ≠ 0 := fun G hG h => hG ((P.mem_relation_ideal_iff G).2 h)
  have htu : IsUnit (ι (Ideal.Quotient.mk P.relationIdeal2 denom7)) := (hNonzero denom7 hNotMem37).isUnit
  let : Algebra (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g) :=
    (IsLocalization.Away.lift (Ideal.Quotient.mk P.relationIdeal2 denom7) htu).toAlgebra
  have : @IsScalarTower ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g) Algebra.toSMul
      Algebra.toSMul Algebra.toSMul := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hlift : ∀ r, algebraMap (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g)
      (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) r) = ι r :=
    fun r => IsLocalization.lift_eq _ r
  have hinj : Function.Injective
      (algebraMap (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk P.relationIdeal2 denom7)) b
    have h1 := congrArg (algebraMap (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g))
      (IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) r s)
    rw [map_mul, hb, zero_mul, hlift] at h1
    rw [hInjective (h1.symm.trans (map_zero ι).symm)]
    exact IsLocalization.mk'_zero _
  let d : ExtendedSymmetricIndex g → @Derivation ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (FunctionField3 g) _ _ _ _
      Algebra.toModule Algebra.toModule :=
    fun a => ((normalizedChartDerivation a).restrictScalars ℤ).compAlgebraMap
      (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
  have hd : ∀ a r, d a (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) r) =
      normalizedChartDerivation a (ι r) := fun a r => by
    rw [← hlift r]
    rfl
  have hFrameMatrix : ∀ f' : Frame g M, (Matrix.of fun a j => d a
      (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
        (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (f' j)))))).det =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f') := by
    intro f'
    rw [show frameJacobianForm M f' = normalizedJacobian fun s => thetaGenerator M (f' s) from rfl, ← det_chart_derivations_eq_jacobian]
    congr 1
    ext a j
    rw [Matrix.of_apply, Matrix.of_apply, hd, hι, aeval_X]
    rfl
  have hSpanTop8 : Submodule.span (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
      (Set.range fun a => KaehlerDifferential.D ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
        (algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
          (Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl a))))) = ⊤ := by
    have h := CotangentLifting.kaehler_span_eq_top_of_cover (A := ℤ)
      (B := Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (Ideal.Quotient.mk P.relationIdeal2 denom7) U ht
      (fun l i => Ideal.Quotient.mk P.relationIdeal2 (X (Sum.inl (fr l i)))) hU
    rw [eq_top_iff, ← h]
    exact Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨fr p.1 p.2, rfl⟩)
  have hAlgebraMapEq : algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7))
      (Ideal.Quotient.mk P.relationIdeal2 localizer) ≠ 0 := fun h => hNonzero localizer hProdNotMem (by rw [← hι, ← hlift, h, map_zero])
  have hframe : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f) ≠ 0 := fun h =>
    hNonzero _ hf (by rw [hW, h, mul_zero])
  refine ArithmeticCore.HeightUnderFieldExtension.nonempty_scaledPartials_of_det hinj _
    (fun f' => algebraMap P.differenceQuotient (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 denom7)) (Ideal.Quotient.mk P.relationIdeal2 (W f'))) d (c : FunctionField3 g) (fun f' => ?_) hSpanTop8
    (fun ω hω => @CotangentLifting.kaehler_eq_zero_of_derivations_vanish ℤ _ (FunctionField3 g) (ExtendedSymmetricIndex g) _ _ _ _ _ _ _ _
      hFormallySmooth _ _ hinj _ _ hAlgebraMapEq (etale_localization_base_change _ _ _ hfu) d
      (by have h := hFrameMatrix f; rw [← h] at hframe; exact hframe) ω hω) f
  rw [hlift, hι, hW, hFrameMatrix]

private theorem aeval_twistRoot_cyclotomic (hM : 0 < M) :
    Polynomial.aeval (thetaRootOfUnity M) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 := by
  have hn : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hn
  have hl : thetaRootOfUnity M = Complex.exp (2 * Real.pi * Complex.I / ((8 * M ^ 2 : ℕ) : ℂ)) := by
    rw [thetaRootOfUnity, Nat.cast_mul, Nat.cast_pow]
    norm_num
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hl]
  exact h.isRoot_cyclotomic (by positivity)

theorem NormalThetaPresentation.exists_good_presentation (hGenericPair2 : Growth4.GenericRegularPair) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M) (hModuleInput : thetaJacobianIndependenceTransfer g M)
    (hAdmissible49 : ThetaProductRadicalMembership g M) (P : NormalThetaPresentation g M)
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ)
    (hAdmissibleSigma : IsParityLift σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsParityLift σ)
    (h₀ : (selectedThetaProduct M σ₀).1 ≠ 0) (h₂ : thetaProductLinearCombination M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 →
      (x₂ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    ∃ T : ThetaConeRealization g M, T.IsAdmissible7 := by
  classical
  obtain ⟨c, hc, W, hWEq, hW, D, hDEq, hD⟩ := exists_weighted_presentations P (fun f : Frame g M => frameJacobianForm M f)
    (fun E : Fin g → ThetaCharacteristic g M => scaledGradientDet M E) (thetaFrameExponent g) (g + 2)
    (fun f => ⟨frame_jacobian_form_mem_algebra M f, theta_frame_homogeneous M f⟩)
    (fun E => ⟨scaled_gradient_mem_jacobian_algebra M E, scaled_gradient_det_homogeneous M E⟩)
  obtain ⟨r, ch, hChIntegral, hch, hCharAux2, hCharSpec, k₁, k₂, hk₁, hk₂⟩ := exists_weighted_char_generators P n₂ hn₂ h₂ σ₀ hAdmissibleSigma h₀
  obtain ⟨a, m, chart, eqn, Δ, ha, hChartAux, hFormAux, hDet, hSpanTop8, hRecover, hChartSpec, het⟩ :=
    P.exists_etale_localized_chart hfin hTraceEq12 hAdmissible49 hc W hWEq hW D hDEq hD ch hChIntegral hch
  obtain ⟨N₁, hN₁, hRadicalBound2⟩ := P.exists_nat_mul_mem_both_radicals hAdmissible49 hc W hW D hD ch hch
  have hNonzero : ∀ G, G ∉ P.relationIdeal2 ↔ aeval P.generator4 G ≠ 0 := fun G => (P.mem_relation_ideal_iff G).not
  have hFracInjective : Function.Injective (algebraMap (SiegelChartAlgebra g) (FunctionField3 g)) := IsFractionRing.injective _ _
  have hch₁ : ch k₁ ∉ P.relationIdeal2 := (hNonzero _).2 (by rw [hk₁]; exact (map_ne_zero_iff _ hFracInjective).2 h₀)
  have hCharCancelModIdeal : ∀ f : MvPolynomial P.PresentationVariable2 ℤ, ch k₂ * f ∈ P.relationIdeal2 ⊔ Ideal.span {ch k₁} →
      ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ P.relationIdeal2 ⊔ Ideal.span {ch k₁} := by
    intro f hf
    obtain ⟨a', ha', b, hb, hab⟩ := Submodule.mem_sup.1 hf
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have ha0 : aeval P.generator4 a' = 0 := (P.mem_relation_ideal_iff a').1 ha'
    let x₁ : P.ring := ⟨aeval P.generator4 (ch k₁), P.aeval_mem_ring2 _⟩
    let x₂ : P.ring := ⟨aeval P.generator4 (ch k₂), P.aeval_mem_ring2 _⟩
    let y : P.ring := ⟨aeval P.generator4 f, P.aeval_mem_ring2 _⟩
    let z : P.ring := ⟨aeval P.generator4 q, P.aeval_mem_ring2 _⟩
    have hxy : x₂ * y = z * x₁ := by
      apply Subtype.ext
      change aeval P.generator4 (ch k₂) * aeval P.generator4 f = aeval P.generator4 q * aeval P.generator4 (ch k₁)
      rw [← map_mul, ← map_mul, ← hab, map_add, ha0, zero_add]
    have hy : Ideal.Quotient.mk (Ideal.span {x₁}) y = 0 := by
      refine hreg x₁ x₂ hk₁ hk₂ ?_
      change Ideal.Quotient.mk _ x₂ * Ideal.Quotient.mk _ y = Ideal.Quotient.mk _ x₂ * 0
      rw [← map_mul, hxy, mul_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x₁)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hy)
    obtain ⟨n, hn, G, hG⟩ := P.exists_integer_clear_denominators2 w.2
    have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow]
      exact Int.natAbs_sq n
    refine ⟨n.natAbs ^ 2, pow_pos (Int.natAbs_pos.2 hn) 2, ?_⟩
    rw [hN, show C (n ^ 2) * f = (C (n ^ 2) * f - C n * G * ch k₁) + C n * G * ch k₁ by ring]
    refine Submodule.add_mem_sup ((P.mem_relation_ideal_iff _).2 ?_)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hwv : (w : FunctionField3 g) * aeval P.generator4 (ch k₁) = aeval P.generator4 f := congrArg Subtype.val hw
    rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, ← hG, ← hwv]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  obtain ⟨Nf, hEqvScaled, hFiberSum⟩ := P.exists_good_reduction hGenericPair2 hModuleInput
    (((Finset.univ.image ch ∪ Finset.univ.image W) ∪ Finset.univ.image D).filter (· ∉ P.relationIdeal2))
    (fun G hG => (Finset.mem_filter.1 hG).2) (ch k₁) (ch k₂) hch₁
    (fun x₁ x₂ h₁ h₂ => hreg x₁ x₂ (h₁.trans hk₁) (h₂.trans hk₂))
    ⟨4 ^ g, 4 ^ g, by positivity, by positivity, hChIntegral k₁, hChIntegral k₂⟩
  obtain ⟨value, hValueSpec⟩ : ∃ value : P.η → Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ τ, sourceSiegel τ →
      ∀ (G : MvPolynomial P.PresentationVariable2 ℤ) (F : SiegelChartAlgebra g), aeval P.generator4 G = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F →
        ∀ x : siegelChartOpen g, x.1 none = 1 → symmetricMatrixOfCoordinates x.1 = τ →
          aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = F.1 x :=
    ⟨fun y τ => if h : sourceSiegel τ then (P.exists_specialization_at_theta_constants h).choose y else 0, fun τ hτ => by
      simpa only [hτ, ↓reduceDIte] using (P.exists_specialization_at_theta_constants hτ).choose_spec⟩
  set N₀ := a.natAbs * N₁ * Nf with hN₀
  have hNPos : 0 < N₀ := Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.2 ha) hN₁) hEqvScaled
  have haN : ∀ N : ℕ, N₀ ∣ N → a ∣ (N : ℤ) := fun N h =>
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((dvd_mul_right a.natAbs N₁).mul_right Nf).trans h))
  have hDvdCast : ∀ N : ℕ, N₀ ∣ N → (N₁ : ℤ) ∣ (N : ℤ) := fun N h =>
    Int.natCast_dvd_natCast.2 (((dvd_mul_left N₁ a.natAbs).mul_right Nf).trans h)
  have hNfDvd : Nf ∣ N₀ := dvd_mul_left _ _
  have hMulMem3 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun f => Ideal.Quotient.mk P.relationIdeal2 (W f))).radical := fun N hN k =>
    quotient_mem_radical_span _ _ (C_mul_mem_of_dvd (hDvdCast N hN) (hRadicalBound2 k).1)
  have hMulMem2 : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun E => Ideal.Quotient.mk P.relationIdeal2 (D E))).radical := fun N hN k =>
    quotient_mem_radical_span _ _ (C_mul_mem_of_dvd (hDvdCast N hN) (hRadicalBound2 k).2)
  have hMulMem : ∀ N : ℕ, N₀ ∣ N → ∀ k, Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k) ∈
      (Ideal.span (Set.range fun p : Frame g M × (Fin g → ThetaCharacteristic g M) =>
        Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D p.2 * W p.1)))).radical := by
    intro N hN k
    have h₁ : Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.relationIdeal2 (C a * ch k)}).radical := by
      refine Ideal.le_radical ?_
      obtain ⟨b, hb⟩ := haN N hN
      have hMulEq : C (N : ℤ) * ch k = C b * (C a * ch k) := by rw [hb, C_mul]; ring
      rw [hMulEq, map_mul (Ideal.Quotient.mk P.relationIdeal2) (C b)]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (Ideal.Quotient.mk P.relationIdeal2 (C a * ch k)))
    have hmem : Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k) ∈
        (Ideal.span {Ideal.Quotient.mk P.relationIdeal2 (C a * ch k)} *
          Ideal.span (Set.range fun f => Ideal.Quotient.mk P.relationIdeal2 (W f)) *
          Ideal.span (Set.range fun E => Ideal.Quotient.mk P.relationIdeal2 (D E))).radical := by
      rw [Ideal.radical_mul, Ideal.radical_mul]
      exact ⟨⟨h₁, hMulMem3 N hN k⟩, hMulMem2 N hN k⟩
    refine Ideal.radical_mono ?_ hmem
    rw [Ideal.span_mul_span, Ideal.span_mul_span, Ideal.span_le]
    intro z hz
    obtain ⟨xy, hxy, w, hw, rfl⟩ := Set.mem_mul.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hxy
    obtain ⟨E, rfl⟩ := hw
    obtain ⟨f, rfl⟩ := hy
    rw [Set.mem_singleton_iff.1 hx]
    refine Ideal.subset_span ⟨(f, E), ?_⟩
    simp only [map_mul]
    ring
  have hsmooth : ∀ N : ℕ, N₀ ∣ N → ∀ k,
      Algebra.Smooth ℤ (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k))) :=
    fun N hN k => CotangentLifting.smooth_away_of_mem_radical _ _ (hMulMem N hN k) fun p =>
      CotangentLifting.smooth_of_aeval_etale _ (het k p.1 p.2)
  have hint : ∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ∈ P.relationIdeal2 := by
    intro y
    obtain ⟨q, hq, hAevalEq⟩ := P.integral y
    refine ⟨q, hq, (P.mem_relation_ideal_iff _).2 ?_⟩
    have hφ : (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g).toRingHom.comp
        (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M) :=
      MvPolynomial.ringHom_ext (fun n => ringHom_C_int_eq _ _ n)
        (fun a => by simp [NormalThetaPresentation.generator4])
    have h := Polynomial.hom_eval₂ q (rename Sum.inl).toRingHom
      (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g).toRingHom (X (Sum.inr y))
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.trans hAevalEq
  refine ⟨{
      cone :=
        { θ := ThetaCharacteristic g M, η := P.η, Φ := Frame g M, A := Fin m, wt := P.wt, «I» := P.relationIdeal2,
          blockOfSubmodules := fun G hG n => P.weighted_component_mem_kernel hG n, integral := hint,
          k₁ := thetaFrameExponent g, W := W, weightedHomogeneous := hWEq,
          bound := fun α => (Finset.univ.image fun i => (Sum.inl ((chart α).2.1 i) : P.PresentationVariable2))ᶜ,
          eqn := eqn, genMem := hChartAux, Δ := Δ, homogeneous2 := hFormAux, dvd2 := hDet, span := hSpanTop8 }
      thetaEquiv := Equiv.refl _, frameEquiv := Equiv.refl _, value := value, c := c, hCPos9 := hc, k₁_eq := rfl,
      vanishing3 := ?_, ρ := (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g).toRingHom,
      hRhoDef4 := rfl, hRhoX2 := fun a => aeval_X _ _, hWEvaluation := hW, D := D, hDSize := hDEq, hD4 := hD,
      root := X (Sum.inr P.root), hRootWeightZero := ?_, hRhoRoot := (aeval_X _ _).trans P.genRootEq,
      r := r, ch := ch, hChHomogeneous := hChIntegral, hChExpansion := ?_,
      hChNonzero := fun k => (hNonzero _).2 (hCharAux2 k),
      hPolynomialLift := fun F hF => P.exists_pos_nat_mul_eq_aeval2 hF, reduceExists := ?_,
      hHomogeneousLift := fun G d hG => P.homogeneous_fraction_aeval hG,
      N₀ := N₀, hNPos17 := hNPos, smooth := hsmooth,
      spanTop := fun N hN k => span_localization_eq_top _ (hMulMem3 N hN k),
      spanDivisors := fun N hN k => span_localization_eq_top _ (hMulMem2 N hN k), polynomialJacobianCoords := ?_,
      Φ := Polynomial.cyclotomic (8 * M ^ 2) ℤ, hPhiMonic := Polynomial.cyclotomic.monic _ _,
      hReduction13 := ?_, hPhiSeparable := fun p hp hNotDvd => (hFiberSum p hp fun h => hNotDvd (h.trans hNfDvd)).1,
      k₁ := k₁, k₂ := k₂, fibre := ?_, hDeltaDivisors := ?_, radicalMem := ?_ },
    ⟨rfl, fun σ hσ hNeZero46 => hCharSpec σ hσ fun h => hNeZero46 (Subtype.ext h), hCharCancelModIdeal⟩⟩
  · intro τ hτ
    obtain ⟨x₀, hRootMem, hRootSpec⟩ := exists_siegelChart_point hτ 1
    have hv : ∀ (G : MvPolynomial P.PresentationVariable2 ℤ) (F : SiegelChartAlgebra g),
        aeval P.generator4 G = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F →
        aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ F :=
      fun G F h => hValueSpec τ hτ G F h x₀ hRootSpec hRootMem
    have hValueEq : ∀ f, ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (frameJacobianForm M f) = thetaFrameDeterminant M τ f := fun f => by
      change (frameJacobianForm M f).1 x₀ = _
      rw [frameJacobianForm_apply, hRootSpec, hRootMem, one_pow, one_mul]
    have hT : ∀ σ, ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (selectedThetaProduct M σ).1 = selectedThetaConstantProduct M τ σ := by
      intro σ
      rw [selectedThetaProduct, SubmonoidClass.coe_finsetProd, map_prod, selectedThetaConstantProduct]
      refine Finset.prod_congr rfl fun s _ => ?_
      change (thetaGenerator M (σ s)).1 x₀ = _
      rw [scaledThetaConstant_apply, hRootSpec, hRootMem, one_mul]
    have hWEval : ∀ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (W f) =
        c * thetaFrameDeterminant M τ f := fun f => by
      rw [hv (W f) ((c : SiegelChartAlgebra g) * frameJacobianForm M f) (by rw [map_mul, map_natCast]; exact hW f), map_mul,
        map_natCast, hValueEq]
    have hDEval : ∀ E, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (D E) =
        c * ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (scaledGradientDet M E) := fun E => by
      rw [hv (D E) ((c : SiegelChartAlgebra g) * scaledGradientDet M E) (by rw [map_mul, map_natCast]; exact hD E), map_mul,
        map_natCast]
    have hI : ∀ G ∈ P.relationIdeal2, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = 0 := fun G hG =>
      (hv G 0 (by rw [map_zero]; exact (P.mem_relation_ideal_iff G).1 hG)).trans (map_zero _)
    obtain ⟨σ, hσ, hστ⟩ := hAdmissible49.2 τ hτ
    let φ : thetaJacobianAlgebra g M →+* ℂ :=
      (ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀).toRingHom.comp (thetaJacobianAlgebra g M).val.toRingHom
    have hPhiNe : φ (selectedThetaProduct M σ) ≠ 0 := by
      change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (selectedThetaProduct M σ).1 ≠ 0
      rw [hT]
      exact hστ
    obtain ⟨f, hf⟩ := exists_ne_zero_of_mem_radical φ _ (hAdmissible49.1 σ hσ).1 hPhiNe
    obtain ⟨E, hE⟩ := exists_ne_zero_of_mem_radical φ _ (hAdmissible49.1 σ hσ).2 hPhiNe
    change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (frameJacobianForm M f) ≠ 0 at hf
    change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x₀ (scaledGradientDet M E) ≠ 0 at hE
    rw [hValueEq] at hf
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    change (∀ G ∈ P.relationIdeal2, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) G = 0) ∧
      (∃ α, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (Δ α) ≠ 0) ∧
      (∃ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (W f) ≠ 0) ∧
      ∀ f, aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (W f) = c * thetaFrameDeterminant M τ f
    refine ⟨hI, ?_, ⟨f, by rw [hWEval]; exact mul_ne_zero hc' hf⟩, hWEval⟩
    obtain ⟨hSigmaMem, hSigmaNe⟩ := hCharSpec σ hσ fun h => hστ (by rw [← hT, h, map_zero])
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    let ψ : MvPolynomial P.PresentationVariable2 ℤ →+* ℂ :=
      (aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] ℂ).toRingHom
    have hle : P.relationIdeal2 ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker ψ :=
      sup_le (fun G hG => hI G hG) (Ideal.span_le.2 (by rintro _ ⟨α, rfl⟩; exact imported_bound_spec α))
    have h0 := (RingHom.ker_isPrime ψ).radical_le_iff.2 hle (hChartSpec hSigmaMem f E)
    rw [RingHom.mem_ker] at h0
    change aeval (Sum.elim (thetaConstant M τ) fun y => value y τ) (C a * (ch hSigmaMem * D E * W f)) = 0 at h0
    rw [map_mul, map_mul, map_mul, aeval_C, hv _ _ hSigmaNe, hT, hDEval, hWEval] at h0
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hστ (mul_ne_zero hc' hE)) (mul_ne_zero hc' hf)) h0
    simpa using ha
  · rw [← P.genEq]
    exact isWeightedHomogeneous_X ℤ _ (Sum.inr P.root : P.PresentationVariable2)
  · intro k
    obtain ⟨n, hn, e⟩ := hch k
    refine ⟨n, hn, e.trans ?_⟩
    simp only [thetaProductLinearCombination, map_sum, map_mul, map_intCast]
  · intro G k
    obtain ⟨n, hn, e⟩ := hch k
    obtain ⟨hx, hxi⟩ := P.aeval_mem_field_and_isIntegral G
    obtain ⟨m', hm'⟩ := integral_mul_product_pow_mem hfin hTraceEq12 hAdmissible49 hn hx hxi
    obtain ⟨F, hF, hFEq⟩ := Subalgebra.mem_map.1 hm'
    refine ⟨m', F, hF, ?_⟩
    change aeval P.generator4 G * aeval P.generator4 (ch k) ^ m' = _
    rw [e, ← hFEq]
    rfl
  · intro N hN k f hf
    change W f ∉ P.relationIdeal2 at hf
    by_cases ht : C (N : ℤ) * ch k ∈ P.relationIdeal2
    · have h0 : (0 : P.differenceQuotient) ∈ Submonoid.powers (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k)) :=
        (Submonoid.mem_powers_iff _ _).2 ⟨1, by rw [pow_one, Ideal.Quotient.eq_zero_iff_mem.2 ht]⟩
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.relationIdeal2 (C (N : ℤ) * ch k))) :=
        IsLocalization.subsingleton h0
      exact ⟨fun _ => 0, fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    · refine Classical.choice ?_
      have hAevalNe : aeval P.generator4 (ch k) ≠ 0 := fun h =>
        ht ((P.mem_relation_ideal_iff _).2 (by rw [map_mul, h, mul_zero]))
      obtain ⟨E, hE⟩ : ∃ E, D E ∉ P.relationIdeal2 := by
        by_contra imported_bound_spec
        push Not at imported_bound_spec
        obtain ⟨n, hn⟩ := hMulMem2 N hN k
        have hSpanBot : Ideal.span (Set.range fun E => Ideal.Quotient.mk P.relationIdeal2 (D E)) = ⊥ :=
          Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.2 (imported_bound_spec E))
        rw [hSpanBot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, P.mem_relation_ideal_iff, map_pow] at hn
        exact ht ((P.mem_relation_ideal_iff _).2 (pow_eq_zero_iff'.1 hn).1)
      have hProdNotMem : C a * (ch k * D E * W f) ∉ P.relationIdeal2 := by
        rw [hNonzero, map_mul, map_mul, map_mul, aeval_C]
        refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hAevalNe ((hNonzero _).1 hE)) ((hNonzero _).1 hf))
        rw [algebraMap_int_eq, eq_intCast]
        have : CharZero (FunctionField3 g) := charZero_of_injective_algebraMap (algebraMap ℚ (FunctionField3 g)).injective
        exact_mod_cast ha
      have := hsmooth N hN k
      exact localized_chart_presentation P W hW
        (fun p : Frame g M × (Fin g → ThetaCharacteristic g M) => Ideal.Quotient.mk P.relationIdeal2 (C a * (ch k * D p.2 * W p.1)))
        Prod.fst (fun p => het k p.1 p.2) ht (hMulMem N hN k) f hf hProdNotMem (het k f E)
  · change Polynomial.aeval (X (Sum.inr P.root) : MvPolynomial P.PresentationVariable2 ℤ) (Polynomial.cyclotomic (8 * M ^ 2) ℤ) ∈
      P.relationIdeal2
    rw [P.mem_relation_ideal_iff, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change Polynomial.aeval (P.gen P.root) _ = 0
    rw [P.genRootEq, Polynomial.aeval_algebraMap_apply, aeval_twistRoot_cyclotomic hM, map_zero]
  · intro p hp hNotDvd hFrob _ _ ω hω
    obtain ⟨hprime, hnot, hFrobSpec⟩ := (hFiberSum p hp fun h => hNotDvd (h.trans hNfDvd)).2 hFrob ω hω
    refine ⟨hprime, fun k' hk' => hnot _ ?_, fun f hf => hnot _ ?_, fun E hE => hnot _ ?_, hFrobSpec⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem ch (Finset.mem_univ k'))), hk'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem W (Finset.mem_univ f))), hf⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image_of_mem D (Finset.mem_univ E)), hE⟩
  · intro α
    exact ⟨(chart α).1, (chart α).2.1, (chart α).2.2, (hRecover α).1, (hRecover α).2.1,
      (dvd_mul_left _ _).trans (hRecover α).2.2⟩
  · intro k f E
    obtain ⟨b, hb⟩ := haN N₀ dvd_rfl
    have h := Ideal.mul_mem_left _ (C b) (hChartSpec k f E)
    convert h using 1
    rw [hb, C_mul]
    ring

theorem NormalThetaPresentation.nonempty_charts_of_regular_pair (hGenericPair2 : Growth4.GenericRegularPair) (hM : 0 < M) (h4 : 4 ∣ M)
    (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M) (hModuleInput : thetaJacobianIndependenceTransfer g M)
    (hAdmissible49 : ThetaProductRadicalMembership g M) (P : NormalThetaPresentation g M)
    (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ)
    (hAdmissibleSigma : IsParityLift σ₀) (hn₂ : ∀ σ, n₂ σ ≠ 0 → IsParityLift σ)
    (h₀ : (selectedThetaProduct M σ₀).1 ≠ 0) (h₂ : thetaProductLinearCombination M n₂ ≠ 0)
    (hreg : ∀ x₁ x₂ : P.ring,
      (x₁ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 →
      (x₂ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) :
    Nonempty (ThetaConeRealization g M) :=
  let ⟨T, _⟩ := P.exists_good_presentation hGenericPair2 hM h4 hfin hTraceEq12 hModuleInput hAdmissible49 σ₀ n₂ hAdmissibleSigma hn₂ h₀ h₂ hreg
  ⟨T⟩

end ArithmeticCore.AbelianHeights2
