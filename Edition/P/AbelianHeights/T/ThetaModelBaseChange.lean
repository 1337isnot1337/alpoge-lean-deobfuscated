/- Reading edition
Shows evaluated theta polynomials are holomorphic, identifies the theta relation ideal
over a subfield with a comap of the complex one, and deduces compatibility of theta models
with base change.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs
import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private theorem differentiable_eval_thetaSeries {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (p : MvPolynomial (ThetaCharacteristic g M) k) :
    Differentiable ℂ (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => thetaSeries M τ z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact differentiable_const (s a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, eval₂Hom_X']
    exact hp.mul (ThetaAnalysis.differentiable_theta_series hτ.2 c)

private theorem theta_ideal_is_prime2 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) : (thetaRelationIdeal k s τ M).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 := congrFun (RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h)) 0
    simp at h1
  · simp only [thetaRelationIdeal, RingHom.mem_ker, map_mul] at hpq ⊢
    by_contra! h
    obtain ⟨hp, hq⟩ := h
    have ex : ∀ f : (Fin g → ℂ) → ℂ, f ≠ 0 → ∃ z, f z ≠ 0 := fun f hf => by
      by_contra! h'
      exact hf (funext h')
    have h1 := ThetaAnalysis.ae_ne_zero_of_differentiable
      (differentiable_eval_thetaSeries s hτ p) (ex _ hp)
    have h2 := ThetaAnalysis.ae_ne_zero_of_differentiable
      (differentiable_eval_thetaSeries s hτ q) (ex _ hq)
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    exact mul_ne_zero hz1 hz2 (congrFun hpq z)

private theorem thetaIdeal_eq_comap_map {k : Type} [Field k] (s : k →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    thetaRelationIdeal k s τ M =
      Ideal.comap (MvPolynomial.map s) (thetaRelationIdeal ℂ (RingHom.id ℂ) τ M) := by
  ext p
  simp only [thetaRelationIdeal, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
    RingHom.comp_id]

private theorem algebraic_compat_of_comp_eq {L L₁ K K₁ : Type} [Field L] [NumberField L]
    [Field L₁] [NumberField L₁] [Field K] [Field K₁] [Algebra L L₁]
    (b : L →+* K) (c : L₁ →+* K₁) (φ : K →+* K₁) (hφ : φ.comp b = c.comp (algebraMap L L₁))
    (halg : ∀ k : K, (letI := b.toAlgebra; IsAlgebraic L k) → k ∈ Set.range b) :
    letI := b.toAlgebra; letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x → LinearIndependent L₁ (φ ∘ x) := by
  let := b.toAlgebra
  let := c.toAlgebra
  intro n x hx
  let : Algebra L K₁ := (c.comp (algebraMap L L₁)).toAlgebra
  have : IsScalarTower L L₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let algHom : K →ₐ[L] K₁ := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let A : IntermediateField L K₁ := algHom.fieldRange
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  let pb := Field.powerBasisOfFiniteOfSeparable L L₁
  have hint : IsIntegral L (algebraMap L₁ K₁ pb.gen) :=
    (Algebra.IsIntegral.isIntegral pb.gen).map (IsScalarTower.toAlgHom L L₁ K₁)
  have hintA : IsIntegral A (algebraMap L₁ K₁ pb.gen) := hint.tower_top
  have hdvd : minpoly A (algebraMap L₁ K₁ pb.gen) ∣
      (minpoly L pb.gen).map (algebraMap L A) := by
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom L L₁ K₁) (algebraMap L₁ K₁).injective pb.gen]
    exact minpoly.dvd_map_of_isScalarTower L A _
  have hcoeff : ∀ j, (minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j ∈
      Set.range (algebraMap L A) := by
    intro j
    have hj := Polynomial.isIntegral_coeff_of_dvd _ _
      (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)) (minpoly.monic hintA) hdvd j
    obtain ⟨k, hk⟩ := AlgHom.mem_fieldRange.mp ((minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j).2
    have hIntegral : IsIntegral L k := by
      rw [← isIntegral_algHom_iff algHom algHom.injective, hk]
      exact hj.map A.val
    obtain ⟨a, rfl⟩ := halg k hIntegral.isAlgebraic
    exact ⟨a, Subtype.ext ((algHom.commutes a).symm.trans hk)⟩
  obtain ⟨q₀, hLiftMap6, hLiftDegree2, hLiftMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hintA)
  have hRoot : Polynomial.aeval pb.gen q₀ = 0 := by
    apply (algebraMap L₁ K₁).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap A,
      hLiftMap6, minpoly.aeval]
  have hDimLe : pb.dim ≤ (minpoly A (algebraMap L₁ K₁ pb.gen)).natDegree := by
    rw [← hLiftDegree2, ← pb.natDegree_minpoly]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L pb.gen hRoot) hLiftMonic.ne_zero
  have hli : LinearIndependent A (algebraMap L₁ K₁ ∘ pb.basis) := by
    have := (linearIndependent_pow (K := A) (algebraMap L₁ K₁ pb.gen)).comp (Fin.castLE hDimLe)
      (Fin.castLE_injective hDimLe)
    convert this using 1
    funext i
    simp [pb.coe_basis]
  have H : A.LinearDisjoint L₁ := IntermediateField.LinearDisjoint.of_basis_right' pb.basis hli
  have hxA : LinearIndependent L
      (fun j => (⟨φ (x j), AlgHom.mem_fieldRange.mpr ⟨x j, rfl⟩⟩ : A)) := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hx.map' algHom.toLinearMap (LinearMap.ker_eq_bot.mpr algHom.injective)
  exact H.linearIndependent_left hxA

theorem baseChange_thetaModel : baseChangeThetaModel := by
  intro g M hM τ L _ _ i L₁ _ _ _ i₁ F _ _ ρ hτ hi hρ hInj2 halg
  classical
  have hI₁ := thetaIdeal_eq_comap_map (M := M) i₁ τ
  have hI := thetaIdeal_eq_comap_map (M := M) i τ
  have hMapComp2 : (MvPolynomial.map i₁).comp (MvPolynomial.map (algebraMap L L₁)) =
      (MvPolynomial.map i : MvPolynomial (ThetaCharacteristic g M) L →+* _) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hi]
  have hComapEq : Ideal.comap (MvPolynomial.map (algebraMap L L₁)) (thetaRelationIdeal L₁ i₁ τ M) =
      thetaRelationIdeal L i τ M := by
    rw [hI₁, hI, Ideal.comap_comap, hMapComp2]
  have : (thetaRelationIdeal L₁ i₁ τ M).IsPrime := theta_ideal_is_prime2 i₁ hτ
  let Q₁ := MvPolynomial (ThetaCharacteristic g M) L₁ ⧸ thetaRelationIdeal L₁ i₁ τ M
  let F₁ := FractionRing Q₁
  let ρ₁ : MvPolynomial (ThetaCharacteristic g M) L₁ →ₐ[L₁] F₁ :=
    (IsScalarTower.toAlgHom L₁ Q₁ F₁).comp (Ideal.Quotient.mkₐ L₁ _)
  have hKer : RingHom.ker ρ₁ = thetaRelationIdeal L₁ i₁ τ M := by
    ext p
    simp [ρ₁, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hAdmissible : thetaIdealDefinedOver L₁ i₁ τ M := by
    unfold thetaIdealDefinedOver
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hI₁.le
    · rw [← hInj2, ← hMapComp2, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hComapEq.ge)
  have hC₁ : ∀ a : L₁, ρ₁ (C a) = algebraMap L₁ F₁ a := fun a => ρ₁.commutes a
  have hC : ∀ a : L, ρ (C a) = algebraMap L F a := fun a => ρ.commutes a
  let ψ : MvPolynomial (ThetaCharacteristic g M) L →+* F₁ :=
    (ρ₁ : MvPolynomial (ThetaCharacteristic g M) L₁ →+* F₁).comp (MvPolynomial.map (algebraMap L L₁))
  have hPsiC : ∀ a : L, ψ (C a) = algebraMap L₁ F₁ (algebraMap L L₁ a) := fun a => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, hC₁]
  have hPsiX : ∀ c, ψ (X c) = ρ₁ (X c) := fun c => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_X, RingHom.coe_coe]
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ thetaRelationIdeal L i τ M := fun p => by
    have h := RingHom.mem_ker (f := ρ₁) (r := MvPolynomial.map (algebraMap L L₁) p)
    rw [hKer] at h
    rw [← hComapEq, Ideal.mem_comap, h]
    rfl
  have hKerIff : ∀ p, ρ p = 0 ↔ p ∈ thetaRelationIdeal L i τ M := fun p => by
    rw [← hρ, RingHom.mem_ker]
  have : (thetaRelationIdeal L i τ M).IsPrime := hρ ▸ RingHom.ker_isPrime ρ
  let Q := MvPolynomial (ThetaCharacteristic g M) L ⧸ thetaRelationIdeal L i τ M
  let liftAlg : Q →ₐ[L] F := Ideal.Quotient.liftₐ _ ρ fun p hp => (hKerIff p).mpr hp
  let liftHom : Q →+* F₁ := Ideal.Quotient.lift _ ψ fun p hp => (hψ p).mpr hp
  have hInj : Function.Injective liftAlg := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hKerIff p).mp hx)
  have hInjAlt : Function.Injective liftHom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hψ p).mp hx)
  let fracField := FractionRing Q
  let α : fracField →ₐ[L] F := IsFractionRing.liftAlgHom hInj
  let β : fracField →+* F₁ := IsFractionRing.lift hInjAlt
  let π : MvPolynomial (ThetaCharacteristic g M) L →+* fracField :=
    (algebraMap Q fracField).comp (Ideal.Quotient.mk _)
  have hAlphaPi : ∀ p, α (π p) = ρ p := fun p => by
    simp [α, π, liftAlg, IsFractionRing.lift_algebraMap]
    rfl
  have hBetaPi : ∀ p, β (π p) = ψ p := fun p => by
    simp [β, π, liftHom, IsFractionRing.lift_algebraMap]
    rfl
  have hLift : ∀ x ∈ thetaFunctionField hM ρ, ∃ y, β y ∈ thetaFunctionField hM ρ₁ ∧ α y = x := by
    intro x hx
    have hle : (thetaFunctionField hM ρ).toSubfield ≤
        ((thetaFunctionField hM ρ₁).toSubfield.comap β).map (α : fracField →+* F) := by
      rw [thetaFunctionField, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · refine Subfield.mem_map.mpr ⟨π (C a), ?_, ?_⟩
        · show β (π (C a)) ∈ thetaFunctionField hM ρ₁
          rw [hBetaPi, hPsiC]
          exact (thetaFunctionField hM ρ₁).algebraMap_mem _
        · show α (π (C a)) = _
          rw [hAlphaPi, hC]
      · refine Subfield.mem_map.mpr ⟨π (X c) / π (X (zeroCharacteristic hM)), ?_, ?_⟩
        · show β (π (X c) / π (X (zeroCharacteristic hM))) ∈ thetaFunctionField hM ρ₁
          rw [map_div₀, hBetaPi, hBetaPi, hPsiX, hPsiX]
          exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
        · show α (π (X c) / π (X (zeroCharacteristic hM))) = _
          rw [map_div₀, hAlphaPi, hAlphaPi]
          rfl
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (hle hx)
    exact ⟨y, hy, hxy⟩
  have hRange : ∀ x : thetaFunctionField hM ρ, (x : F) ∈ α.range := fun x => by
    obtain ⟨y, -, hy⟩ := hLift x x.2
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjectiveField α
  have he : ∀ y (h : α y ∈ α.range), e.symm ⟨α y, h⟩ = y := fun y h => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  let ι : thetaFunctionField hM ρ →+* α.range :=
    ((thetaFunctionField hM ρ).val.toRingHom).codRestrict α.range hRange
  let φ' : thetaFunctionField hM ρ →+* F₁ := β.comp (e.symm.toAlgHom.toRingHom.comp ι)
  have hPhiCompatible : ∀ (y : fracField) (x : thetaFunctionField hM ρ), (x : F) = α y → φ' x = β y := by
    intro y x hxy
    have hι : ι x = ⟨α y, AlgHom.mem_range_self α y⟩ := Subtype.ext hxy
    show β (e.symm (ι x)) = β y
    rw [hι]
    exact congrArg β (he y _)
  have hMem : ∀ x, φ' x ∈ thetaFunctionField hM ρ₁ := fun x => by
    obtain ⟨y, hy, hxy⟩ := hLift x x.2
    rw [hPhiCompatible y x hxy.symm]
    exact hy
  let φ : thetaFunctionField hM ρ →+* thetaFunctionField hM ρ₁ := φ'.codRestrict _ hMem
  have hCompat : ∀ (y : fracField) (x : thetaFunctionField hM ρ), (x : F) = α y → (φ x : F₁) = β y :=
    hPhiCompatible
  have hComm : φ.comp (algebraMap L (thetaFunctionField hM ρ)) =
      (algebraMap L₁ (thetaFunctionField hM ρ₁)).comp (algebraMap L L₁) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [hCompat (π (C a)) _ (by rw [hAlphaPi, hC]; rfl), hBetaPi, hPsiC]
    rfl
  refine ⟨F₁, inferInstance, inferInstance, ρ₁, φ, hKer, hAdmissible, hComm, ?_, ?_⟩
  · have hb : (algebraMap L (thetaFunctionField hM ρ)).toAlgebra =
        (inferInstance : Algebra L (thetaFunctionField hM ρ)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    refine algebraic_compat_of_comp_eq _ _ φ hComm fun k hk => halg k ?_
    rw [hb] at hk
    exact hk
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle : (thetaFunctionField hM ρ₁).toSubfield ≤
        (Subfield.closure (Set.range (algebraMap L₁ (thetaFunctionField hM ρ₁)) ∪
          Set.range φ)).map (thetaFunctionField hM ρ₁).val.toRingHom := by
      have hadj : (thetaFunctionField hM ρ₁).toSubfield = Subfield.closure
          (Set.range (algebraMap L₁ F₁) ∪ Set.range fun c =>
            ρ₁ (X c) / ρ₁ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) :=
        IntermediateField.adjoin_toSubfield _ _
      rw [hadj]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Subfield.mem_map.mpr
          ⟨algebraMap L₁ _ a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · refine Subfield.mem_map.mpr
          ⟨φ (thetaRatio2 hM ρ c), Subfield.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
        show (φ (thetaRatio2 hM ρ c) : F₁) = _
        rw [hCompat (π (X c) / π (X (zeroCharacteristic hM))) _
          (by rw [map_div₀, hAlphaPi, hAlphaPi]; rfl), map_div₀, hBetaPi, hBetaPi, hPsiX, hPsiX]
        rfl
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end ArithmeticCore.AbelianHeights2
