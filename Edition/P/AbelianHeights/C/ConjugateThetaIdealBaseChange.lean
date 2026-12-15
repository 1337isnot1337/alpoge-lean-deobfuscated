/- Reading edition
Constructs complex automorphism extensions for number fields and linear coefficient
projections on multivariate polynomials to prove base-change compatibility for conjugated
theta relation ideals and establish the conjugate transfer theorem.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Cardinal

private lemma card_numberField_le_aleph0 (L : Type) [Field L] [NumberField L] : #L ≤ ℵ₀ := by
  have hinj : Function.Injective (Module.finBasis ℚ L).equivFun :=
    (Module.finBasis ℚ L).equivFun.injective
  have : Countable L := hinj.countable
  exact Cardinal.mk_le_aleph0

private lemma exists_ringEquiv_extending_embeddings {L K₁ K₂ : Type} [Field L] [Field K₁] [Field K₂]
    [IsAlgClosed K₁] [IsAlgClosed K₂] (hL : #L ≤ ℵ₀) (hK : ℵ₀ < #K₁) (hCardEq12 : #K₁ = #K₂)
    (f : L →+* K₁) (g : L →+* K₂) : ∃ φ : K₁ ≃+* K₂, ∀ x, φ (f x) = g x := by
  let : Algebra L K₁ := f.toAlgebra
  let : Algebra L K₂ := g.toAlgebra
  have : FaithfulSMul L K₁ := (faithfulSMul_iff_algebraMap_injective L K₁).mpr f.injective
  have : FaithfulSMul L K₂ := (faithfulSMul_iff_algebraMap_injective L K₂).mpr g.injective
  obtain ⟨t₁, ht₁⟩ := exists_isTranscendenceBasis L K₁
  obtain ⟨t₂, ht₂⟩ := exists_isTranscendenceBasis L K₂
  have c₁ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₁ hL hK
  have c₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht₂ hL
    (hCardEq12 ▸ hK)
  obtain ⟨e⟩ : Nonempty (t₁ ≃ t₂) := Cardinal.eq.mp (c₁.symm.trans (hCardEq12.trans c₂))
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₁
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht₂
  let E : Algebra.adjoin L (Set.range ((↑) : t₁ → K₁)) ≃ₐ[L]
      Algebra.adjoin L (Set.range ((↑) : t₂ → K₂)) :=
    (ht₁.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv L e)).trans ht₂.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K₁ K₂ E.toRingEquiv, fun x => ?_⟩
  have h₁ : f x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₁ → K₁))) K₁
      (algebraMap L _ x) := rfl
  have h₂ : g x = algebraMap (Algebra.adjoin L (Set.range ((↑) : t₂ → K₂))) K₂
      (algebraMap L _ x) := rfl
  rw [h₁, IsAlgClosure.equivOfEquiv_algebraMap, h₂]
  simp

private lemma exists_complex_aut_comp_eq (L : Type) [Field L] [NumberField L]
    (i s : L →+* ℂ) : ∃ φ : ℂ ≃+* ℂ, ∀ x, φ (i x) = s x :=
  exists_ringEquiv_extending_embeddings (card_numberField_le_aleph0 L)
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl i s


private lemma not_algIndep_quotient_map_equiv {ι : Type} (φ : ℂ ≃+* ℂ) (J : Ideal (MvPolynomial ι ℂ))
    {k : ℕ} (h : ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J, ¬ AlgebraicIndependent ℂ v) :
    ∀ v : Fin k → MvPolynomial ι ℂ ⧸ J.map (MvPolynomial.map (φ : ℂ →+* ℂ)),
      ¬ AlgebraicIndependent ℂ v := by
  intro v hv
  have hcoe : ((MvPolynomial.mapEquiv ι φ : MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ) :
      MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) = MvPolynomial.map (φ : ℂ →+* ℂ) :=
    RingHom.ext fun _ => rfl
  let Ψ := Ideal.quotientEquiv J (J.map (MvPolynomial.map (φ : ℂ →+* ℂ)))
    (MvPolynomial.mapEquiv ι φ) (by rw [hcoe])
  have hΨ : ∀ p, Ψ (Ideal.Quotient.mk J p) =
      Ideal.Quotient.mk _ (MvPolynomial.map (φ : ℂ →+* ℂ) p) := fun p => by
    simp only [Ψ, Ideal.quotientEquiv_mk]
    rfl
  have key : ∀ p : MvPolynomial (Fin k) ℂ,
      Ψ (aeval (fun n => Ψ.symm (v n)) p) = aeval v (MvPolynomial.map (φ : ℂ →+* ℂ) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, map_C, aeval_C]
      show Ψ (Ideal.Quotient.mk J (C a)) = Ideal.Quotient.mk _ (C (φ a))
      rw [hΨ, map_C]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, hp, aeval_X, map_X, RingEquiv.apply_symm_apply]
  refine h (fun n => Ψ.symm (v n)) ?_
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 := key p
  rw [hp, map_zero] at h1
  have h2 := (algebraicIndependent_iff.mp hv) _ h1.symm
  exact MvPolynomial.map_injective _ φ.injective (by rw [h2, map_zero])

variable {g M : ℕ}

private lemma eval2Hom_pi_apply {L ι : Type} [Field L] (s : L →+* ℂ)
    (f : ι → (Fin g → ℂ) → ℂ) (p : MvPolynomial ι L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) f p z = eval₂ s (fun c => f c z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p n hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma mem_thetaRelationIdeal_iff3 {L : Type} [Field L] (s : L →+* ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (p : MvPolynomial (ThetaCharacteristic g M) L) :
    p ∈ thetaRelationIdeal2 L s τ' M σ ε ↔ ∀ z, evalThetaPolynomial s τ' σ ε p z = 0 := by
  rw [thetaRelationIdeal2, RingHom.mem_ker, funext_iff]
  simp only [eval2Hom_pi_apply, evalThetaPolynomial, Pi.zero_apply]

private lemma analyticOnNhd_evalThetaPolynomial (hA : ThetaSeriesAnalyticity) {L : Type} [Field L]
    (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : sourceSiegel τ')
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (p : MvPolynomial (ThetaCharacteristic g M) L) :
    AnalyticOnNhd ℂ (evalThetaPolynomial s τ' σ ε p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    convert (analyticOnNhd_const (v := s a) : AnalyticOnNhd ℂ (fun _ : Fin g → ℂ => s a) _)
      using 1
    funext z
    simp [evalThetaPolynomial]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [evalThetaPolynomial]
  | mul_X p n hp =>
    convert hp.mul ((analyticOnNhd_const (v := ε n)).mul (hA g M τ' hτ' (σ n))) using 1
    funext z
    simp [evalThetaPolynomial]

private lemma exists_frac_rep_div {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (A B : MvPolynomial (ThetaCharacteristic g M) L) :
    ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ A / ρ B = ρ PQ.1 / ρ PQ.2 := by
  by_cases hB : ρ B = 0
  · exact ⟨(0, 1), by simp, by simp [hB]⟩
  · exact ⟨(A, B), hB, rfl⟩

private lemma exists_div_of_mem_generated_field {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (k : F)
    (hk : k ∈ thetaFunctionField hM ρ) :
    ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := by
  unfold thetaFunctionField at hk
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact exists_frac_rep_div ρ _ _
  | algebraMap x =>
    refine ⟨(C x, 1), by simp, ?_⟩
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ρ.commutes]
  | add x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * Q' + P' * Q, Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_add, map_mul]
    rw [div_add_div _ _ hQ hQ']
    ring
  | inv x hx ih =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ih
    rw [inv_div]
    exact exists_frac_rep_div ρ _ _
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨P, Q⟩, hQ, rfl⟩ := ihx
    obtain ⟨⟨P', Q'⟩, hQ', rfl⟩ := ihy
    dsimp only at hQ hQ' ⊢
    refine ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ', ?_⟩
    simp only [map_mul]
    rw [div_mul_div_comm]

private def projectCoeffs {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K)
    (f : MvPolynomial ι E) : MvPolynomial ι K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange π π.map_zero (AddMonoidAlgebra.coeff f))

private lemma projectCoeffs_coeff {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (projectCoeffs π f).coeff m = π (f.coeff m) :=
  Finsupp.mapRange_apply (hf := π.map_zero) ..

private def projectCoeffsAddHom {K E ι : Type} [Field K] [Field E] [Algebra K E] (π : E →ₗ[K] K) :
    MvPolynomial ι E →+ MvPolynomial ι K where
  toFun := projectCoeffs π
  map_zero' := by ext m; simp [projectCoeffs_coeff]
  map_add' f f' := by ext m; simp [projectCoeffs_coeff]

private lemma projectCoeffsAddHom_coeff {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (m : ι →₀ ℕ) :
    (projectCoeffsAddHom π f).coeff m = π (f.coeff m) :=
  projectCoeffs_coeff π f m

private lemma projectCoeffsAddHom_mul_X {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (n : ι) :
    projectCoeffsAddHom π (f * X n) = projectCoeffsAddHom π f * X n := by
  classical
  ext m
  rw [projectCoeffsAddHom_coeff, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs <;> simp [projectCoeffsAddHom_coeff]

private lemma projectCoeffsAddHom_mul_map {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (f : MvPolynomial ι E) (p : MvPolynomial ι K) :
    projectCoeffsAddHom π (f * MvPolynomial.map (algebraMap K E) p) = projectCoeffsAddHom π f * p := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [map_C, mul_comm f, mul_comm _ (C a)]
    ext m
    rw [projectCoeffsAddHom_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      projectCoeffsAddHom_coeff, ← Algebra.smul_def, map_smul, smul_eq_mul]
  | add p q hp hq =>
    rw [(MvPolynomial.map (algebraMap K E)).map_add, mul_add, (projectCoeffsAddHom π).map_add, hp, hq,
      mul_add]
  | mul_X p n hp =>
    rw [show f * MvPolynomial.map (algebraMap K E) (p * X n) =
      (f * X n) * MvPolynomial.map (algebraMap K E) p by simp; ring, hp, projectCoeffsAddHom_mul_X]
    ring

private lemma projectCoeffsAddHom_C_mul_map {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (a : E) (p : MvPolynomial ι K) :
    projectCoeffsAddHom π (C a * MvPolynomial.map (algebraMap K E) p) = C (π a) * p := by
  classical
  rw [projectCoeffsAddHom_mul_map]
  congr 1
  ext m
  rw [projectCoeffsAddHom_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

private lemma projectCoeffsAddHom_mem_of_mem_map {K E ι : Type} [Field K] [Field E] [Algebra K E]
    (π : E →ₗ[K] K) (P : Ideal (MvPolynomial ι K)) {G : MvPolynomial ι E}
    (hG : G ∈ P.map (MvPolynomial.map (algebraMap K E))) : projectCoeffsAddHom π G ∈ P := by
  have key : ∀ f, projectCoeffsAddHom π (f * G) ∈ P := by
    have hG' : G ∈ Ideal.span (MvPolynomial.map (algebraMap K E) '' (P : Set _)) := hG
    clear hG
    induction hG' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro f
      rw [projectCoeffsAddHom_mul_map]
      exact P.mul_mem_left _ hp
    | zero => intro f; simp
    | add x y _ _ hx hy =>
      intro f
      rw [mul_add, map_add]
      exact P.add_mem (hx f) (hy f)
    | smul a x _ hx =>
      intro f
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key 1

private lemma map_thetaRelationIdeal_eq (hVanishing13 : ThetaRelationIdealPrime)
    (hConjVanishing : ThetaQuotientTranscendenceDegree) (hMapIdeal4 : PrimalityIndependentOfEmbedding) (hTrace7 : PrimeEqualityByDimension)
    {g M : ℕ} (hg : 1 ≤ g) (hM2 : 2 ≤ M) (hMemTau : 2 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) {L : Type} [Field L] [NumberField L] (i : L →+* ℂ)
    (hIdeal10 : thetaIdealDefinedOver L i τ M) (s : L →+* ℂ) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : sourceSiegel τ') (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (hε : ∀ c, ‖ε c‖ = 1)
    (hRelIdealEq : thetaRelationIdeal2 L s τ' M σ ε = thetaRelationIdeal L i τ M) :
    Ideal.map (MvPolynomial.map s) (thetaRelationIdeal L i τ M) =
      thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ' M σ ε := by
  have hIdealEq : thetaRelationIdeal ℂ (RingHom.id ℂ) τ M =
      thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) 1 := by
    simp [thetaRelationIdeal, thetaRelationIdeal2]
  have hMapIdeal2 : Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i τ M) =
      thetaRelationIdeal ℂ (RingHom.id ℂ) τ M := hIdeal10
  have hε0 : ∀ c, ε c ≠ 0 := fun c h => by simpa [h] using hε c
  have hPi : (Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i τ M)).IsPrime := by
    rw [hMapIdeal2, hIdealEq]
    exact hVanishing13 g M τ _ _ hτ
  have hPs := hMapIdeal4 L _ (thetaRelationIdeal L i τ M) i s hPi
  have hle : Ideal.map (MvPolynomial.map s) (thetaRelationIdeal L i τ M) ≤
      thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ' M σ ε := by
    rw [Ideal.map_le_iff_le_comap, ← hRelIdealEq]
    intro p hp
    rw [Ideal.mem_comap, mem_thetaRelationIdeal_iff3]
    rw [mem_thetaRelationIdeal_iff3] at hp
    intro z
    simpa [evalThetaPolynomial, eval₂_map] using hp z
  obtain ⟨φ, hφ⟩ := exists_complex_aut_comp_eq L i s
  have hcomp : (MvPolynomial.map (φ : ℂ →+* ℂ)).comp (MvPolynomial.map i) =
      (MvPolynomial.map s : MvPolynomial (ThetaCharacteristic g M) L →+*
        MvPolynomial (ThetaCharacteristic g M) ℂ) := by
    have hCompEq : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, MvPolynomial.map_map, hCompEq]
  have hMapIdealEq : Ideal.map (MvPolynomial.map s) (thetaRelationIdeal L i τ M) =
      (Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i τ M)).map
        (MvPolynomial.map (φ : ℂ →+* ℂ)) := by
    rw [Ideal.map_map, hcomp]
  have hQuotientVec : ∀ v : Fin (g + 1 + 1) → MvPolynomial (ThetaCharacteristic g M) ℂ ⧸
      Ideal.map (MvPolynomial.map s) (thetaRelationIdeal L i τ M), ¬ AlgebraicIndependent ℂ v := by
    rw [hMapIdealEq]
    apply not_algIndep_quotient_map_equiv
    rw [hMapIdeal2, hIdealEq]
    exact (hConjVanishing g M τ _ _ hg hM2 hMemTau hτ fun _ => one_ne_zero).2
  exact hTrace7 _ _ _ (g + 1) hPs (hVanishing13 g M τ' σ ε hτ') hle
    (hConjVanishing g M τ' σ ε hg hM2 hMemTau hτ' hε0).1 hQuotientVec

theorem conjugate_theta_ideal_transfer : AnalyticDescentReduction := by
  intro hAn hAnalyticAux hVanishing13 hConjVanishing hMapIdeal4 hTrace7 g M hM hg hM2 hMemTau τ hτ L _ _ i y _ hIdeal10 F _ _ ρ hcone
    s τ' σ ε hτ' hε hIdealEq12 n r c hc hae
  classical
  have hKerEq4 : RingHom.ker ρ = thetaRelationIdeal L i τ M := hcone
  have hRelIdealEq : thetaRelationIdeal2 L s τ' M σ ε = thetaRelationIdeal L i τ M := hIdealEq12.symm.trans hKerEq4
  have hMain15 := map_thetaRelationIdeal_eq hVanishing13 hConjVanishing hMapIdeal4 hTrace7 hg hM2 hMemTau hτ i hIdeal10 s hτ' σ ε hε hRelIdealEq
  have hrep : ∀ j, ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ((r j : thetaFunctionField hM ρ) : F) = ρ PQ.1 / ρ PQ.2 :=
    fun j => exists_div_of_mem_generated_field hM ρ _ (r j).2
  obtain ⟨PQ, hPQ, hDenomSpec, hFractionSpec⟩ : ∃ PQ : Fin n → MvPolynomial (ThetaCharacteristic g M) L ×
      MvPolynomial (ThetaCharacteristic g M) L, (∀ j, ρ (PQ j).2 ≠ 0) ∧
      (∀ j, ((r j : thetaFunctionField hM ρ) : F) = ρ (PQ j).1 / ρ (PQ j).2) ∧
      ∀ j z, evalFieldElement s τ' σ ε ρ ((r j : thetaFunctionField hM ρ) : F) z =
        evalThetaPolynomial s τ' σ ε (PQ j).1 z / evalThetaPolynomial s τ' σ ε (PQ j).2 z :=
    ⟨fun j => (hrep j).choose, fun j => (hrep j).choose_spec.1, fun j => (hrep j).choose_spec.2,
      fun j z => by rw [evalFieldElement, dif_pos (hrep j)]⟩
  have hEvalMul : ∀ p q z, evalThetaPolynomial s τ' σ ε (p * q) z =
      evalThetaPolynomial s τ' σ ε p z * evalThetaPolynomial s τ' σ ε q z := fun p q z => by
    simp [evalThetaPolynomial]
  have hEvalProd : ∀ (S : Finset (Fin n)) (f : Fin n → MvPolynomial (ThetaCharacteristic g M) L) z,
      evalThetaPolynomial s τ' σ ε (∏ j ∈ S, f j) z = ∏ j ∈ S, evalThetaPolynomial s τ' σ ε (f j) z :=
    fun S f z => map_prod (eval₂Hom s fun c => ε c * thetaSeries M τ' z (σ c)) f S
  obtain ⟨Q, hQEq⟩ : ∃ Q, Q = ∏ j, (PQ j).2 := ⟨_, rfl⟩
  obtain ⟨A, hAEq⟩ : ∃ A : Fin n → MvPolynomial (ThetaCharacteristic g M) L,
      A = fun j => (PQ j).1 * ∏ k ∈ Finset.univ.erase j, (PQ k).2 := ⟨_, rfl⟩
  have hRhoQNeZero : ρ Q ≠ 0 := by
    rw [hQEq, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hPQ j
  have hQNotMem : Q ∉ thetaRelationIdeal2 L s τ' M σ ε := by
    rw [← hIdealEq12, RingHom.mem_ker]
    exact hRhoQNeZero
  have hQz : ∃ z, evalThetaPolynomial s τ' σ ε Q z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQNotMem ((mem_thetaRelationIdeal_iff3 s τ' σ ε Q).mpr hcon)
  have hNonVanish : ∀ᵐ z, evalThetaPolynomial s τ' σ ε Q z ≠ 0 := by
    have h0 := hAnalyticAux g _ (analyticOnNhd_evalThetaPolynomial hAn s hτ' σ ε Q) hQz
    rw [ae_iff]
    simpa using h0
  obtain ⟨G, hGEq⟩ : ∃ G : MvPolynomial (ThetaCharacteristic g M) ℂ,
      G = ∑ j, C (c j) * MvPolynomial.map s (A j) := ⟨_, rfl⟩
  have hG : ∀ z, evalThetaPolynomial (RingHom.id ℂ) τ' σ ε G z =
      ∑ j, c j * evalThetaPolynomial s τ' σ ε (A j) z := by
    intro z
    simp [hGEq, evalThetaPolynomial, eval₂_map]
  have hEvalGAeZero : ∀ᵐ z, evalThetaPolynomial (RingHom.id ℂ) τ' σ ε G z = 0 := by
    filter_upwards [hNonVanish, hae] with z hMemZ4 hz2
    have hEvalDenomNeZero : ∀ j, evalThetaPolynomial s τ' σ ε (PQ j).2 z ≠ 0 := by
      intro j hj
      apply hMemZ4
      rw [hQEq, hEvalProd]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    have hScaledEvalEq : ∀ j, c j * evalThetaPolynomial s τ' σ ε (A j) z =
        evalThetaPolynomial s τ' σ ε Q z *
          (c j * evalFieldElement s τ' σ ε ρ ((r j : thetaFunctionField hM ρ) : F) z) := by
      intro j
      simp only [hFractionSpec, hAEq, hQEq, hEvalMul, hEvalProd]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => evalThetaPolynomial s τ' σ ε (PQ k).2 z)
        (Finset.mem_univ j)]
      field_simp [hEvalDenomNeZero j]
    rw [hG, Finset.sum_congr rfl fun j _ => hScaledEvalEq j, ← Finset.mul_sum, hz2, mul_zero]
  have hEvalGZero : ∀ z, evalThetaPolynomial (RingHom.id ℂ) τ' σ ε G z = 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := hAnalyticAux g _ (analyticOnNhd_evalThetaPolynomial hAn (RingHom.id ℂ) hτ' σ ε G) hcon
    have hN : ∀ᵐ z, evalThetaPolynomial (RingHom.id ℂ) τ' σ ε G z ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    obtain ⟨z, hMemZ4, hz2⟩ := (hEvalGAeZero.and hN).exists
    exact hz2 hMemZ4
  have hGMemMap : G ∈ Ideal.map (MvPolynomial.map s) (thetaRelationIdeal L i τ M) := by
    rw [hMain15]
    exact (mem_thetaRelationIdeal_iff3 _ τ' σ ε G).mpr hEvalGZero
  obtain ⟨j₀, hCoeffNeZero⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc (funext hcon)
  let : Algebra L ℂ := s.toAlgebra
  obtain ⟨π, hπ⟩ : ∃ π : ℂ →ₗ[L] L, π (c j₀) ≠ 0 := by
    let b := Module.Basis.ofVectorSpace L ℂ
    have hb : b.repr (c j₀) ≠ 0 := (LinearEquiv.map_ne_zero_iff b.repr).mpr hCoeffNeZero
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hb
    exact ⟨b.coord k, by simpa using hk⟩
  have hQuotientImage := projectCoeffsAddHom_mem_of_mem_map π (thetaRelationIdeal L i τ M) (G := G) hGMemMap
  have hPiExpand : projectCoeffsAddHom π G = ∑ j, C (π (c j)) * A j := by
    rw [hGEq, map_sum]
    exact Finset.sum_congr rfl fun j _ => projectCoeffsAddHom_C_mul_map π (c j) (A j)
  rw [hPiExpand, ← hKerEq4, RingHom.mem_ker, map_sum] at hQuotientImage
  have hRhoAEq : ∀ j, ρ (A j) = ((r j : thetaFunctionField hM ρ) : F) * ρ Q := by
    intro j
    simp only [hAEq, hQEq, map_mul, map_prod]
    rw [hDenomSpec j, ← Finset.mul_prod_erase Finset.univ (fun k => ρ (PQ k).2) (Finset.mem_univ j)]
    field_simp [hPQ j]
  have hF : ∑ j, algebraMap L F (π (c j)) * ((r j : thetaFunctionField hM ρ) : F) = 0 := by
    have h1 : ρ Q * ∑ j, algebraMap L F (π (c j)) * ((r j : thetaFunctionField hM ρ) : F) = 0 := by
      rw [Finset.mul_sum, ← hQuotientImage]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hRhoAEq, ← MvPolynomial.algebraMap_eq, ρ.commutes]
      ring
    exact (mul_eq_zero.mp h1).resolve_left hRhoQNeZero
  refine ⟨fun j => algebraMap L (thetaFunctionField hM ρ) (π (c j)),
    fun j => isAlgebraic_algebraMap _, ?_, ?_⟩
  · intro h
    exact hπ ((map_eq_zero_iff _ (algebraMap L (thetaFunctionField hM ρ)).injective).mp
      (congrFun h j₀))
  · apply Subtype.ext
    simpa using hF

end ArithmeticCore.AbelianHeights2
