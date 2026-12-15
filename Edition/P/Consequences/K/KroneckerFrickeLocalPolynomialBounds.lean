/- Reading edition
Uses Kronecker–Fricke hypotheses and compatible torsion and period data for two curves to
obtain polynomial relations with quantitative local bounds on coefficients evaluated at
modular j.
-/

module
public import P.Consequences.F.FrickeValuesFromScaledPeriodLatticesPart2
public import P.Consequences.F.FrickeDifferenceUnitDuplicate
public import P.Consequences.F.FrickeValueDifferenceUnitPart2
public import P.Consequences.E.EllipticOrbitsAndStabilizerSeparationPart2
public import P.Consequences.F.FrickeProductsAndLocalVanishing
public import P.Consequences.V.VectorMovedBeyondSignPart2
public import P.Consequences.T.TransportedPrimeValuationPart2
public import P.Consequences.J.JFunctionMatchesCurveInvariantPart3
public import P.Consequences.S.ScaledFrickeValueIntegralityPart2
public import P.Consequences.O.OrbitPolynomialCardinalityBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

open Classical in
theorem exists_auxiliary_polynomial_small_near (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsCompatiblePeriodPair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (hlGe : 5 ≤ l) (hlSmall : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (hCardLt : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = rootOfUnity p)
    (hFixedMatrix : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → IsMobiusTransform A τ₀ τ₀ →
      (∃ x : M, ιM x = modularJ τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = frickeScale k p * frickeFunction k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : jInv2 (W s) = 0 ∨ jInv2 (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (hTauEq13 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (hCompatSelf : IsMobiusTransform A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (hJValue : ιM j₀ = modularJ (τ₀ g))
    (hFrickeLift2 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = frickeScale k p * frickeFunction k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (algebraicFrickeValue k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (hCompat91 : IsMobiusTransform X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (hSetProp : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → IsSmallModularWitness ψ ((k : ℤ) • X₀))
    (hjUnit : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1) :
    ∃ (Q : Polynomial (Polynomial M)) (unitElem2 : M), Q.Monic ∧
      (∀ i k, w'.valuation M ((Q.coeff i).coeff k) ≤ 1) ∧ w'.valuation M unitElem2 = 1 ∧
      (Q.map (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv2 (W g)))))).eval
        (algebraMap L M ρ * unitElem2) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (ε : ℝ), ε < δ → dist z (τ₀ g) ≤ ε →
        ‖((Q.coeff i).map ιM).eval (modularJ z)‖ ≤ C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  have hSevenLeP : 7 ≤ p := by omega
  have hSixMul := six_mul_prime_not_mem_ideal (Fact.out : p.Prime) hl hlGe hlSmall q hq w hw w' hw'
  obtain ⟨⟨hZetaMem, hprim⟩, A, hZetaMemA, hMemOfVal, hMemA⟩ := exists_integral_subring_valuation ιM w' p hζ
  obtain ⟨H, hHSpec, hH⟩ := exists_compatible_matrix_family ψ hCompat91 K₀ hSetProp
  set μ₀ := N * K₀ with hμ₀
  set red : SL(2, ℤ) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) with hReduction35
  have hRedCoe : ∀ γ : SL(2, ℤ),
      ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have hMulVecNe : ∀ (h : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → h.1.mulVec v ≠ 0 := by
    intro h v hWitness e
    apply hWitness
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel h,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  have hgs : ∀ i : Fin 2, i ≠ s → i = g := by
    intro i hi
    have h1 : i.val ≠ s.val := fun e => hi (Fin.ext e)
    have h2 : s.val ≠ g.val := fun e => hsg (Fin.ext e)
    have := i.isLt
    have := s.isLt
    have := g.isLt
    exact Fin.ext (by omega)
  have hModularJEq : ∀ i, modularJ (τ i) = ιM (algebraMap L M (algebraMap K L (jInv2 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, hLatticeRel, -⟩ := hτ i
    rw [jFunction_eq_jInvariant_of_ratio hT.latticeJ _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) hLatticeRel,
      ← RingHom.comp_apply ιM, hCardLt, jInv2, jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  obtain ⟨c, hc, hjc⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ jInv2 (W s) = c := by
    rcases hjs with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1728, Or.inr rfl, by rw [h]; norm_num⟩
  have hJTauS : modularJ (τ s) = c := by rw [hModularJEq, hjc, map_natCast, map_natCast, map_natCast]
  obtain ⟨g₀, hg₀⟩ := exists_smul_reference_of_special_j hT.jSurjective hc hJTauS
  set k' := ellipticFrickeIndex c with hk'
  set nonStabSet : Finset SL(2, ZMod p) :=
    Finset.univ.filter fun h => ∀ U : SL(2, ℤ), U • τ s = τ s → red U ≠ h with hSumAux4
  have hNonStabVec : ∀ h ∈ nonStabSet, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • τ s = τ s →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro h hh
    rw [hSumAux4, Finset.mem_filter] at hh
    rw [hg₀]
    exact exists_vector_separating_stabilizer hSevenLeP c g₀ h fun U hU e =>
      hh.2 U (by rw [hg₀]; exact hU) (Subtype.ext e)
  set nontrivialSet : Finset SL(2, ZMod p) := Finset.univ.filter fun h => h ≠ 1 ∧ h ≠ -1 with hSAux6
  have hNontrivVec : ∀ h ∈ nontrivialSet, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (h⁻¹).1.mulVec a ≠ a ∧
      (h⁻¹).1.mulVec a ≠ -a := by
    intro h hh
    rw [hSAux6, Finset.mem_filter] at hh
    refine exists_vector_moved_up_to_sign h⁻¹ (inv_ne_one.2 hh.2.1) fun e => hh.2.2 ?_
    rw [← inv_inv h, e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! as hBasic8 using hNonStabVec
  choose! actVec hProps12 using hNontrivVec
  obtain ⟨frickeVals, hFrickeVals⟩ : ∃ coordFn : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (coordFn v) = frickeScale 0 p * frickeFunction 0 p v (τ₀ g) := by
    choose! f hf using (hFixedMatrix (τ₀ g) A₀ hA₀ hCompatSelf).2 0
    exact ⟨f, hf⟩
  set sVals : (Fin 2 → ZMod p) → M := fun v => algebraMap L M (algebraicFrickeValue k' p (W s) (e s v)) with hValuesDef
  have hSValsMap : ∀ v, v ≠ 0 → ιM (sVals v) = frickeScale k' p * frickeFunction k' p v (τ s) := by
    intro v hWitness
    change (ιM.comp (algebraMap L M)) _ = _
    rw [hCardLt]
    exact map_algebraicFrickeValue ι p (W s) (e s) (he s) (τ s) (hτ s) (hΔ s) k' v hWitness
  set weightIdx : Fin 2 → Fin 3 := fun i => if i = s then k' else 0 with hKLe
  set subgroupSets : Fin 2 → Finset SL(2, ZMod p) := fun i => if i = s then nonStabSet else nontrivialSet with hSBasic
  set vectorChoice : Fin 2 → SL(2, ZMod p) → Fin 2 → ZMod p := fun i => if i = s then as else actVec with haLe
  set fieldVals : Fin 2 → SL(2, ZMod p) → M := fun i h =>
    if i = s then sVals ((h⁻¹).1.mulVec (as h)) else frickeVals ((h⁻¹).1.mulVec (actVec h)) with hcM
  have hVecNe : ∀ i, ∀ h ∈ subgroupSets i, vectorChoice i h ≠ 0 ∧ (h⁻¹).1.mulVec (vectorChoice i h) ≠ 0 ∧
      ιM (fieldVals i h) = frickeScale (weightIdx i) p * frickeFunction (weightIdx i) p ((h⁻¹).1.mulVec (vectorChoice i h)) (τ₀ i) ∧
      w'.valuation M (fieldVals i h) ≤ 1 := by
    intro i h hh
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [hSBasic, haLe, hcM, hKLe, ite_true] at hh ⊢
      have ha0 := (hBasic8 h hh).1
      have hMapInv6 := hMulVecNe h⁻¹ _ ha0
      have hC : IsIntegral ℤ (ιM.toIntAlgHom (sVals ((h⁻¹).1.mulVec (as h)))) := by
        rw [RingHom.toIntAlgHom_apply, hSValsMap _ hMapInv6]
        refine scaled_fricke_integral_of_j_integral hT k' p ?_ hMapInv6
        rw [hJTauS]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (c : ℤ))
      refine ⟨ha0, hMapInv6, by rw [hSValsMap _ hMapInv6, hTauEq13], ?_⟩
      exact w'.valuation_le_one (K := M) (⟨_, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
    · rw [hgs i hi] at hh ⊢
      simp only [hSBasic, haLe, hcM, hKLe, hsg.symm, ite_false] at hh ⊢
      have ha0 := (hProps12 h hh).1
      have hMapInv6 := hMulVecNe h⁻¹ _ ha0
      exact ⟨ha0, hMapInv6, hFrickeVals _ hMapInv6, scaled_fricke_valuation_le_one hT ιM p w' hl (τ₀ g) A₀ hA₀ hCompatSelf 0
        _ hMapInv6 _ (hFrickeVals _ hMapInv6)⟩
  have hCongInv : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → red γ ∈ subgroupSets i := by
    intro i γ hγ
    by_cases hi : i = s
    · rw [hi, hTauEq13] at hγ
      rw [hi]
      simp only [hSBasic, ite_true]
      rw [hSumAux4, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun U hU hRed => hγ (γ * U⁻¹) ?_ ?_⟩
      · rw [← hRedCoe, map_mul, map_inv, hRed, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      · rw [mul_smul, inv_smul_eq_iff.2 hU.symm]
    · rw [hgs i hi] at hγ ⊢
      simp only [hSBasic, hsg.symm, ite_false]
      rw [hSAux6, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => hγ γ ?_ rfl, fun e => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← hRedCoe, e]
        rfl
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ (fun a => Int.cast_neg a), ← hRedCoe,
          e, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_neg]
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ h ∈ subgroupSets i,
    ((frickeScale (weightIdx i) p : ℂ) * frickeFunction (weightIdx i) p (vectorChoice i h) z - ιM (fieldVals i h)) ^ μ₀ with hT'
  have hTInvariant : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [← hRedCoe, map_inv, show red γ = 1 from Subtype.ext hγ, inv_one,
        Matrix.SpecialLinearGroup.coe_one]
    have e := fricke_product_transform hT.frickeInvariant (weightIdx i) p (subgroupSets i) (vectorChoice i) (fun h => ιM (fieldVals i h)) μ₀ γ z
    simp only [h1, Matrix.one_mulVec] at e
    exact e
  have hSlashExpansion : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), HasShiftedQExpansion p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ ιM.fieldRange, transportedValuation ιM w' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := prod_scaledFricke_sub_pow_hasQExpansion2 hT.frickeExpansion (weightIdx i) A hZetaMemA
      (subgroupSets i) (fun h => (red γ⁻¹).1.mulVec (vectorChoice i h)) (fun h hh => hMulVecNe _ _ (hVecNe i h hh).1)
      (fun h => ιM (fieldVals i h)) (fun h hh => hMemOfVal _ (hVecNe i h hh).2.2.2) μ₀
    refine ⟨B, φ, ?_, fun k => hMemA _ (hφ k)⟩
    convert hE using 2 with z
    exact fricke_product_transform hT.frickeInvariant (weightIdx i) p (subgroupSets i) (vectorChoice i) (fun h => ιM (fieldVals i h)) μ₀ γ z
  have hCongInv2 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (γ • τ₀ i) ≤ ε → ‖T i z‖ ≤ C * ε ^ (N * H.card) := by
    intro i γ hγ
    have hh := hCongInv i γ hγ
    obtain ⟨-, -, hMulVecProp, -⟩ := hVecNe i _ hh
    have hTransform := hT.frickeInvariant (weightIdx i) p γ (((red γ)⁻¹).1.mulVec (vectorChoice i (red γ))) (τ₀ i)
    rw [← hRedCoe, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hTransform
    rw [hHSpec]
    exact fricke_product_local_norm_bound hT.frickeExpansion (weightIdx i) (subgroupSets i) (vectorChoice i)
      (fun h hh' => (hVecNe i h hh').1) (fun h => ιM (fieldVals i h)) μ₀ hh (γ • τ₀ i) (by rw [hMulVecProp, hTransform])
  obtain ⟨Q₂, hQ, hIntegral, hQBound, hIsRoot⟩ := exists_approx_polynomial_relation hT.twoVariableExpansion hprim hR ψ hψ
    ιM.fieldRange ιM.mem_fieldRange_self (transportedValuation ιM w') (transportedValuation_extends ιM w') H hH
    (hTInvariant 0) (hTInvariant 1) (hSlashExpansion 0) (hSlashExpansion 1) (hCongInv2 0) (hCongInv2 1)
  set tt : Fin 2 → M := fun i => ∏ h ∈ subgroupSets i,
    (algebraMap L M (algebraicFrickeValue (weightIdx i) p (W i) (e i (vectorChoice i h))) - fieldVals i h) ^ μ₀ with hTMul
  have hTtMap : ∀ i, ιM (tt i) = T i (τ i) := by
    intro i
    simp only [hTMul, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [← RingHom.comp_apply ιM, hCardLt,
      map_algebraicFrickeValue ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) (weightIdx i) (vectorChoice i h) (hVecNe i h hh).1]
  have htu : ∀ i, w'.valuation M (tt i) = 1 := by
    intro i
    simp only [hTMul, map_prod, map_pow]
    refine Finset.prod_eq_one fun h hh => ?_
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [hSBasic, haLe, hcM, hKLe, ite_true] at hh ⊢
      obtain ⟨ha0, hab⟩ := hBasic8 h hh
      rw [valuation_fricke_difference_eq_one hT ιM p hSevenLeP w' hSixMul c g₀ sVals
        (fun v hWitness => by rw [hSValsMap v hWitness, hg₀]) (as h) _ ha0 (hMulVecNe h⁻¹ _ ha0)
        (fun U hU e => hab U (by rw [hg₀]; exact hU) e), one_pow]
    · rw [hgs i hi] at hh ⊢
      simp only [hSBasic, haLe, hcM, hKLe, hsg.symm, ite_false] at hh ⊢
      obtain ⟨ha0, hNeVec, hne'⟩ := hProps12 h hh
      obtain ⟨x, hx, hxv⟩ := hFrickeLift2 0 (actVec h) ha0
      have hxe : x = frickeVals (actVec h) := ιM.injective (by rw [hx, hFrickeVals _ ha0])
      have hsep := valuation_fricke_sub_eq_one hT ιM p hSevenLeP w' hSixMul (τ₀ g) j₀ hJValue hjUnit.1 hjUnit.2 frickeVals hFrickeVals
        (actVec h) _ ha0 (hMulVecNe h⁻¹ _ ha0) (Ne.symm hNeVec) (fun e => hne' (neg_eq_iff_eq_neg.2 e).symm)
      rw [hxe] at hxv
      have hd : algebraMap L M (algebraicFrickeValue 0 p (W g) (e g (actVec h))) - frickeVals ((h⁻¹).1.mulVec (actVec h)) =
          (frickeVals (actVec h) - frickeVals ((h⁻¹).1.mulVec (actVec h))) -
            (frickeVals (actVec h) - algebraMap L M (algebraicFrickeValue 0 p (W g) (e g (actVec h)))) := by
        ring
      rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv),
        hsep, one_pow]
  set rangeEquiv := ιM.rangeRestrictFieldEquiv with heR
  have hRangeSymm : ∀ k : ιM.fieldRange, ιM (rangeEquiv.symm k) = k := fun k =>
    congrArg Subtype.val (rangeEquiv.apply_symm_apply k)
  set jValS : M := algebraMap L M (algebraMap K L (jInv2 (W s))) with hEvalConst2
  have hValLeOne : w'.valuation M jValS ≤ 1 := by
    have h := w'.valuation_le_one (K := M) (c : 𝓞 M)
    rw [hEvalConst2, hjc, map_natCast, map_natCast]
    simpa using h
  set X' : Fin 2 → Polynomial M := fun i => if i = s then Polynomial.C jValS else Polynomial.X with hX'
  set σ' : MvPolynomial (Fin 2) ιM.fieldRange →+* Polynomial M :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (rangeEquiv.symm : ιM.fieldRange →+* M)) X' with hσ'
  have hDegMap : (Q₂.map σ').natDegree = Q₂.natDegree := hQ.natDegree_map σ'
  refine ⟨Q₂.map σ', tt 0 * tt 1, hQ.map σ', fun i k => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  ·
    set O := (w'.valuation M).integer
    have hLifts : ∀ j, X' j ∈ Polynomial.lifts O.subtype := by
      intro j
      by_cases hj : j = s
      · simp only [hX', hj, ite_true]
        exact Polynomial.C_mem_lifts O.subtype ⟨jValS, hValLeOne⟩
      · simp only [hX', hj, ite_false]
        exact Polynomial.X_mem_lifts O.subtype
    have hmem : σ' (Q₂.coeff i) ∈ Polynomial.lifts O.subtype := by
      rw [(Q₂.coeff i).as_sum, map_sum]
      refine Subsemiring.sum_mem _ fun e _ => ?_
      rw [hσ', MvPolynomial.eval₂Hom_monomial]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.prod_mem _ fun j _ => Subsemiring.pow_mem _ (hLifts j) _)
      have hWitness : w'.valuation M (rangeEquiv.symm ((Q₂.coeff i).coeff e)) ≤ 1 :=
        (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (hIntegral i e)
      exact Polynomial.C_mem_lifts O.subtype ⟨_, hWitness⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem k
    rw [Polynomial.coeff_map, ← hy]
    exact y.2
  ·
    have h₁ : ∀ i, modularJ (τ i) ∈ ιM.fieldRange := fun i => by
      rw [hModularJEq i]
      exact ιM.mem_fieldRange_self _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ ιM.fieldRange := by
      rw [← hTtMap 0, ← hTtMap 1, ← hρ, ← hCardLt, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact ιM.mem_fieldRange_self _
    have hyv : algebraMap L M ρ * (tt 0 * tt 1) = (rangeEquiv.symm : ιM.fieldRange →+* M) ⟨_, hy⟩ := by
      apply ιM.injective
      rw [RingEquiv.coe_toRingHom, hRangeSymm]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, hTtMap 0, hTtMap 1, ← RingHom.comp_apply ιM, hCardLt, hρ, mul_assoc]
    set Φ : MvPolynomial (Fin 2) ιM.fieldRange →+* M := MvPolynomial.eval₂Hom
      (rangeEquiv.symm : ιM.fieldRange →+* M) fun i => algebraMap L M (algebraMap K L (jInv2 (W i))) with hΦ
    have hEvalComp : (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv2 (W g))))).comp σ' = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hΦ]) fun j => ?_
      by_cases hj : j = s
      · rw [hj]
        simp [hσ', hΦ, hX', hEvalConst2]
      · rw [hgs j hj]
        simp [hσ', hΦ, hX', hsg.symm]
    have hSymmComp : (rangeEquiv.symm : ιM.fieldRange →+* M).comp (MvPolynomial.eval ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩]) = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hΦ]) fun j => ?_
      apply ιM.injective
      fin_cases j <;> simp [hΦ, hRangeSymm, hModularJEq]
    rw [Polynomial.map_map, hEvalComp, ← hSymmComp, ← Polynomial.map_map, Polynomial.eval_map, hyv,
      Polynomial.eval₂_at_apply, hIsRoot (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  ·
    obtain ⟨C, r₀, hr₀, hEstimate⟩ := hQBound i
    refine ⟨C, r₀, hr₀, fun z ε hε hz => ?_⟩
    have hε0 : 0 ≤ ε := dist_nonneg.trans hz
    set tauPair : Fin 2 → ℍ := fun j => if j = s then τ₀ s else z with hzAux
    have hd : ∀ j, dist (tauPair j) (τ₀ j) ≤ ε := by
      intro j
      by_cases hj : j = s
      · simp only [hzAux, hj, ite_true, dist_self]
        exact hε0
      · simp only [hzAux, hj, ite_false]
        rw [hgs j hj]
        exact hz
    have hVecApply : ∀ j, (![modularJ (tauPair 0), modularJ (tauPair 1)] : Fin 2 → ℂ) j = modularJ (tauPair j) := by
      intro j
      fin_cases j <;> rfl
    have hhom : (Polynomial.evalRingHom (modularJ z)).comp ((Polynomial.mapRingHom ιM).comp σ') =
        (MvPolynomial.eval ![modularJ (tauPair 0), modularJ (tauPair 1)]).comp (MvPolynomial.map ιM.fieldRange.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hRangeSymm]) fun j => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, hVecApply]
      by_cases hj : j = s
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_true, hzAux, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, hEvalConst2, ← hModularJEq, hTauEq13]
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_false, hzAux, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have hCoeffEval : (((Q₂.map σ').coeff i).map ιM).eval (modularJ z) =
        MvPolynomial.eval ![modularJ (tauPair 0), modularJ (tauPair 1)] (MvPolynomial.map ιM.fieldRange.subtype (Q₂.coeff i)) := by
      rw [Polynomial.coeff_map]
      exact congrArg (fun φ => φ (Q₂.coeff i)) hhom
    rw [hCoeffEval, hDegMap]
    have h := hEstimate (tauPair 0) (tauPair 1) ε hε (hd 0) (hd 1)
    rwa [hHSpec] at h

end ArithmeticResults
