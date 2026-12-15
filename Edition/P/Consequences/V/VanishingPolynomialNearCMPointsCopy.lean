/- Reading edition
Duplicate excerpt of the vanishing polynomial construction near paired points, using
transported valuations, primality facts and evaluation compatibility under ring
isomorphisms.
-/

module
public import P.Consequences.F.FrickeValuesFromScaledPeriodLatticesPart2
public import P.Consequences.F.FrickeDifferenceUnitDuplicate
public import P.Consequences.S.ScaledFrickeValueIntegralityPart2
public import P.Consequences.J.JFunctionMatchesCurveInvariantPart3
public import P.Consequences.V.VectorMovedBeyondSignPart2
public import P.Consequences.U.UpperHalfPlanePointwiseLipschitzPart2
public import P.Consequences.S.ShiftedExpansionsOfFrickeZeroProducts
public import P.Consequences.F.FinitePlaceValuationToNNRealPart3
public import P.Consequences.O.OrbitPolynomialCardinalityBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private lemma six_mul_prime_not_mem_prime_above {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (hlGe : 5 ≤ l) (hlSmall : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with hDvd54 | hpd
    · have := Nat.le_of_dvd (by norm_num) hDvd54
      interval_cases l
      · norm_num at hDvd54
      · norm_num at hl
    · exact hlSmall ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

private noncomputable def fieldRangeValuation {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma transportedValuation_apply_eq {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (k : ιM.fieldRange) :
    fieldRangeValuation ιM w' k = WithZeroMulInt.toNNReal (e := 2) two_ne_zero
      (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm k)) := rfl

private lemma rangeRestrict_symm_apply_self {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma root_of_unity_is_primitive (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (rootOfUnity p) p := by
  have hPowEq39 : ∀ l : ℕ, rootOfUnity p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hPowEq39, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hPowEq39, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma ring_equiv_eval_map_mv_polynomial {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S)
    (Q : Polynomial (MvPolynomial (Fin 2) R)) (x : Fin 2 → R) (y : R) :
    f ((Q.map (MvPolynomial.eval x)).eval y) =
      ((Q.map (MvPolynomial.map (f : R →+* S))).map (MvPolynomial.eval (f ∘ x))).eval (f y) := by
  have h : (MvPolynomial.eval (f ∘ x)).comp (MvPolynomial.map (f : R →+* S)) =
      (f : R →+* S).comp (MvPolynomial.eval x) := by
    ext <;> simp
  rw [Polynomial.map_map, h, ← Polynomial.map_map]
  exact (Polynomial.eval₂_at_apply (f : R →+* S) y).symm.trans (Polynomial.eval_map _ _).symm

open Classical in
theorem exists_vanishing_polynomial_near (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsCompatiblePeriodPair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (hlGe : 5 ≤ l) (hlSmall : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (hCardLt : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = rootOfUnity p)
    (hFixedMatrix : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → IsMobiusTransform A τ₀ τ₀ →
      (∃ x : M, ιM x = modularJ τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = frickeScale k p * frickeFunction k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (hAffineCompatible : ∀ i, IsMobiusTransform (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (hJValue : ∀ i, ιM (j₀ i) = modularJ (τ₀ i))
    (hjUnit : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1)
    (hFrickeValueExists : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = frickeScale k p * frickeFunction k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (algebraicFrickeValue k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (hCompat91 : IsMobiusTransform X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (hSetProp : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → IsSmallModularWitness ψ ((k : ℤ) • X₀)) :
    ∃ (Q : Polynomial (MvPolynomial (Fin 2) M)) (leadUnit : M), Q.Monic ∧
      (∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((Q.coeff i).coeff s) ≤ 1) ∧ w'.valuation M leadUnit = 1 ∧
      (Q.map (MvPolynomial.eval (fun i => algebraMap L M (algebraMap K L (jInv2 (W i)))))).eval
        (algebraMap L M ρ * leadUnit) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
        dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![modularJ z₁, modularJ z₂] ((Q.coeff i).map ιM)‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  obtain ⟨hZetaMem, hZetaProp⟩ := hζ
  have hSevenLeP : 7 ≤ p := by omega
  have hSixMul := six_mul_prime_not_mem_prime_above (Fact.out : p.Prime) hl hlGe hlSmall q hq w hw w' hw'
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun v z => (frickeScale 0 p : ℂ) * frickeFunction 0 p v z with hXiEval2
  let red : SL(2, ℤ) → SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have hRedEqMap : ∀ γ : SL(2, ℤ), (red γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have hXiTransform : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ZMod p) (z : ℍ),
      Ξ v (γ • z) = Ξ ((red γ)⁻¹.1.mulVec v) z := by
    intro γ v z
    have h := hT.frickeInvariant 0 p γ ((red γ)⁻¹.1.mulVec v) z
    rw [← hRedEqMap, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h
    simp only [hXiEval2, h]
  have hMulVecNeZero : ∀ (g : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → g.1.mulVec v ≠ 0 := by
    intro g v hWitness h
    apply hWitness
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel g,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hXiMDiff : ∀ v : Fin 2 → ZMod p, v ≠ 0 → MDiff (Ξ v) := fun v hWitness =>
    (hT.frickeExpansion 0 p v hWitness).choose_spec.2.1
  set S : Finset SL(2, ZMod p) := Finset.univ.filter fun g => g ≠ 1 ∧ g ≠ -1 with hS
  have hExistsMovedVec : ∀ g ∈ S, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (g⁻¹).1.mulVec a ≠ a ∧ (g⁻¹).1.mulVec a ≠ -a := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    refine exists_vector_moved_up_to_sign g⁻¹ (inv_ne_one.2 hg.2.1) fun h => hg.2.2 ?_
    rw [← inv_inv g, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! a ha using hExistsMovedVec
  set b : SL(2, ZMod p) → Fin 2 → ZMod p := fun g => (g⁻¹).1.mulVec (a g) with hb
  have hbNeZero : ∀ g ∈ S, b g ≠ 0 := fun g hg => hMulVecNeZero _ _ (ha g hg).1
  have hExistsStepLevel : ∀ i, ∃ torsionLift2 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (torsionLift2 v) = frickeScale 0 p * frickeFunction 0 p v (τ₀ i) := by
    intro i
    choose! f hf using (hFixedMatrix (τ₀ i) (A₀ i) (hA₀ i) (hAffineCompatible i)).2 0
    exact ⟨f, hf⟩
  choose torsionLift2 hLiftSpec26 using hExistsStepLevel
  set μ₀ := N * K₀ with hμ₀
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ g ∈ S, (Ξ (a g) z - ιM (torsionLift2 i (b g))) ^ μ₀ with hT'
  have hXNe : X₀ ≠ 0 := by
    rintro rfl
    simp [IsMobiusTransform] at hCompat91
  have hSmulInj : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' hXNe
  set s : Finset (Matrix (Fin 2) (Fin 2) ℤ) := (Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀ with hsDef2
  have hscard : s.card = K₀ := by
    rw [hsDef2, Finset.card_image_of_injective _ hSmulInj, Nat.card_Icc]
    omega
  have hs : ∀ X ∈ s, IsSmallModularWitness ψ X ∧ IsMobiusTransform X (τ₀ 0) (τ₀ 1) ∧ -X ∉ s := by
    intro X hX
    rw [hsDef2, Finset.mem_image] at hX
    obtain ⟨k, hk, rfl⟩ := hX
    rw [Finset.mem_Icc] at hk
    refine ⟨hSetProp k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin]
      have : (0 : ℤ) < k := by exact_mod_cast hk.1
      exact mul_pos (pow_pos this 2) hCompat91.1
    · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : ℂ) * hCompat91.2
    · rw [hsDef2, Finset.mem_image]
      rintro ⟨k', hk', h⟩
      rw [Finset.mem_Icc] at hk'
      have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
      rcases smul_eq_zero.1 h' with h'' | h''
      · omega
      · exact hXNe h''
  set imageField := ιM.fieldRange
  set v' := fieldRangeValuation ιM w' with hv'
  have hKx : ∀ x : M, ιM x ∈ imageField := fun x => ιM.mem_fieldRange_self x
  have hValImageEq : ∀ x : M, v' ⟨ιM x, hKx x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
    intro x
    rw [hv', transportedValuation_apply_eq, rangeRestrict_symm_apply_self]
  have hValLeOneIff : ∀ x : M, v' ⟨ιM x, hKx x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := fun x => by
    rw [hValImageEq]
    exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two
  have hValCompat : ValuationExtendsPrimeOrder ιM w' imageField hKx v' := by
    intro x hx
    rw [hValImageEq]
    apply NNReal.coe_injective
    rw [finite_place_to_nnreal_of_ne_zero w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]
  set A : Subring ℂ := v'.integer.map imageField.subtype
  have hAMemValLeOne : ∀ z ∈ A, ∃ h : z ∈ imageField, v' ⟨z, h⟩ ≤ 1 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩
  have hValLeOneMemA : ∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A := fun x hx =>
    Subring.mem_map.2 ⟨⟨ιM x, hKx x⟩, (hValLeOneIff x).2 hx, rfl⟩
  have hPowEq39 : hZetaMem ^ p = 1 :=
    ιM.injective (by rw [map_pow, hZetaProp, (root_of_unity_is_primitive p).pow_eq_one, map_one])
  have hCyclotomicSubset : (cyclotomicIntegers p : Set ℂ) ⊆ A := by
    have hZetaValLeOne : w'.valuation M hZetaMem ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, hPowEq39, map_one])
    have hmem : rootOfUnity p ∈ A := hZetaProp ▸ hValLeOneMemA hZetaMem hZetaValLeOne
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  have hprim : IsPrimitiveRoot hZetaMem p :=
    IsPrimitiveRoot.of_map_of_injective (f := ιM) (by rw [hZetaProp]; exact root_of_unity_is_primitive p)
      ιM.injective
  have hTInvariant : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : red γ = 1 := Subtype.ext (by rw [hRedEqMap, hγ]; rfl)
    simp only [hT', hXiTransform, h1, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hSlashExpansion : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), HasShiftedQExpansion p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ imageField, v' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := prod_scaledFricke_sub_pow_hasQExpansion hT.frickeExpansion A hCyclotomicSubset S
      (fun g => (red γ)⁻¹.1.mulVec (a g)) (fun g hg => hMulVecNeZero _ _ (ha g hg).1)
      (fun g => ιM (torsionLift2 i (b g))) (fun g hg => hValLeOneMemA _ (scaled_fricke_valuation_le_one hT ιM p w' hl
        (τ₀ i) (A₀ i) (hA₀ i) (hAffineCompatible i) 0 (b g) (hbNeZero g hg) _ (hLiftSpec26 i _ (hbNeZero g hg)))) μ₀
    refine ⟨B, φ, ?_, fun k => hAMemValLeOne _ (hφ k)⟩
    convert hE using 2 with z
    simp only [hT']
    simp only [hXiTransform]
    rfl
  have hTOffOrbit : ∀ i (γ : SL(2, ℤ)),
      (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ i ≠ γ • τ₀ i) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₀ i) ≤ ε →
        ‖T i z‖ ≤ C * ε ^ (N * s.card) := by
    intro i γ hγ
    have hRedMem : red γ ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hγ γ ?_ rfl, fun h => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← hRedEqMap, h]
        rfl
      · have hneg : red (-γ) = -red γ := by
          ext i j
          simp [red]
        rw [← hRedEqMap, hneg, h, neg_neg]
        rfl
    obtain ⟨ha0, -, -⟩ := ha _ hRedMem
    set g := red γ
    set f : ℍ → ℂ := fun z => Ξ (a g) z - ιM (torsionLift2 i (b g))
    have hfZero : f (γ • τ₀ i) = 0 := by
      show Ξ (a g) (γ • τ₀ i) - ιM (torsionLift2 i (b g)) = 0
      rw [hXiTransform, sub_eq_zero, hLiftSpec26 i _ (hbNeZero g hRedMem)]
    obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ :=
      exists_local_dist_bound_of_mdiff ((hXiMDiff _ ha0).sub mdifferentiable_const) (γ • τ₀ i)
    set restProd : ℍ → ℂ := fun z => ∏ g' ∈ S.erase g, (Ξ (a g') z - ιM (torsionLift2 i (b g'))) ^ μ₀
    have hRestContinuous : Continuous restProd := continuous_finsetProd _ fun g' hg' =>
      ((hXiMDiff _ (ha g' (Finset.mem_of_mem_erase hg')).1).continuous.sub continuous_const).pow _
    obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 hRestContinuous (γ • τ₀ i) 1 one_pos
    refine ⟨(max C₁ 0) ^ μ₀ * (‖restProd (γ • τ₀ i)‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
    have hDistNonneg : 0 ≤ dist z (γ • τ₀ i) := dist_nonneg
    have hz₁ : dist z (γ • τ₀ i) < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
    have hz₂ : dist z (γ • τ₀ i) < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
    have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
      calc ‖f z‖ = ‖f z - f (γ • τ₀ i)‖ := by rw [hfZero, sub_zero]
        _ ≤ C₁ * dist z (γ • τ₀ i) := hC₁ z hz₁
        _ ≤ max C₁ 0 * dist z (γ • τ₀ i) := mul_le_mul_of_nonneg_right (le_max_left _ _) hDistNonneg
        _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
    have hRestNormLe : ‖restProd z‖ ≤ ‖restProd (γ • τ₀ i)‖ + 1 := by
      have h := hR₂ z hz₂
      rw [dist_eq_norm] at h
      linarith [norm_sub_norm_le (restProd z) (restProd (γ • τ₀ i))]
    have hsplit : T i z = f z ^ μ₀ * restProd z :=
      (Finset.mul_prod_erase S (fun g' => (Ξ (a g') z - ιM (torsionLift2 i (b g'))) ^ μ₀) hRedMem).symm
    rw [hscard, ← hμ₀, hsplit, norm_mul, norm_pow]
    calc ‖f z‖ ^ μ₀ * ‖restProd z‖ ≤ (max C₁ 0 * ε) ^ μ₀ * (‖restProd (γ • τ₀ i)‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) hRestNormLe (norm_nonneg _)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (hDistNonneg.trans hz)) _)
      _ = (max C₁ 0) ^ μ₀ * (‖restProd (γ • τ₀ i)‖ + 1) * ε ^ μ₀ := by rw [mul_pow]; ring
  obtain ⟨Q, hQ, hIntegral, hQBound, hIsRoot⟩ := exists_approx_polynomial_relation hT.twoVariableExpansion hprim hR ψ hψ imageField hKx v'
    hValCompat s hs (hTInvariant 0) (hTInvariant 1) (hSlashExpansion 0) (hSlashExpansion 1) (hTOffOrbit 0) (hTOffOrbit 1)
  have hModularJEq : ∀ i, modularJ (τ i) = ιM (algebraMap L M (algebraMap K L (jInv2 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, hLatticeRel, -⟩ := hτ i
    rw [jFunction_eq_jInvariant_of_ratio hT.latticeJ _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) hLatticeRel,
      ← RingHom.comp_apply ιM, hCardLt, jInv2, jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  set t : Fin 2 → M := fun i =>
    ∏ g ∈ S, (algebraMap L M (algebraicFrickeValue 0 p (W i) (e i (a g))) - torsionLift2 i (b g)) ^ μ₀ with ht
  have hEmbedTEq : ∀ i, ιM (t i) = T i (τ i) := by
    intro i
    simp only [ht, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun g hg => ?_
    rw [← RingHom.comp_apply ιM, hCardLt,
      map_algebraicFrickeValue ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) 0 (a g) (ha g hg).1]
  have htu : ∀ i, w'.valuation M (t i) = 1 := by
    intro i
    simp only [ht, map_prod, map_pow]
    refine Finset.prod_eq_one fun g hg => ?_
    obtain ⟨ha0, hMoved, hne'⟩ := ha g hg
    obtain ⟨x, hx, hxv⟩ := hFrickeValueExists i 0 (a g) ha0
    have hxe : x = torsionLift2 i (a g) := ιM.injective (by rw [hx, hLiftSpec26 i _ ha0])
    have hsep := valuation_fricke_sub_eq_one hT ιM p hSevenLeP w' hSixMul (τ₀ i) (j₀ i) (hJValue i) (hjUnit i).1
      (hjUnit i).2 (torsionLift2 i) (hLiftSpec26 i) (a g) (b g) ha0 (hbNeZero g hg) (Ne.symm hMoved)
      (fun h => hne' (neg_eq_iff_eq_neg.2 h).symm)
    rw [hxe] at hxv
    have hd : algebraMap L M (algebraicFrickeValue 0 p (W i) (e i (a g))) - torsionLift2 i (b g) =
        (torsionLift2 i (a g) - torsionLift2 i (b g)) - (torsionLift2 i (a g) - algebraMap L M (algebraicFrickeValue 0 p (W i) (e i (a g)))) := by
      ring
    rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv), hsep,
      one_pow]
  set rangeEquiv := ιM.rangeRestrictFieldEquiv
  have hEmbedSymm : ∀ k : imageField, ιM (rangeEquiv.symm k) = k := fun k => ιM.rangeRestrictFieldEquiv_apply_symm_apply k
  have hMapNatDegree : (Q.map (MvPolynomial.map (rangeEquiv.symm : imageField →+* M))).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ rangeEquiv.symm.injective) Q
  refine ⟨Q.map (MvPolynomial.map (rangeEquiv.symm : imageField →+* M)), t 0 * t 1, hQ.map _, fun i s' => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  · rw [Polynomial.coeff_map, MvPolynomial.coeff_map]
    have h := hIntegral i s'
    rwa [hv', transportedValuation_apply_eq, WithZeroMulInt.toNNReal_le_one_iff one_lt_two] at h
  · have h₁ : ∀ i, modularJ (τ i) ∈ imageField := fun i => by
      rw [hModularJEq i]
      exact hKx _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ imageField := by
      rw [← hEmbedTEq 0, ← hEmbedTEq 1, ← hρ, ← hCardLt, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact hKx _
    have hx : (fun i => algebraMap L M (algebraMap K L (jInv2 (W i)))) =
        rangeEquiv.symm ∘ ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩] := by
      funext i
      apply ιM.injective
      fin_cases i <;> simp [hEmbedSymm, hModularJEq]
    have hyv : algebraMap L M ρ * (t 0 * t 1) = rangeEquiv.symm ⟨_, hy⟩ := by
      apply ιM.injective
      rw [hEmbedSymm]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, hEmbedTEq 0, hEmbedTEq 1, ← RingHom.comp_apply ιM, hCardLt, hρ, mul_assoc]
    rw [hx, hyv, ← ring_equiv_eval_map_mv_polynomial, hIsRoot (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  · obtain ⟨C, r₀, hr₀, hLocalBound⟩ := hQBound i
    refine ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    have hMapCoeffEq : ((Q.map (MvPolynomial.map (rangeEquiv.symm : imageField →+* M))).coeff i).map ιM =
        MvPolynomial.map imageField.subtype (Q.coeff i) := by
      rw [Polynomial.coeff_map, MvPolynomial.map_map]
      rw [show ιM.comp (rangeEquiv.symm : imageField →+* M) = imageField.subtype from RingHom.ext fun k => hEmbedSymm k]
    rw [hMapCoeffEq, hMapNatDegree, hμ₀, ← hscard]
    exact hLocalBound z₁ z₂ ε hε h₁ h₂

end ArithmeticResults
