/- Reading edition
Combines modular transformations and cyclotomic field containment to bound the valuation
of a normalized approximation factor near j-values congruent to 0 or 1728.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.T.TorsionInertiaAndLocalOrderBounds
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.T.TraceZeroLiftAndCompatibleMatrixFamily
public import P.Consequences.O.OrbitFactorizationForWeightedApproximations
public import P.Consequences.N.NormalizedRootsFromAnalyticFactorization
public import P.Consequences.W.WeightedVanishingBoundForNormalizedRoots
import P.Consequences.M.ModularCorollaryAssemblyChain

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open StatementData IsDedekindDomain NumberField Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma sl_reduction_det_one (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [Matrix.SpecialLinearGroup.det_coe, map_one] at h
  exact h.symm

private lemma sl_map_zmod_mul2 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma sl_reduction_mul_inv (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * g⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← sl_map_zmod_mul2, mul_inv_cancel]
  simp

private lemma sl_mul_vec_inv_mul_vec (g : SL(2, ℤ)) (a : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, sl_reduction_mul_inv, Matrix.one_mulVec]

private lemma sl_mul_vec_ne_zero (g : SL(2, ℤ)) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := fun h => ha (by
  have e := sl_mul_vec_inv_mul_vec g⁻¹ a
  rw [inv_inv, h, Matrix.mulVec_zero] at e
  exact e.symm)

private lemma std_add_char_one_primitive :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hPowBound8 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hPowBound8, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hPowBound8, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma cyclotomic_integers_mem_of_root {M : Type} [Field M] {κ : M →+* ℂ} {ζ : M}
    (hζ : IsPrimitiveRoot ζ p) (K : Subfield ℂ) (hK : ∀ x : M, κ x ∈ K) :
    ∀ x ∈ cyclotomicIntegers p, x ∈ K := by
  have hκ : IsPrimitiveRoot (κ ζ) p := hζ.map_of_injective κ.injective
  obtain ⟨i, -, hi⟩ := hκ.eq_pow_of_pow_eq_one std_add_char_one_primitive.pow_eq_one
  have hle : cyclotomicIntegers p ≤ K.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz, ← hi, ← map_pow]
    exact hK _
  exact fun x hx => hle hx

private lemma good_approx_translate_same_det {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (g h : SL(2, ℤ)) :
    ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t ∧
      ∀ τ z : ℍ, R ψ (g • τ) (h • z) = R ψ' τ z := by
  have h₁ : (ψ * g.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [Matrix.det_mul, sl_reduction_det_one, mul_one, hψ]
  have hd : (h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p))).det = t := by
    rw [Matrix.det_mul, sl_reduction_det_one, one_mul, h₁]
  refine ⟨_, hd, fun τ z => ?_⟩
  rw [(hR.center_equivariant ψ g h τ (h • z) hψ).2]
  have e := (hR.center_equivariant _ g h τ z hd).1
  rwa [← Matrix.mul_assoc, sl_reduction_mul_inv, Matrix.one_mul] at e

end Helpers

theorem special_j_normalized_valuation_le {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] [FiniteDimensional L M] [IsGalois L M] {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (P : CompatibleTorsionBasis L M W p κ ζ) {w'' : HeightOneSpectrum (𝓞 M)}
    {w : HeightOneSpectrum (𝓞 L)} (hwv : LiesAbovePrime2 w'' w) (hOrderWSixP : projectiveVanishingOrder w (6 * p : L) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : w.valuation L (jInv2 W - c) < 1) (K : Subfield ℂ)
    (hK : ∀ x : M, κ x ∈ K) (v' : Valuation K ℝ≥0) (hLimit4 : ValuationExtendsPrimeOrder κ w'' K hK v')
    (hSpecialJSpec : ContainsEllipticModularValues K p c) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (hStepError : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (γ₀ : SL(2, ℤ)) (hTauHalf : P.τ = γ₀ • τ₀) (hjZero : modularJ τ₀ ∈ K) (hj₁ : modularJ τ₁ ∈ K)
    (h0 : modularJ τ₁ ≠ 0) (h1728 : modularJ τ₁ ≠ 1728)
    (hGen2 : ∀ k a, frickeFunction k p a τ₀ ∈ K) (hMemTarget2 : ∀ k a, frickeFunction k p a τ₁ ∈ K)
    (hMatch : ∀ k a, a ≠ 0 → v' (⟨_, hMemTarget2 k (S.mulVec a)⟩ - ⟨_, hGen2 k a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (hLeOne : ε ≤ 1) (hjZeroClose : v' (⟨_, hjZero⟩ - (c : K)) ≤ ε)
    (hjOneClose : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (hBalance : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  classical
  obtain ⟨-, hW8, hWBound, -, hWAux4, hScale, -⟩ := modular_polynomial_facts
  obtain ⟨hGen4, hJsubO, -, hIndexJ, -, -⟩ := j_invariant_core_facts
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hcyc := cyclotomic_integers_mem_of_root hζ K hK
  obtain ⟨g, hg⟩ := exists_fricke_match_of_j_congruence hW8 hWBound hWAux4 hScale modular_function_polynomial_in_j hGen4 hIndexJ
    exists_polynomial_in_j exists_esymm_polynomial_in_j2 hΔ hp' hζ P hwv hOrderWSixP hc hjc K hK v' hLimit4 hSpecialJSpec
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : SL(2, ℤ), γ₀ * g₁ = g := ⟨γ₀⁻¹ * g, mul_inv_cancel_left _ _⟩
  have hm₀ : FrickeValuesCongruentAtTranslate κ w'' p (ellipticFrickeIndex c) τ₀ (ellipticReferencePoint c) g₁ K v' := by
    intro a ha
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hg _ (sl_mul_vec_ne_zero γ₀ ha)
    have e₁ : frickeFunction (ellipticFrickeIndex c) p a τ₀ =
        frickeFunction (ellipticFrickeIndex c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) P.τ := by
      rw [hTauHalf, hW8]
    have e₂ : frickeFunction (ellipticFrickeIndex c) p a (g₁ • ellipticReferencePoint c) =
        frickeFunction (ellipticFrickeIndex c) p ((γ₀.1.map ((↑) : ℤ → ZMod p)).mulVec a) (g • ellipticReferencePoint c) := by
      rw [← hW8 (ellipticFrickeIndex c) p γ₀ a, smul_smul, hg₁]
    have hk₁ : frickeFunction (ellipticFrickeIndex c) p a τ₀ ∈ K := by rw [e₁]; exact h₁
    have hk₂ : frickeFunction (ellipticFrickeIndex c) p a (g₁ • ellipticReferencePoint c) ∈ K := by rw [e₂]; exact h₂
    have q₁ : (⟨_, hk₁⟩ : K) = ⟨_, h₁⟩ := Subtype.ext e₁
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    exact ⟨hk₁, hk₂, by rw [q₂]; exact hle₂, by rw [q₁, q₂]; exact hlt⟩
  obtain ⟨γ, hGamma13, s, hscard, hs⟩ := exists_sl_lift_and_compatible_family hp' ψ S hS hStepError
  have hm₁ : FrickeValuesCongruentAtTranslate κ w'' p (ellipticFrickeIndex c) τ₁ (ellipticReferencePoint c) (γ * g₁) K v' := by
    intro b' hb'
    obtain ⟨a, rfl⟩ : ∃ a, S.mulVec a = b' :=
      ⟨(γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b', by rw [← hGamma13]; exact sl_mul_vec_inv_mul_vec γ b'⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hb' (Matrix.mulVec_zero S)
    obtain ⟨h₁, h₂, hle₂, hlt⟩ := hm₀ a ha
    have e₂ : frickeFunction (ellipticFrickeIndex c) p (S.mulVec a) ((γ * g₁) • ellipticReferencePoint c) =
        frickeFunction (ellipticFrickeIndex c) p a (g₁ • ellipticReferencePoint c) := by
      rw [← hGamma13, mul_smul, hW8]
    have hk₂ : frickeFunction (ellipticFrickeIndex c) p (S.mulVec a) ((γ * g₁) • ellipticReferencePoint c) ∈ K := by
      rw [e₂]; exact h₂
    have q₂ : (⟨_, hk₂⟩ : K) = ⟨_, h₂⟩ := Subtype.ext e₂
    refine ⟨hMemTarget2 _ _, hk₂, by rw [q₂]; exact hle₂, ?_⟩
    rw [q₂, ← sub_add_sub_cancel _ (⟨_, hGen2 (ellipticFrickeIndex c) a⟩ : K)]
    exact Valuation.map_add_lt _ (hMatch _ a ha) hlt
  obtain ⟨T₁, hl₁, he₁, hv₁, hTOneMem2, hu₁⟩ := frickeProduct_vanishing_and_unit hW8 hWBound hScale
    matrix_agreement_rigidity hIndexJ exists_esymm_polynomial_in_j2 hp' hζ hwv hOrderWSixP hc K hK v' hLimit4 hSpecialJSpec hm₀
    (N * s.card)
  obtain ⟨T₂, hl₂, he₂, hv₂, hTTwoMem, hu₂⟩ := frickeProduct_vanishing_and_unit hW8 hWBound hScale
    matrix_agreement_rigidity hIndexJ exists_esymm_polynomial_in_j2 hp' hζ hwv hOrderWSixP hc K hK v' hLimit4 hSpecialJSpec hm₁
    (N * s.card)
  have hs' : ∀ X ∈ s, IsSmallModularWitness ψ X ∧
      IsMobiusTransform X (g₁ • ellipticReferencePoint c) ((γ * g₁) • ellipticReferencePoint c) ∧ -X ∉ s := by
    intro X hX
    obtain ⟨hh, hneg, hUpdate2⟩ := hs X hX
    exact ⟨hh, by rw [mul_smul]; exact hUpdate2 _, hneg⟩
  obtain ⟨Q, ιF, _, F, hQ2, hQi, hOpenAux3, hQReal, ⟨k₀, hk₀⟩, hEq5⟩ :=
    exists_weighted_approx_orbit_poly hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hF : ∀ i, AnalyticAt ℂ (fun z => F i τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F i τ₀ (ofComplex z)) τ₁ := by
    intro i
    obtain ⟨g', h', hgh⟩ := hEq5 i
    obtain ⟨ψ', hψ', hMemRangeIff⟩ := good_approx_translate_same_det hR hψ g' h'
    obtain ⟨B, φ, hExp, -⟩ := he₂ h'
    have hT : AnalyticAt ℂ (fun z => T₂ (h' • ofComplex z)) τ₁ :=
      (UpperHalfPlane.mdifferentiable_iff.1 hExp.1).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    have hB : AnalyticAt ℂ (fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z)) τ₁ :=
      analyticAt_const.mul hT
    have hA := hle ψ' hψ'
    have q : (fun z => F i τ₀ (ofComplex z)) =
        (fun z => R ψ' τ₀ (ofComplex z)) * fun z => T₁ (g' • τ₀) * T₂ (h' • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hMemRangeIff, mul_assoc]
    rw [q]
    refine ⟨hA.1.mul hB, ?_⟩
    rw [analyticOrderAt_mul hA.1 hB]
    exact le_add_right hA.2
  obtain ⟨hDivEq2, hRoot5⟩ :=
    normalized_factor_is_root Q hQ2 F hQReal τ₀ τ₁ ⟨_, hjZero⟩ ⟨_, hj₁⟩ rfl rfl h0 h1728 e hF
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with hHReal
  obtain ⟨B, φ, hExp, -⟩ := he₂ 1
  have hT₂ : ContinuousAt (fun z => T₂ (ofComplex z)) τ₁ := by
    have h := (UpperHalfPlane.mdifferentiable_iff.1 hExp.1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₁.im_pos)
    simpa only [Function.comp_def, one_smul] using h.continuousAt
  have hHPrimeContinuous : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hT₂
  have hFactorization7 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H' z := by
    filter_upwards [hBalance] with z hz
    rw [hk₀, hz, hHReal]
    ring
  have hHPrimeMem2 : H' τ₁ ∈ K := by
    simp only [hHReal, ofComplex_apply]
    exact mul_mem (mul_mem hHK hTOneMem2) hTTwoMem
  set w' : ℕ := if c = 0 then 3 else 2 with hw'
  have hwPrimePos : 0 < w' := by rw [hw']; split_ifs <;> norm_num
  have hwPrimeLe : (w' : ℝ) ≤ 3 := by rw [hw']; split_ifs <;> norm_num
  have hAux5 := normalized_root_le_of_weighted_order v' Q hQ2 (c : K) ⟨_, hjZero⟩ ⟨_, hj₁⟩ w' e
    (N * s.card) hwPrimePos ε hε hLeOne hjZeroClose hjOneClose
    (fun i d => shifted_poly_coeff_integral v' c (Q.coeff i) (hQi i) d)
    (fun i d hd => vanishing_order_le_shifted_degree hJsubO hIndexJ hc (Q.coeff i) g₁ (γ * g₁) _ (hOpenAux3 i) d hd)
    hDivEq2 _ (hRoot5 k₀ H' hHPrimeContinuous hFactorization7 hHPrimeMem2)
  have hVal2 : v' ⟨H' τ₁, hHPrimeMem2⟩ = v' ⟨H τ₁, hHK⟩ := by
    have q : (⟨H' τ₁, hHPrimeMem2⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨T₁ τ₀, hTOneMem2⟩ * ⟨T₂ τ₁, hTTwoMem⟩ := by
      ext
      simp [hHReal, ofComplex_apply]
    rw [q, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one]
  rw [← hVal2]
  refine hAux5.trans (NNReal.rpow_le_rpow_of_exponent_ge hε hLeOne ?_)
  rw [hscard]
  have h3 : ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / 3 ≤
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) / w' :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hwPrimePos) hwPrimeLe
  push_cast at h3 ⊢
  linarith

end ArithmeticResults.DegreeTheory
