/- Reading edition
Collects SL2(ℤ) reduction modulo p, isometry of the Möbius action, and integral polynomial
shifts to bound the valuation of a leading factor H at τ1 by an explicit power of ε.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.T.TorsionInertiaAndLocalOrderBounds
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.L.LevelFunctionWithIntegralCuspExpansions
public import P.Consequences.T.TraceZeroLiftAndCompatibleMatrixFamily
public import P.Consequences.O.OrbitFactorizationForWeightedApproximations
public import P.Consequences.M.ModularJVanishingAndTotalDegree
public import P.Consequences.N.NormalizedRootsFromAnalyticFactorization
public import P.Consequences.W.WeightedVanishingBoundForNormalizedRoots

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Manifold

section Helpers

private lemma sl_two_reduction_mul {p : ℕ} (a b : SL(2, ℤ)) :
    (a * b).1.map ((↑) : ℤ → ZMod p) = a.1.map ((↑) : ℤ → ZMod p) * b.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private lemma map_one_zmod_SL2 {p : ℕ} : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma map_inv_mul_zmod_SL2 {p : ℕ} (a : SL(2, ℤ)) :
    a⁻¹.1.map ((↑) : ℤ → ZMod p) * a.1.map ((↑) : ℤ → ZMod p) = 1 ∧
      a.1.map ((↑) : ℤ → ZMod p) * a⁻¹.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← sl_two_reduction_mul, ← sl_two_reduction_mul, inv_mul_cancel, mul_inv_cancel, map_one_zmod_SL2]
  exact ⟨rfl, rfl⟩

private lemma det_sl_two_mod_eq_one {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  rw [g.2, map_one] at h
  exact h

private lemma smul_eq_map_real (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma dist_smul_SL2 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [smul_eq_map_real γ x, smul_eq_map_real γ y]
  exact dist_smul _ _ _

private lemma analytic_at_of_complex_of_mdiff2 {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) τ := by
  have hd : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z : ℂ | 0 < z.im} := fun z hz =>
    (mdifferentiableAt_iff.mp (hf ⟨z, hz⟩)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private def valuationIntegralPolynomialSubring {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    Subring (MvPolynomial (Fin 2) K) where
  carrier := {Q | ∀ e, v (Q.coeff e) ≤ 1}
  mul_mem' {p q} hp hq e := by
    rw [MvPolynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hp _) (hq _)
  one_mem' e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {p q} hp hq e := by
    rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp]
    exact (v.map_add _ _).trans (max_le (hp e) (hq e))
  zero_mem' e := by simp
  neg_mem' {p} hp e := by
    rw [MvPolynomial.coeff_neg, Valuation.map_neg]
    exact hp e

private lemma mem_integralPolySubring_iff2 {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ valuationIntegralPolynomialSubring v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma valuation_coeff_shift_le_one {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (c : K) (hc : v c ≤ 1) (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v (P.coeff e) ≤ 1)
    (e : Fin 2 →₀ ℕ) :
    v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P).coeff e) ≤ 1 := by
  classical
  have hC : ∀ a : K, v a ≤ 1 → MvPolynomial.C a ∈ valuationIntegralPolynomialSubring v := fun a ha =>
    mem_integralPolySubring_iff2.2 fun f => by
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact ha
      · simp
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C c ∈ valuationIntegralPolynomialSubring v := fun k =>
    Subring.add_mem _ (mem_integralPolySubring_iff2.2 fun f => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> simp) (hC c hc)
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C c) P ∈
      valuationIntegralPolynomialSubring v := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (hC _ (hP m)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact mem_integralPolySubring_iff2.1 hmem e

end Helpers

theorem valuation_leading_factor_le {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (K : Subfield ℂ)
    (v' : Valuation K ℝ≥0) (hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ K)
    (hUnitSixP : v' ((6 * p : ℕ) : K) = 1) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ S : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (hS : S.det = 1)
    (hTraceZero10 : (S.adjugate * ψ).trace = 0)
    (τ₀ τ₁ : ℍ) (hJIntegral : modularJ τ₀ ∈ K) (hj₁ : modularJ τ₁ ∈ K) (h0 : modularJ τ₁ ≠ 0)
    (h1728 : modularJ τ₁ ≠ 1728) (hu : v' ⟨_, hJIntegral⟩ = 1) (hu' : v' (⟨_, hJIntegral⟩ - 1728) = 1)
    (hFrickeMem2 : ∀ k a, frickeFunction k p a τ₀ ∈ K) (hFrickeMemAt : ∀ k a, frickeFunction k p a τ₁ ∈ K)
    (hClose9 : ∀ a, a ≠ 0 → v' (⟨_, hFrickeMemAt 0 (S.mulVec a)⟩ - ⟨_, hFrickeMem2 0 a⟩) < 1)
    (ε : ℝ≥0) (hε : 0 < ε) (hEpsLe17 : ε ≤ 1) (hDistLe40 : v' (⟨_, hj₁⟩ - ⟨_, hJIntegral⟩) ≤ ε)
    (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (hLocalForm2 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H z)
    (hHK : H τ₁ ∈ K) :
    v' ⟨H τ₁, hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) - e)  := by
  classical
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have hAux : frickeInvariance := modular_polynomial_facts.2.1
  obtain ⟨γ, hγ, s, hcard, hs⟩ := exists_sl_lift_and_compatible_family hp' ψ S hS hTraceZero10
  obtain ⟨T₁, hl₁, he₁, hv₁, hu₁⟩ :=
    exists_level_function_of_fricke_data hp' K v' hcyc hUnitSixP τ₀ hJIntegral hu hu' hFrickeMem2 (N * s.card)
  have hMDiff : ∀ δ : SL(2, ℤ), MDiff fun z => T₁ (δ • z) := fun δ => by
    obtain ⟨B, φ, h, -⟩ := he₁ δ
    exact h.1
  set T₂ : ℍ → ℂ := fun z => T₁ (γ⁻¹ • z) with hT₂
  have hl₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T₂ (δ • z) = T₂ z := by
    intro δ hδ z
    have h := hl₁ (γ⁻¹ * δ * γ) (by
      rw [sl_two_reduction_mul, sl_two_reduction_mul, hδ, mul_one, (map_inv_mul_zmod_SL2 γ).1]) (γ⁻¹ • z)
    simpa [hT₂, mul_smul] using h
  have he₂ : ∀ δ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), HasShiftedQExpansion2 p B (fun z => T₂ (δ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1 := by
    intro δ
    obtain ⟨B, φ, h, hφ⟩ := he₁ (γ⁻¹ * δ)
    refine ⟨B, φ, ?_, hφ⟩
    have e : (fun z => T₂ (δ • z)) = fun z => T₁ ((γ⁻¹ * δ) • z) :=
      funext fun z => by simp [hT₂, mul_smul]
    rw [e]
    exact h
  have hv₂ : ∀ δ : SL(2, ℤ), (∀ δ' : SL(2, ℤ), δ'.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ' • (γ • τ₀) ≠ δ • (γ • τ₀)) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (δ • (γ • τ₀)) ≤ ε → ‖T₂ z‖ ≤ C * ε ^ (N * s.card) := by
    intro δ hδ
    obtain ⟨C, r₀, hr₀, hb⟩ := hv₁ (γ⁻¹ * δ * γ) fun δ'' hDeltaMem heq => hδ (γ * δ'' * γ⁻¹)
      (by rw [sl_two_reduction_mul, sl_two_reduction_mul, hDeltaMem, mul_one, (map_inv_mul_zmod_SL2 γ).2])
      (by rw [mul_smul, mul_smul, inv_smul_smul, heq]; simp [mul_smul])
    refine ⟨C, r₀, hr₀, fun z ε hε hz => hb _ ε hε ?_⟩
    rw [show (γ⁻¹ * δ * γ) • τ₀ = γ⁻¹ • δ • γ • τ₀ by simp [mul_smul], dist_smul_SL2]
    exact hz
  obtain ⟨hFirstFactorMem, hU1Bound⟩ := hu₁ τ₀ fun a _ => ⟨hFrickeMem2 0 a, hFrickeMem2 0 a, by simp⟩
  have hFricke : ∀ a, frickeFunction 0 p a (γ⁻¹ • τ₁) = frickeFunction 0 p (S.mulVec a) τ₁ := fun a => by
    rw [← hAux 0 p γ a (γ⁻¹ • τ₁), smul_inv_smul, hγ]
  obtain ⟨hSecondFactorMem, hU2Bound⟩ := hu₁ (γ⁻¹ • τ₁) fun a ha => by
    refine ⟨(hFricke a).symm ▸ hFrickeMemAt 0 (S.mulVec a), hFrickeMem2 0 a, ?_⟩
    have e : (⟨frickeFunction 0 p a (γ⁻¹ • τ₁), (hFricke a).symm ▸ hFrickeMemAt 0 (S.mulVec a)⟩ : K) =
        ⟨_, hFrickeMemAt 0 (S.mulVec a)⟩ := Subtype.ext (hFricke a)
    rw [e]
    exact hClose9 a ha
  have hs' : ∀ X ∈ s, IsSmallModularWitness ψ X ∧ IsMobiusTransform X τ₀ (γ • τ₀) ∧ -X ∉ s := fun X hX =>
    ⟨(hs X hX).1, (hs X hX).2.2 τ₀, (hs X hX).2.1⟩
  obtain ⟨Q, ιF, _, F, hQ, hQi, hOpenAux, hFSpec, ⟨k₀, hk₀⟩, hEq⟩ :=
    exists_weighted_approx_orbit_poly hR ψ hψ K hcyc v' s hs' hl₁ hl₂ he₁ he₂ hv₁ hv₂
  have hjTauZeroNeZero : modularJ τ₀ ≠ 0 := fun h => by
    have e : (⟨_, hJIntegral⟩ : K) = 0 := Subtype.ext h
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have hjTauZeroNe1728 : modularJ τ₀ ≠ 1728 := fun h => by
    have e : (⟨_, hJIntegral⟩ : K) - 1728 = 0 := by
      rw [sub_eq_zero]
      exact Subtype.ext (h.trans (by norm_cast))
    rw [e, map_zero] at hu'
    exact zero_ne_one hu'
  have hint : ∀ i m, v' ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, hJIntegral⟩ : K)) (Q.coeff i)).coeff m) ≤ 1 := fun i m =>
    valuation_coeff_shift_le_one v' _ hu.le (Q.coeff i) (hQi i) m
  have hCoeffNe : ∀ i m, (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (⟨_, hJIntegral⟩ : K)) (Q.coeff i)).coeff m ≠ 0 →
      (Q.natDegree - i) * (N * s.card) ≤ 1 * m 0 + 1 * m 1 := by
    intro i m hm
    rw [one_mul, one_mul]
    exact le_total_degree_of_modular_j_bound (Q.coeff i) τ₀ (γ • τ₀) (fun _ => ⟨_, hJIntegral⟩) rfl
      (modular_j_smul_eq γ τ₀).symm ⟨hjTauZeroNeZero, hjTauZeroNe1728⟩ ⟨by rwa [modular_j_smul_eq], by rwa [modular_j_smul_eq]⟩ _ (hOpenAux i) m hm
  have hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ := by
    intro k
    obtain ⟨g, h, hgh⟩ := hEq k
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p),
        ψ' = h⁻¹.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)) := ⟨_, rfl⟩
    have hDet : ψ'.det = t := by
      rw [hψ', Matrix.det_mul, Matrix.det_mul, det_sl_two_mod_eq_one, det_sl_two_mod_eq_one, hψ, one_mul,
        mul_one]
    have hR' : ∀ w : ℍ, R ψ (g • τ₀) (h • w) = R ψ' τ₀ w := fun w => by
      rw [(hR.transport7 ψ g 1 τ₀ (h • w) hψ).2, ← (hR.transport7 ψ' 1 h τ₀ w hDet).1, hψ',
        ← mul_assoc, (map_inv_mul_zmod_SL2 h).2, one_mul]
    have hFEq : (fun z => F k τ₀ (ofComplex z)) = (fun z => R ψ' τ₀ (ofComplex z)) *
        fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z) := by
      funext z
      simp only [Pi.mul_apply, hgh, hR', hT₂, mul_smul]
      ring
    obtain ⟨ha, hBound2⟩ := hle ψ' hDet
    have hb : AnalyticAt ℂ (fun z => T₁ (g • τ₀) * T₁ ((γ⁻¹ * h) • ofComplex z)) τ₁ :=
      analyticAt_const.mul
        (analytic_at_of_complex_of_mdiff2 (f := fun w => T₁ ((γ⁻¹ * h) • w)) (hMDiff _) τ₁)
    rw [hFEq]
    refine ⟨ha.mul hb, ?_⟩
    rw [analyticOrderAt_mul ha hb]
    exact hBound2.trans le_self_add
  have hTTwoContinuous : ContinuousAt (fun z : ℂ => T₂ (ofComplex z)) τ₁ :=
    (analytic_at_of_complex_of_mdiff2 (hMDiff γ⁻¹) τ₁).continuousAt
  have hTTwoAtTau : T₂ (ofComplex (τ₁ : ℂ)) = T₁ (γ⁻¹ • τ₁) := by simp [hT₂, ofComplex_apply]
  set H' : ℂ → ℂ := fun z => H z * T₁ τ₀ * T₂ (ofComplex z) with hEven6
  have hCont : ContinuousAt H' τ₁ := (hH.mul continuousAt_const).mul hTTwoContinuous
  have hLocalFactorization3 : ∀ᶠ z in nhds (τ₁ : ℂ),
      F k₀ τ₀ (ofComplex z) = (modularJ (ofComplex z) - modularJ τ₁) ^ e * H' z :=
    hLocalForm2.mono fun z hz => by
      simp only [hEven6]
      rw [hk₀, hz]
      ring
  have hMemK : H' τ₁ ∈ K := by
    simp only [hEven6, hTTwoAtTau]
    exact mul_mem (mul_mem hHK hFirstFactorMem) hSecondFactorMem
  obtain ⟨hRoot, hRootSpec⟩ := normalized_factor_is_root Q hQ F hFSpec τ₀ τ₁ ⟨_, hJIntegral⟩ ⟨_, hj₁⟩
    rfl rfl h0 h1728 e hF
  have hEval := normalized_root_le_of_weighted_order v' Q hQ ⟨_, hJIntegral⟩ ⟨_, hJIntegral⟩ ⟨_, hj₁⟩ 1
    e (N * s.card) one_pos ε hε hEpsLe17 (by rw [sub_self, map_zero]; exact zero_le) hDistLe40 hint hCoeffNe
    hRoot _ (hRootSpec k₀ H' hCont hLocalFactorization3 hMemK)
  have hyv : (⟨H' τ₁, hMemK⟩ : K) = ⟨H τ₁, hHK⟩ * ⟨_, hFirstFactorMem⟩ * ⟨_, hSecondFactorMem⟩ :=
    Subtype.ext (by
      change H' τ₁ = H τ₁ * T₁ τ₀ * T₁ (γ⁻¹ • τ₁)
      simp only [hEven6, hTTwoAtTau])
  rw [hyv, map_mul, map_mul, hU1Bound, hU2Bound, mul_one, mul_one] at hEval
  refine hEval.trans (le_of_eq ?_)
  rw [hcard]
  push_cast
  ring_nf

end ArithmeticResults.DegreeTheory
