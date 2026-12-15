/- Reading edition
Combines theta transformation laws, Galois compatibility of modular values and Eisenstein
formulas for torsion coordinates to establish the conditional theta realization statement.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates
public import P.Consequences.C.ComplexAutomorphismsAndFiniteOrbits
public import P.Consequences.S.ScaledPeriodsAndWeierstrassSums
public import P.Consequences.W.WeilThetaModularForm
public import P.Consequences.E.EisensteinTransformationsAndTorsion

@[expose] public section

namespace ArithmeticResults.ThetaRealizationOfModularData

open StatementData UpperHalfPlane Matrix CongruenceSubgroup
open _root_.ArithmeticResults.ThetaRealizationOfModularData.Torsion2
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def scaleSecond2 (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

lemma scaleSecond_add (t : ZMod p) (a b : Fin 2 → ZMod p) : scaleSecond2 t (a + b) = scaleSecond2 t a + scaleSecond2 t b := by
  funext i
  fin_cases i <;> simp [scaleSecond2, mul_add]

lemma scaleSecond_neg (t : ZMod p) (a : Fin 2 → ZMod p) : scaleSecond2 t (-a) = -scaleSecond2 t a := by
  funext i
  fin_cases i <;> simp [scaleSecond2]

def scaleSecondEquiv (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := scaleSecond2 t
  invFun := scaleSecond2 t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [scaleSecond2, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [scaleSecond2, mul_inv_cancel_left₀ ht]

lemma exists_galois_apply_stdAddChar_eq (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hζ : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    have := ZMod.stdAddChar_coe (N := p) 1
    simpa using this
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
    rw [hζ]
    exact Complex.isPrimitiveRoot_exp p hp0
  have hCharPow : σ (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one hCharPow
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · intro h0
    have hiZero : i = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 hi
    subst hiZero
    have : σ (ZMod.stdAddChar (1 : ZMod p)) = σ 1 := by rw [← hi', pow_zero, map_one]
    have h1 := σ.injective this
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hp1 : p ∣ 1 := this.1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  · rw [← hi', ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

lemma stdAddChar_eq_pow_val (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma theta_eta_slash_eq_sum (hMod : ThetaEtaTransformationAndExpansion) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : admissibleParams p n s k)
    (hκ : IsTernaryThetaKernel n κ) (hρ : IsWeilRepresentation ρ) (modularFamily : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (hTheta16 : ∀ x, ⇑(modularFamily x) = fun τ => etaTwist κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) :
    (modularFamily x : ℍ → ℂ) ∣[(k : ℤ)] γ = ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (x i) (y i)) • (modularFamily y : ℍ → ℂ) := by
  funext τ
  rw [hTheta16, (hMod p n s k κ ρ hp hT hκ hρ).1 γ τ x, tensorAction, Finset.sum_apply]
  simp [hTheta16]

lemma scaled_theta_slash_eq_tensor_action (hMod : ThetaEtaTransformationAndExpansion) (n s k : ℕ) (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hp : 20 ≤ p) (hT : admissibleParams p n s k)
    (hκ : IsTernaryThetaKernel n κ) (hρ : IsWeilRepresentation ρ) (modularFamily : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (hTheta16 : ∀ x, ⇑(modularFamily x) = fun τ => etaTwist κ s τ x) (x : Fin 3 → ZMod p) (γ : SL(2, ℤ)) (τ : ℍ)
    (μ : ℂ) :
    μ ^ k * ((modularFamily x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ = tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun y => μ ^ k * modularFamily y τ) x := by
  rw [theta_eta_slash_eq_sum hMod n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ, tensorAction, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma galois_eisenstein_theta_values (hGaloisCompat : ModularValueGaloisCompatibility) (k : ℕ) (weightThreeForms : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * weightThreeForms a τ = residueEisensteinSeries 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (weightThreeForms a)).coeff m) = (qExpansion p (weightThreeForms ![a 0, t * a 1])).coeff m)
    (weightFiveForms : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (hWeightFiveEq : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * weightFiveForms a τ = residueEisensteinSeries 5 a τ)
    (hGaloisAction4 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (weightFiveForms a)).coeff m) = (qExpansion p (weightFiveForms ![a 0, t * a 1])).coeff m)
    (modularFamily : (Fin 3 → ZMod p) → ModularForm (Gamma p) k)
    (hSlashMem : ∀ x (γ : SL(2, ℤ)), (modularFamily x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (modularFamily y : ℍ → ℂ)))
    (hIntAux3 : ∀ x m, ∃ c : ℤ, (qExpansion p (modularFamily x)).coeff m = c)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0) (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : IsScaledEisensteinPair c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (h6 : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * weightThreeForms b τ) =
        μ ^ 3 * weightThreeForms (scaleSecond2 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      (∀ b, σ (μ ^ 5 * weightFiveForms b τ) =
        μ ^ 5 * weightFiveForms (scaleSecond2 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ x, σ (μ ^ k * modularFamily x τ) = μ ^ k * ((modularFamily x : ℍ → ℂ) ∣[(k : ℤ)] γ) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p) → ℕ :=
    Sum.elim (fun _ => 3) (Sum.elim (fun _ => 5) fun _ => k)
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => weightThreeForms a
    | .inr (.inl a) => weightFiveForms a
    | .inr (.inr x) => modularFamily x
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) ⊕ (Fin 3 → ZMod p)) :=
    Equiv.sumCongr (scaleSecondEquiv t ht) (Equiv.sumCongr (scaleSecondEquiv t ht) (Equiv.refl _))
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := hGaloisCompat p _ wt G σ u hp1 (by rintro (a | a | x) <;> rfl) (by
    rintro (a | a | x) γ
    · refine Submodule.subset_span ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1),
        rfl, ?_⟩
      exact normalized_eisenstein_slash 3 weightThreeForms hg3 a γ
    · refine Submodule.subset_span ⟨.inr (.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)),
        rfl, ?_⟩
      exact normalized_eisenstein_slash 5 weightFiveForms hWeightFiveEq a γ
    · refine Submodule.span_mono ?_ (hSlashMem x γ)
      rintro _ ⟨y, rfl⟩
      exact ⟨.inr (.inr y), rfl, rfl⟩) (by
    rintro (a | a | x) m
    · exact hc3 σ t hζ a m
    · exact hGaloisAction4 σ t hζ a m
    · obtain ⟨c, hc⟩ := hIntAux3 x m
      change σ ((qExpansion p (modularFamily x)).coeff m) = (qExpansion p (modularFamily x)).coeff m
      rw [hc, map_intCast]) c₄ c₆ τ τ μ μ hM (by rw [h4, h6]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_, fun x => hγ (.inr (.inr x))⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (normalized_eisenstein_slash 3 weightThreeForms hg3 (scaleSecond2 t b) γ))
  · exact (hγ (.inr (.inl b))).trans
      (congrArg (fun f => μ ^ 5 * f τ) (normalized_eisenstein_slash 5 weightFiveForms hWeightFiveEq (scaleSecond2 t b) γ))

lemma weierstrassP_torsion_relation (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (weightThreeForms : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * weightThreeForms a τ = residueEisensteinSeries 3 a τ)
    (weightFiveForms : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (hWeightFiveEq : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * weightFiveForms a τ = residueEisensteinSeries 5 a τ) (a : Fin 2 → ZMod p)
    (hz : torsionPoint τ μ a ∉ (ScaledPeriods.scaledPeriodPair τ μ hμ).lattice)
    (hd : (ScaledPeriods.scaledPeriodPair τ μ hμ).derivWeierstrassP (torsionPoint τ μ a) ≠ 0) :
    (ScaledPeriods.scaledPeriodPair τ μ hμ).weierstrassP (torsionPoint τ μ a) * (μ ^ 3 * weightThreeForms (-a) τ) =
      -(p : ℂ) ^ 2 * (μ ^ 5 * weightFiveForms (-a) τ) ∧ μ ^ 3 * weightThreeForms (-a) τ ≠ 0 := by
  set L := ScaledPeriods.scaledPeriodPair τ μ hμ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : ∀ (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k),
      (∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = residueEisensteinSeries k a τ) →
      L.sumInvPow (torsionPoint τ μ a) k = (μ * p * Complex.I) ^ k * g (-a) τ := by
    intro k g hg
    rw [torsionPoint, ScaledPeriods.sum_inv_pow_torsion_eq_residue_sum]
    change (μ * p / (2 * Real.pi)) ^ k * residueEisensteinSeries k (-a) τ = _
    rw [← hg, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hrel := ScaledPeriods.weierstrassP_mul_sum_three_eq_five L _ hz hd
  have hSumInvNeZero : L.sumInvPow (torsionPoint τ μ a) 3 ≠ 0 := by
    intro h0
    apply hd
    rw [ScaledPeriods.deriv_weierstrassP_eq_two_mul_sum, h0, mul_zero]
  have hICube : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have hIFifth : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, Complex.I_sq]
    ring
  rw [hS 3 weightThreeForms hg3, hS 5 weightFiveForms hWeightFiveEq] at hrel
  rw [hS 3 weightThreeForms hg3] at hSumInvNeZero
  simp only [mul_pow, hICube, hIFifth] at hrel hSumInvNeZero
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 3 hp))
    linear_combination hrel
  · intro h0
    apply hSumInvNeZero
    linear_combination (-(p : ℂ) ^ 3 * Complex.I) * h0

lemma map_point_xRep_eq {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

lemma eq_or_eq_neg_of_xRep_eq {K : Type*} [Field K] {W : WeierstrassCurve K} (P Q : W.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hxy =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' hxy' =>
      have hx : x = x' := h
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        subst hy
        rfl

end ArithmeticResults.ThetaRealizationOfModularData

namespace ArithmeticResults

open ThetaRealizationOfModularData ThetaRealizationOfModularData.Torsion2 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

theorem theta_realization_of_modular_data : ThetaRealizationOfModularData := by
  intro hGaloisCompat hTorsionCard hTheta hUniformization hTorsionProd F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hκ hρ hM
  have hμ : μ ≠ 0 := hM.1
  have hp3 : 3 ≤ p := by omega
  have hkEven : Even k := by
    rcases hT.2.2 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have hTwoNeZero : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left hTwoNeZero
  obtain ⟨weightThreeForms, hg3, hc3⟩ := hTorsionCard p 3 le_rfl
  obtain ⟨weightFiveForms, hWeightFiveEq, hGaloisAction4⟩ := hTorsionCard p 5 (by norm_num)
  choose modularFamily hTheta16 hIntAux3 using fun x => ThetaModularForms.theta_lift_is_modular_form hTheta p n s k κ ρ hp hT hκ hρ x
  have hSlashMem : ∀ x (γ : SL(2, ℤ)), (modularFamily x : ℍ → ℂ) ∣[(k : ℤ)] γ ∈
      Submodule.span ℂ (Set.range fun y => (modularFamily y : ℍ → ℂ)) := by
    intro x γ
    rw [theta_eta_slash_eq_sum hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  set c4Image := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set c6Image := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hf : ∀ x, μ ^ k * modularFamily x τ ∈ Set.range ι := by
    intro x
    refine AutomorphismExtension.mem_range_of_finite_aut_orbit ι _ (Set.range fun g : SL(2, ZMod p) =>
      tensorAction ρ g (fun y => μ ^ k * modularFamily y τ) x) (Set.finite_range _) fun σ hσ => ?_
    obtain ⟨t, ht, hζ⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ
    obtain ⟨γ, -, -, hγ⟩ := galois_eisenstein_theta_values hGaloisCompat k weightThreeForms hg3 hc3 weightFiveForms hWeightFiveEq hGaloisAction4 modularFamily hSlashMem hIntAux3 σ t ht hζ c4Image c6Image τ μ hM
      (hσ _) (hσ _)
    exact ⟨_, (scaled_theta_slash_eq_tensor_action hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ τ μ).symm.trans (hγ x).symm⟩
  choose f hCompQuotient using hf
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine AutomorphismExtension.mem_range_of_finite_aut_orbit ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, hZeta⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let iotaAlg : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := ScaledPeriods.scaledPeriodPair τ μ hμ
  have hL : IsCompatiblePeriodPair (W.baseChange ℂ) L := by
    constructor
    · rw [ScaledPeriods.scaled_period_g2_eq]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = c4Image / 12
      rw [hM.2.1]
    · rw [ScaledPeriods.scaled_period_g3_eq]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = c6Image / 216
      rw [hM.2.2]
  obtain ⟨φ, hPhiProp, hKer, hx⟩ := hUniformization (W.baseChange ℂ) L hL
  set ψ := torsionPointHom (p := p) τ μ hμ φ hKer
  have hTorsion := torsion_point_hom_injective (p := p) τ μ hμ φ hKer
  obtain ⟨e', heSpec, -⟩ := hTorsionProd F W p hΔ hp3
  set pointMap := WeierstrassCurve.Affine.Point.map (W' := W) iotaAlg
  have hPointMapInj : Function.Injective pointMap := WeierstrassCurve.Affine.Point.map_injective iotaAlg
  have hrange : ∀ b, ∃ a, ψ a = pointMap (e' b) := fun b => AddMonoidHom.mem_range.1
    (mem_range_torsion_point_hom τ μ hμ φ hPhiProp hKer _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M hMapEq74 using hrange
  have hMAdd : ∀ b c, M (b + c) = M b + M c := fun b c =>
    hTorsion (by rw [map_add, hMapEq74, hMapEq74, hMapEq74, map_add, map_add])
  have hMInj : Function.Injective M := fun b c h => heSpec.1 (hPointMapInj (by rw [← hMapEq74, ← hMapEq74, h]))
  let mHom : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M hMAdd
  have hMb : Function.Bijective mHom := ⟨hMInj, Finite.injective_iff_surjective.1 hMInj⟩
  let mEquiv := AddEquiv.ofBijective mHom hMb
  let e : (Fin 2 → ZMod p) →+ GeometricPoints W := e'.comp mEquiv.symm.toAddMonoidHom
  have hPointMapE : ∀ a, pointMap (e a) = ψ a := by
    intro a
    change pointMap (e' (mEquiv.symm a)) = ψ a
    rw [← hMapEq74]
    congr 1
    exact mEquiv.apply_symm_apply a
  have he : IsTorsionBasis W p e := by
    refine ⟨heSpec.1.comp mEquiv.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := heSpec.2 T hT
    exact ⟨mEquiv b, by change e' (mEquiv.symm (mEquiv b)) = e' b; rw [mEquiv.symm_apply_apply]⟩
  have hPsiNeZero : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h => ha (hTorsion (h.trans (map_zero ψ).symm))
  have hNotLattice : ∀ a : Fin 2 → ZMod p, a ≠ 0 → torsionPoint τ μ a ∉ L.lattice := fun a ha h =>
    ha ((torsion_point_mem_lattice_iff_zero τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (torsionPoint τ μ a) ≠ 0 := by
    intro a ha h0
    have hTorsionEq := two_mul_mem_lattice_of_deriv_zero _ L hL φ hKer hx _ (hNotLattice a ha) h0
    apply ha (h2 a (hTorsion _))
    rw [map_add, map_zero]
    change φ (torsionPoint τ μ a) + φ (torsionPoint τ μ a) = 0
    rw [← map_add, ← two_mul, hKer]
    exact hTorsionEq
  have hXRep : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (torsionPoint τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (hNotLattice a ha)
  refine ⟨e, f, ζ, he, fun x => by rw [hCompQuotient, hTheta16], hZeta, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := AutomorphismExtension.extend_algebraic_closure_aut ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, hSigmaT⟩ := exists_galois_apply_stdAddChar_eq (p := p) σ'
  obtain ⟨γ, h3, h5, hθ⟩ := galois_eisenstein_theta_values hGaloisCompat k weightThreeForms hg3 hc3 weightFiveForms hWeightFiveEq hGaloisAction4 modularFamily hSlashMem hIntAux3 σ' t ht hSigmaT c4Image c6Image τ μ
    hM (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ with hG
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => scaleSecond2 t a ᵥ* G.1) fun a b => by rw [scaleSecond_add, Matrix.add_vecMul]
  have hAInj : Function.Injective A := fun a b h =>
    (scaleSecondEquiv t ht).injective (vec_mul_sl_injective G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, pointMap (galoisAction W σ P) = WeierstrassCurve.Affine.Point.map (W' := W) σA (pointMap P) := by
    intro P
    have hc : iotaAlg.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp iotaAlg := by
      ext y
      exact (hσ' y).symm
    simp only [galoisAction, pointMap, WeierstrassCurve.Affine.Point.map_map, hc]
  have hGaloisAct : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (hAInj (h.trans (map_zero A).symm))
    apply eq_or_eq_neg_of_xRep_eq
    · exact fun h => hPsiNeZero a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact hPsiNeZero _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [map_point_xRep_eq σA _ (hPsiNeZero a ha), hXRep a ha, hXRep _ hAa]
    obtain ⟨r1, -⟩ := weierstrassP_torsion_relation τ μ hμ weightThreeForms hg3 weightFiveForms hWeightFiveEq a (hNotLattice a ha) (hd a ha)
    obtain ⟨r2, hr2Spec⟩ := weierstrassP_torsion_relation τ μ hμ weightThreeForms hg3 weightFiveForms hWeightFiveEq (A a) (hNotLattice _ hAa) (hd _ hAa)
    have hnA : scaleSecond2 t (-a) ᵥ* G.1 = -A a := by
      rw [scaleSecond_neg, Matrix.neg_vecMul]
      rfl
    have hSigmaG3 : σ' (μ ^ 3 * weightThreeForms (-a) τ) = μ ^ 3 * weightThreeForms (-A a) τ := by rw [h3, hnA]
    have hSigmaG5 : σ' (μ ^ 5 * weightFiveForms (-a) τ) = μ ^ 5 * weightFiveForms (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (torsionPoint τ μ a)) = L.weierstrassP (torsionPoint τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, hSigmaG3, map_mul, map_neg, map_pow, map_natCast, hSigmaG5] at this
      exact mul_right_cancel₀ hr2Spec (this.trans r2.symm)
    change σ' (L.weierstrassP (torsionPoint τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (torsionPoint τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have hSigmaZeta : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', hZeta, hSigmaT, map_pow, hZeta, stdAddChar_eq_pow_val])
  have hfEq : (fun y => ι (f y)) = fun y => μ ^ k * modularFamily y τ := funext hCompQuotient
  rcases uniform_sign_of_pointwise_sign ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A) (hTorsion.comp hAInj) h2
      hGaloisAct with hpos | hneg
  · refine ⟨t, G, hSigmaZeta, fun a => hPointMapInj ?_, fun x => ?_⟩
    · rw [hcomm, hPointMapE, hPointMapE]
      exact hpos a
    · rw [← hσ', hCompQuotient, hθ x, hfEq, scaled_theta_slash_eq_tensor_action hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x γ τ μ]
  · have hMapNeg : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-γ) = -G := by
      ext i j
      simp [hG]
    refine ⟨t, -G, hSigmaZeta, fun a => hPointMapInj ?_, fun x => ?_⟩
    · rw [hcomm, hPointMapE, hPointMapE]
      refine (hneg a).trans ?_
      change -ψ (A a) = ψ (scaleSecond2 t a ᵥ* (-G).1)
      rw [← map_neg]
      congr 1
      change -(scaleSecond2 t a ᵥ* G.1) = scaleSecond2 t a ᵥ* (-G).1
      rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]
    · rw [← hσ', hCompQuotient, hθ x, ← slash_neg_eq_of_even _ k hkEven γ, hfEq,
        scaled_theta_slash_eq_tensor_action hTheta n s k κ ρ hp hT hκ hρ modularFamily hTheta16 x (-γ) τ μ, hMapNeg]

end ArithmeticResults
