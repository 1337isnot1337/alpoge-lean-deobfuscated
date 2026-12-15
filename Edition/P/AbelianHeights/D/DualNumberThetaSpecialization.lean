/- Reading edition
Defines evaluation of theta function algebra elements into dual numbers, recording a value
and a directional derivative, and uses it to show complex points of the cone
specialization exist.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.AbelianHeights.T.TangentVanishingAndSymmetricPairing
public import P.AbelianHeights.H.HomogeneousFractionsAndThetaCones
public import P.AbelianHeights.S.SiegelChartThetaJacobians
public import P.AbelianHeights.E.EvenThetaProductRadicalMembership

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial TrivSqZeroExt Complex ArithmeticCore.HeightUnderFieldExtension

namespace ThetaConeTangentParametrization

variable {g M : ℕ}

def dualNumberEvalHom (p : siegelChartOpen g) (t : ExtendedSymmetricIndex g → ℂ) : SiegelChartAlgebra g →+* DualNumber ℂ where
  toFun F := inl (holomorphicAlgebra.value2 p F) + inr (holomorphicAlgebra.value2 p (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) t F))
  map_one' := by ext <;> simp
  map_mul' F G := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' F G := by ext <;> simp

theorem normalizedEvaluation_fst (p : siegelChartOpen g) (t : ExtendedSymmetricIndex g → ℂ) (F : SiegelChartAlgebra g) :
    (dualNumberEvalHom p t F).fst = holomorphicAlgebra.value2 p F := by
  simp [dualNumberEvalHom]

theorem normalizedEvaluation_snd (p : siegelChartOpen g) (t : ExtendedSymmetricIndex g → ℂ) (F : SiegelChartAlgebra g) :
    (dualNumberEvalHom p t F).snd = holomorphicAlgebra.value2 p (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) t F) := by
  simp [dualNumberEvalHom]

theorem theta_derivative_single_eval (p : siegelChartOpen g) (c : ThetaCharacteristic g M) (t : ExtendedSymmetricIndex g) :
    holomorphicAlgebra.value2 p (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M c)) =
      t.elim (thetaConstant M (symmetricMatrixOfCoordinates p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * weightedThetaSeries2 {q.1.1, q.1.2} M (symmetricMatrixOfCoordinates p.1) 0 c := by
  rw [thetaGenerator, Derivation.leibniz, deriv_scaleCoordinate]
  cases t with
  | none =>
    rw [scaleDeriv_derivedTheta_eq_zero, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates p.1) 0 c = thetaConstant M (symmetricMatrixOfCoordinates p.1) c
    rw [thetaConstant, theta_eq_weightedTheta_zero]
  | some q =>
    rw [periodDeriv_derivedTheta_eq_heat, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * weightedThetaSeries2 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (symmetricMatrixOfCoordinates p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * weightedThetaSeries2 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (symmetricMatrixOfCoordinates p.1) 0 c
    ring

end ThetaConeTangentParametrization

open ThetaConeTangentParametrization in
public theorem specialization_exists : ThetaConeTangentParametrization := by
  classical
  rintro g M T τ κ hτ hκ ⟨E₀, hE0⟩
  obtain ⟨p₀, hPoint7, hPointValue⟩ := exists_siegelChart_point hτ κ
  have hθ : ∀ c, holomorphicAlgebra.value2 p₀ (thetaGenerator M c) = κ * thetaConstant M τ c := fun c => by
    rw [← hPoint7, ← hPointValue]
    exact scaledThetaConstant_apply M c p₀
  obtain ⟨hTauData, ⟨α₀, hα₀⟩, ⟨f₀, hf₀⟩, hTauProp⟩ := T.vanishing3 τ hτ
  obtain ⟨k, _, _, -, -, hdvd⟩ := T.hDeltaDivisors α₀
  have hChNeZero : aeval (T.cone.thetaPoint T.thetaEquiv T.value τ) (T.ch k) ≠ 0 := by
    intro h0
    apply hα₀
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [h0]
  obtain ⟨n, -, hn⟩ := T.hChExpansion k
  have hProdEq : ∀ σ, ((selectedThetaProduct M σ).1 : SiegelChartAlgebra g) = ∏ s, thetaGenerator M (σ s) := fun σ => by
    simp [selectedThetaProduct]
  obtain ⟨relPoly, hPolyEq⟩ : ∃ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      P = ∑ σ, C (n σ) * ∏ s, X (Sum.inl (T.thetaEquiv.symm (σ s))) := ⟨_, rfl⟩
  have hRhoEq4 : T.ρ relPoly = T.ρ (T.ch k) := by
    rw [hn, hPolyEq, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, hProdEq, map_prod]
    congr 1
    · exact eq_intCast (T.ρ.comp C) (n σ)
    · exact Finset.prod_congr rfl fun s _ => by rw [T.hRhoX2, Equiv.apply_symm_apply]
  have hMemIdeal : T.ch k - relPoly ∈ T.cone.I := by
    rw [← T.hRhoDef4, RingHom.mem_ker, map_sub, hRhoEq4, sub_self]
  have hZeroLocus : ∀ y : T.cone.θ ⊕ T.cone.η → ℂ, (∀ G ∈ T.cone.I, aeval y G = 0) →
      aeval y (T.ch k) = ∑ σ, (n σ : ℂ) * ∏ s, y (Sum.inl (T.thetaEquiv.symm (σ s))) := by
    intro y hy
    have h := hy _ hMemIdeal
    rw [map_sub, sub_eq_zero] at h
    rw [h, hPolyEq]
    simp
  have hS : (∑ σ, (n σ : ℂ) * ∏ s, thetaConstant M τ (σ s)) ≠ 0 := by
    rw [hZeroLocus _ hTauData] at hChNeZero
    simpa [Cone.thetaPoint, Cone.thetaConePoint] using hChNeZero
  obtain ⟨h, hDef⟩ : ∃ h : SiegelChartAlgebra g, h = ∑ σ, (n σ : SiegelChartAlgebra g) * ∏ s, thetaGenerator M (σ s) := ⟨_, rfl⟩
  have hh : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) h = T.ρ (T.ch k) := by
    rw [hn, hDef, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, hProdEq]
  have hValueEq : holomorphicAlgebra.value2 p₀ h =
      κ ^ Fintype.card (ThetaCharacteristic g 2) * ∑ σ, (n σ : ℂ) * ∏ s, thetaConstant M τ (σ s) := by
    rw [hDef, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hValueNeZero : holomorphicAlgebra.value2 p₀ h ≠ 0 := by
    rw [hValueEq]
    exact mul_ne_zero (pow_ne_zero _ hκ) hS
  have hρ : ∀ G, ∃ (m : ℕ) (F : SiegelChartAlgebra g), T.ρ G * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) h ^ m =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F := by
    intro G
    obtain ⟨m, F, -, hF⟩ := T.reduceExists G k
    exact ⟨m, F, by rw [hh]; exact hF⟩
  obtain ⟨Φ₀, hPhiExt⟩ := exists_ringHom_extend_localization T.ρ h hρ (holomorphicAlgebra.value2 p₀).toRingHom
    (isUnit_iff_ne_zero.2 hValueNeZero)
  have hPhiCompat : ∀ G F, T.ρ G = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F → Φ₀ G = holomorphicAlgebra.value2 p₀ F := by
    intro G F hG
    simpa using hPhiExt G 0 F (by simpa using hG)
  let x : T.cone.θ ⊕ T.cone.η → ℂ := fun l => Φ₀ (X l)
  have hxDef : ∀ l, x l = Φ₀ (X l) := fun _ => rfl
  have hx : ∀ G, aeval x G = Φ₀ G := by
    intro G
    have h1 : (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom = Φ₀ :=
      MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun
        (RingHom.ext_int (((aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom).comp C)
          (Φ₀.comp C)) z) (fun l => by simp [hxDef])
    exact RingHom.congr_fun h1 G
  have hRhoIdeal : ∀ G ∈ T.cone.I, T.ρ G = 0 := fun G hG => by
    rw [← RingHom.mem_ker, T.hRhoDef4]
    exact hG
  have hxI : ∀ G ∈ T.cone.I, aeval x G = 0 := by
    intro G hG
    rw [hx, hPhiCompat G 0 (by rw [hRhoIdeal G hG, map_zero]), map_zero]
  have hxInl : ∀ a, x (Sum.inl a) = κ * thetaConstant M τ (T.thetaEquiv a) := fun a => by
    rw [hxDef, hPhiCompat _ _ (T.hRhoX2 a), hθ]
  have hRootEval : aeval x T.root = thetaRootOfUnity M := by
    rw [hx, hPhiCompat _ (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M))
      (by rw [T.hRhoRoot, IsScalarTower.algebraMap_apply ℂ (SiegelChartAlgebra g) (FunctionField3 g)]), AlgHom.commutes]
    rfl
  have hxW : ∀ f, aeval x (T.cone.W f) = T.c * κ ^ thetaFrameExponent g * thetaFrameDeterminant M τ (T.frameEquiv f) := by
    intro f
    rw [hx, hPhiCompat _ ((T.c : SiegelChartAlgebra g) * frameJacobianForm M (T.frameEquiv f)) (by rw [T.hWEvaluation, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show holomorphicAlgebra.value2 p₀ (frameJacobianForm M (T.frameEquiv f)) =
        p₀.1 none ^ thetaFrameExponent g * thetaFrameDeterminant M (symmetricMatrixOfCoordinates p₀.1) (T.frameEquiv f) from
      frameJacobianForm_apply M (T.frameEquiv f) p₀, hPoint7, hPointValue]
    ring
  have hxD : ∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * gradientThetaDet M τ E := by
    intro E
    rw [hx, hPhiCompat _ ((T.c : SiegelChartAlgebra g) * scaledGradientDet M E) (by rw [T.hD4, map_mul, map_natCast]),
      map_mul, map_natCast]
    rw [show holomorphicAlgebra.value2 p₀ (scaledGradientDet M E) =
        p₀.1 none ^ (g + 2) * gradientThetaDet M (symmetricMatrixOfCoordinates p₀.1) E from scaledGradientDet_apply M E p₀,
      hPoint7, hPointValue]
    ring
  have hJ₀ : thetaFrameDeterminant M τ (T.frameEquiv f₀) ≠ 0 := by
    intro h0
    apply hf₀
    rw [hTauProp f₀, h0, mul_zero]
  have hc : (T.c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 T.hCPos9.ne'
  have hWNeZero : aeval x (T.cone.W f₀) ≠ 0 := by
    rw [hxW]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hJ₀
  have hDNeZero : aeval x (T.D E₀) ≠ 0 := by
    rw [hxD]
    exact mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ hκ)) hE0
  have hxk : aeval x (T.ch k) ≠ 0 := by
    rw [hx, hPhiCompat _ h hh.symm]
    exact hValueNeZero
  have hN : aeval x (C (T.N₀ : ℤ) * T.ch k) ≠ 0 := by
    rw [map_mul]
    refine mul_ne_zero ?_ hxk
    simpa using T.hNPos17.ne'
  have hΔ : ∃ α, aeval x (T.cone.Δ α) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hle : T.cone.I ⊔ Ideal.span (Set.range T.cone.Δ) ≤
        RingHom.ker (aeval x : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] ℂ).toRingHom := by
      refine sup_le (fun G hG => RingHom.mem_ker.2 (hxI G hG)) (Ideal.span_le.2 ?_)
      rintro _ ⟨α, rfl⟩
      exact RingHom.mem_ker.2 (hno α)
    obtain ⟨m, hm⟩ := T.radicalMem k f₀ E₀
    have h0 := RingHom.mem_ker.1 (hle hm)
    rw [map_pow] at h0
    have h1 : aeval x (C (T.N₀ : ℤ) * T.ch k * T.D E₀ * T.cone.W f₀) = 0 := IsNilpotent.eq_zero ⟨m, h0⟩
    exact (mul_ne_zero (mul_ne_zero hN hDNeZero) hWNeZero) (by simpa only [map_mul] using h1)
  have hTangent : ∀ t : ExtendedSymmetricIndex g, ∃ V : T.cone.θ ⊕ T.cone.η → ℂ, ConePolynomialData.IsConeTangent T.cone x V ∧
      ∀ a, V (Sum.inl a) = holomorphicAlgebra.value2 p₀
        (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M (T.thetaEquiv a))) := by
    intro t
    have hu : IsUnit (dualNumberEvalHom p₀ (Pi.single t 1) h) := by
      rw [isUnit_iff_isUnit_fst, normalizedEvaluation_fst]
      exact isUnit_iff_ne_zero.2 hValueNeZero
    obtain ⟨Φ, hΦ⟩ := exists_ringHom_extend_localization T.ρ h hρ (dualNumberEvalHom p₀ (Pi.single t 1)) hu
    have hfst : ∀ G, (Φ G).fst = Φ₀ G := by
      intro G
      obtain ⟨m, F, hF⟩ := hρ G
      have h1 := congrArg TrivSqZeroExt.fst (hΦ G m F hF)
      have h2 := hPhiExt G m F hF
      rw [fst_mul, fst_pow, normalizedEvaluation_fst, normalizedEvaluation_fst] at h1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      exact mul_right_cancel₀ (pow_ne_zero m hValueNeZero) (h1.trans h2.symm)
    let V : T.cone.θ ⊕ T.cone.η → ℂ := fun l => (Φ (X l)).snd
    have hPhiFormula : ∀ G, Φ G = inl (aeval x G) + inr (∑ l, V l * aeval x (pderiv l G)) := by
      intro G
      rw [← aeval_dualNumber]
      have h1 : (aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom = Φ := by
        refine MvPolynomial.ringHom_ext (fun z => RingHom.congr_fun (RingHom.ext_int
          (((aeval fun l => (inl (x l) + inr (V l) : DualNumber ℂ)).toRingHom).comp C) (Φ.comp C)) z)
          (fun l => ?_)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        ext
        · simp [hxDef, hfst]
        · simp [V]
      exact (RingHom.congr_fun h1 G).symm
    refine ⟨V, ?_, fun a => ?_⟩
    · intro G hG
      have h1 := hΦ G 0 0 (by rw [hRhoIdeal G hG, zero_mul, map_zero])
      rw [pow_zero, mul_one, map_zero, hPhiFormula] at h1
      simpa using congrArg TrivSqZeroExt.snd h1
    · have h1 := hΦ (X (Sum.inl a)) 0 _ (by rw [pow_zero, mul_one]; exact T.hRhoX2 a)
      rw [pow_zero, mul_one] at h1
      rw [show V (Sum.inl a) = (Φ (X (Sum.inl a))).snd from rfl, h1, normalizedEvaluation_snd]
  choose V hV6 hOptionEq using hTangent
  let φ : Option (SymmetricIndex g) → T.cone.θ ⊕ T.cone.η := fun s => Sum.inl (T.thetaEquiv.symm (T.frameEquiv f₀ s))
  let A : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ := Matrix.of fun s t => V t (φ s)
  have hA : A.det ≠ 0 := by
    have h1 : A.det = holomorphicAlgebra.value2 p₀ (holomorphicAlgebra.jacobianDet6 fun s => thetaGenerator M (T.frameEquiv f₀ s)) := by
      rw [holomorphicAlgebra.jacobianDet6, AlgHom.map_det]
      congr 1
      ext s t
      simp [A, φ, hOptionEq]
    have h2 := frameJacobianForm_apply M (T.frameEquiv f₀) p₀
    change holomorphicAlgebra.value2 p₀ (frameJacobianForm M (T.frameEquiv f₀)) = _ at h2
    rw [hPoint7, hPointValue, frameJacobianForm, normalizedJacobian, map_smul, map_mul] at h2
    rw [h1]
    intro h0
    rw [h0, mul_zero, smul_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hκ) hJ₀ h2.symm
  have hWNotMem : T.cone.W f₀ ∉ T.cone.I := fun hmem => hWNeZero (hxI _ hmem)
  let auxConstr := T.polynomialJacobianCoords T.N₀ dvd_rfl k f₀ hWNotMem
  refine ⟨x, hxI, hxInl, hRootEval, hxW, hxD, hΔ, fun v hv2 => ?_⟩
  let y : Option (SymmetricIndex g) → ℂ := fun s => v (φ s)
  let cf : Option (SymmetricIndex g) → ℂ := Matrix.mulVec A⁻¹ y
  let w : T.cone.θ ⊕ T.cone.η → ℂ := fun l => v l - ∑ t, cf t * V t l
  have hw : ConePolynomialData.IsConeTangent T.cone x w := by
    intro G hG
    have h1 : ∑ l, w l * aeval x (pderiv l G) =
        ∑ l, v l * aeval x (pderiv l G) - ∑ t, cf t * ∑ l, V t l * aeval x (pderiv l G) := by
      simp only [w, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hv2 G hG]
    simp [hV6 _ G hG]
  have hMulVec : Matrix.mulVec A cf = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  have hwZero : ∀ s, w (φ s) = 0 := by
    intro s
    have h2 := congrFun hMulVec s
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at h2
    show v (φ s) - _ = 0
    rw [sub_eq_zero, show v (φ s) = y s from rfl, ← h2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hw0 := tangent_eq_zero_of_jacobian x w hxI hw (C (T.N₀ : ℤ) * T.ch k) (T.cone.W f₀) hN hWNeZero φ auxConstr hwZero
  have hv' : ∀ l, v l = ∑ t, cf t * V t l := fun l => sub_eq_zero.1 (congrFun hw0 l)
  refine ⟨cf none / κ, ∑ q, (cf (some q) * κ * (2 * Real.pi * I) / 2) • symmetricDirection q,
    isSymm_sum_symmetricDirection _, fun a => ?_⟩
  have hsum := sum_symmetricDirection_pairing (fun q => cf (some q) * κ * (2 * Real.pi * I))
    (fun j k => weightedThetaSeries2 {j, k} M τ 0 (T.thetaEquiv a)) (fun j k => by rw [Multiset.pair_comm])
  rw [hsum, hv', Fintype.sum_option, hxInl]
  simp only [hOptionEq, theta_derivative_single_eval, Option.elim_none, Option.elim_some, hPoint7, hPointValue]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun _ _ => by ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
