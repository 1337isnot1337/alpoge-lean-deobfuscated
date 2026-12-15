/- Reading edition
Uses an invertible linear coordinate change to preserve irreducibility and field
generation, and establishes transcendence of the sheared coordinate under a monic
relation.
-/

import P.Arithmetic.M.MonicShearedPlanePolynomial
import P.Arithmetic.P.PlaneCurveFunctionFieldGenerators

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
open NumberField Polynomial IntermediateField Module PlaneModel2 D

def bivariateToMvPolynomial2 {R : Type} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem bivariateToNested_nestedToBivariate {R : Type} [CommRing R] (p : R[X][X]) : toBivariate4 (bivariateToMvPolynomial2 p) = p := by
  have h : (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]).comp bivariateToMvPolynomial2 = RingHom.id _ := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [bivariateToMvPolynomial2]
  exact DFunLike.congr_fun h p

variable {K : Type} [Field K] [NumberField K]

theorem aeval_nestedToBivariate_map {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (f : 𝓞 K →+* AlgNumbers) (g : (𝓞 K)[X][X]) (Q : Fin 2 → Ω) :
    MvPolynomial.aeval Q (bivariateToMvPolynomial2 (g.map (mapRingHom f))) = g.eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp f) (Q 0)) (Q 1) := by
  have h : (MvPolynomial.aeval Q).toRingHom.comp (bivariateToMvPolynomial2.comp (mapRingHom (mapRingHom f))) =
      eval₂RingHom (eval₂RingHom ((algebraMap AlgNumbers Ω).comp f) (Q 0)) (Q 1) := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [bivariateToMvPolynomial2]
  exact DFunLike.congr_fun h g

def shearScaleAlgEquiv (κ : ℕ) (A : AlgNumbers) (hA : A ≠ 0) : MvPolynomial (Fin 2) AlgNumbers ≃ₐ[AlgNumbers] MvPolynomial (Fin 2) AlgNumbers :=
  have hCMulInv : (MvPolynomial.C A * MvPolynomial.C A⁻¹ : MvPolynomial (Fin 2) AlgNumbers) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hA, map_one]
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + (κ : MvPolynomial (Fin 2) AlgNumbers) * MvPolynomial.C A⁻¹ * MvPolynomial.X 1,
      MvPolynomial.C A⁻¹ * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - (κ : MvPolynomial (Fin 2) AlgNumbers) * MvPolynomial.X 1,
      MvPolynomial.C A * MvPolynomial.X 1])
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        ring
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) AlgNumbers) * hCMulInv)
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        linear_combination ((κ : MvPolynomial (Fin 2) AlgNumbers) * MvPolynomial.X 1) * hCMulInv
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) AlgNumbers) * hCMulInv)

theorem irreducible_sheared_polynomial (f : 𝓞 K →+* AlgNumbers) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (N κ : ℕ) (hN : 1 ≤ N)
    (hG : G₀.totalDegree ≤ N) (hA : f ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) ≠ 0)
    (hirr : Irreducible (MvPolynomial.map f G₀)) :
    Irreducible (bivariateToMvPolynomial2 ((shearMatrix G₀ N ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) := by
  set A := f ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) with hADef
  have heq : bivariateToMvPolynomial2 ((shearMatrix G₀ N ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f)) =
      MvPolynomial.C (A ^ (N - 1)) * shearScaleAlgEquiv κ A hA (MvPolynomial.map f G₀) := by
    refine MvPolynomial.funext fun P ↦ ?_
    have h1 : MvPolynomial.eval P (bivariateToMvPolynomial2 ((shearMatrix G₀ N ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) =
        (shearMatrix G₀ N ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) κ).eval₂ (eval₂RingHom f (P 0)) (P 1) :=
      aeval_nestedToBivariate_map (Ω := AlgNumbers) f (shearMatrix G₀ N ((topDegreeSpecialization G₀ N).eval (κ : 𝓞 K)) κ) P
    rw [h1, map_mul, MvPolynomial.eval_C]
    have h2 := eval_sheared_polynomial f G₀ N (κ : 𝓞 K) hN hG (P 0) (A⁻¹ * P 1)
    rw [← hADef, mul_inv_cancel_left₀ hA] at h2
    have h3 : MvPolynomial.eval P (shearScaleAlgEquiv κ A hA (MvPolynomial.map f G₀)) =
        MvPolynomial.eval₂ f ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] G₀ := by
      have h4 : (MvPolynomial.eval P).comp (shearScaleAlgEquiv κ A hA : MvPolynomial (Fin 2) AlgNumbers →ₐ[AlgNumbers] _).toRingHom =
          MvPolynomial.eval ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
        · simp [shearScaleAlgEquiv]
        · fin_cases j
          · simp [shearScaleAlgEquiv]
            ring
          · simp [shearScaleAlgEquiv]
      have h5 := DFunLike.congr_fun h4 (MvPolynomial.map f G₀)
      simp only [RingHom.coe_comp, Function.comp_apply] at h5
      rw [MvPolynomial.eval_map] at h5
      exact h5
    rw [h3]
    have hNN : A ^ N = A * A ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hNN, mul_assoc] at h2
    exact mul_left_cancel₀ hA h2
  rw [heq]
  refine (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hA)).map MvPolynomial.C)).mpr ?_
  exact (MulEquiv.irreducible_iff (shearScaleAlgEquiv κ A hA)).mpr hirr

theorem transcendental_shear_of_monic_relation {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (f : 𝓞 K →+* AlgNumbers) (g : (𝓞 K)[X][X])
    (hMonic106 : g.Monic) (x y : Ω) (A : AlgNumbers) (hA : A ≠ 0) (κ : ℕ) (hx : Transcendental AlgNumbers x)
    (hValEq14 : g.eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp f) (x - κ * y)) (algebraMap AlgNumbers Ω A * y) = 0) :
    Transcendental AlgNumbers (x - κ * y) := by
  intro halg
  have hint : IsIntegral AlgNumbers (x - κ * y) := halg.isIntegral
  haveI := IntermediateField.isAlgebraic_adjoin_simple hint
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic AlgNumbers⟮x - κ * y⟯
  have hmem : x - κ * y ∈ (⊥ : IntermediateField AlgNumbers Ω) := hbot ▸ IntermediateField.mem_adjoin_simple_self AlgNumbers _
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hcomp : ((algebraMap AlgNumbers Ω).comp (evalRingHom b)).comp (mapRingHom f) =
      eval₂RingHom ((algebraMap AlgNumbers Ω).comp f) (x - κ * y) := by
    refine ringHom_ext (fun r ↦ ?_) ?_ <;> simp [← hb]
  have hq : ((g.map (mapRingHom f)).map (evalRingHom b)).Monic := (hMonic106.map _).map _
  have hqz : aeval (algebraMap AlgNumbers Ω A * y) ((g.map (mapRingHom f)).map (evalRingHom b)) = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hValEq14
  have h1 : IsAlgebraic AlgNumbers (algebraMap AlgNumbers Ω A * y) := ⟨_, hq.ne_zero, hqz⟩
  have hy : IsIntegral AlgNumbers y := by
    have h := (isIntegral_algebraMap (R := AlgNumbers) (A := Ω) (x := A⁻¹)).mul h1.isIntegral
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  apply hx
  have hxe : x = algebraMap AlgNumbers Ω b + algebraMap AlgNumbers Ω (κ : AlgNumbers) * y := by rw [hb, map_natCast]; ring
  rw [hxe]
  exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hy)).isAlgebraic

theorem adjoin_sheared_pair_eq_top {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (x y : Ω) (A : AlgNumbers) (hA : A ≠ 0) (κ : ℕ)
    (hgen : AlgNumbers⟮x, y⟯ = ⊤) : AlgNumbers⟮x - κ * y, algebraMap AlgNumbers Ω A * y⟯ = ⊤ := by
  set L := AlgNumbers⟮x - κ * y, algebraMap AlgNumbers Ω A * y⟯
  have ht : x - κ * y ∈ L := subset_adjoin _ _ (by simp)
  have hay : algebraMap AlgNumbers Ω A * y ∈ L := subset_adjoin _ _ (by simp)
  have hyL : y ∈ L := by
    have h := mul_mem (IntermediateField.algebraMap_mem L A⁻¹) hay
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  have hxL : x ∈ L := by
    have h := add_mem ht (mul_mem (IntermediateField.natCast_mem L κ) hyL)
    rwa [sub_add_cancel] at h
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

end ArithmeticCore.EffectiveDiophantineBounds.boundedShearedPlaneModel
