/- Reading edition
Evaluates polynomials over a subfield at shifted points a + w and sends the rational
function field into germs at 0 using algebraic independence. It then builds analytic
deformations of algebraic points that preserve every polynomial relation.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.BinaryPolynomial2.ProjectiveVarieties2
open Filter Topology MvPolynomial

variable {n : ℕ} (K : Subfield ℂ) (a : Fin n → ℂ)

abbrev Frame2 (n : ℕ) (K : Subfield ℂ) := FractionRing (MvPolynomial (Fin n) K)

def evalShifted2 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : ℂ := eval₂ K.subtype (fun i => a i + w i) p

def shiftedEvalHom (w : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ := eval₂Hom K.subtype (fun i => a i + w i)

theorem shiftedEvalHom_apply (w : Fin n → ℂ) (p : MvPolynomial (Fin n) K) : shiftedEvalHom K a w p = evalShifted2 K a p w := rfl

theorem shiftedEval_zero (p : MvPolynomial (Fin n) K) : evalShifted2 K a p 0 = aeval a p := by
  show eval₂ K.subtype (fun i => a i + 0) p = eval₂ (algebraMap K ℂ) a p
  simp only [add_zero]; rfl

theorem continuous_shiftedEval (p : MvPolynomial (Fin n) K) : Continuous (evalShifted2 K a p) := by
  have e : evalShifted2 K a p = (fun v => eval v (map K.subtype p)) ∘ (fun w => a + w) := by
    funext w; simp only [Function.comp, eval_map]; rfl
  rw [e]; exact (continuous_eval _).comp (continuous_const.add continuous_id)

theorem analyticAt_shiftedEval (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : AnalyticAt ℂ (evalShifted2 K a p) w := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : evalShifted2 K a (C c) = fun _ => (c : ℂ) := funext fun w => by simp [evalShifted2]
    rw [e]; exact analyticAt_const
  | add p q hp hq =>
    have e : evalShifted2 K a (p + q) = fun w => evalShifted2 K a p w + evalShifted2 K a q w := funext fun w => by simp [evalShifted2]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : evalShifted2 K a (p * X i) = fun w => evalShifted2 K a p w * (a i + w i) := funext fun w => by simp [evalShifted2]
    rw [e]
    exact hp.mul (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt w))

def germEvalHom : MvPolynomial (Fin n) K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => shiftedEvalHom K a w)

theorem germHom_apply (p : MvPolynomial (Fin n) K) : germEvalHom K a p = ((evalShifted2 K a p : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

variable {K a}

theorem shiftedEval_zero_ne_zero (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : evalShifted2 K a p 0 ≠ 0 := by
  rw [shiftedEval_zero]; intro h; exact hp (hind (by rw [h, map_zero]))

theorem isUnit_germHom (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : IsUnit (germEvalHom K a p) := by
  have hNeNear : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), evalShifted2 K a p w ≠ 0 := (continuous_shiftedEval K a p).continuousAt.eventually_ne (shiftedEval_zero_ne_zero hind hp)
  refine isUnit_iff_exists_inv.2 ⟨((fun w => (evalShifted2 K a p w)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ), ?_⟩
  rw [germHom_apply, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [hNeNear] with w hw
  simp [hw]

def spec (hind : AlgebraicIndependent K a) : Frame2 n K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K)) (g := germEvalHom K a)
    fun y => isUnit_germHom hind (nonZeroDivisors.ne_zero y.2)

theorem spec_algebraMap (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    spec hind (algebraMap _ _ p) = germEvalHom K a p := IsLocalization.lift_eq _ _

def specializationHom (hind : AlgebraicIndependent K a) : Frame2 n K →+* ℂ :=
  (IntermediateField.val _).toRingHom.comp hind.aevalEquivField.toRingEquiv.toRingHom

theorem fieldEval_algebraMap (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    specializationHom hind (algebraMap _ _ p) = aeval a p := hind.aevalEquivField_algebraMap_apply_coe p

theorem rep (hind : AlgebraicIndependent K a) (t : Frame2 n K) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = specializationHom hind t ∧ spec hind t = ↑f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) t
  have hs : (s : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h0 := shiftedEval_zero_ne_zero hind hs
  have hNeNear := (continuous_shiftedEval K a s).continuousAt.eventually_ne h0
  have key := IsLocalization.mk'_spec (Frame2 n K) p s
  refine ⟨fun w => evalShifted2 K a p w / evalShifted2 K a s w, (analyticAt_shiftedEval K a p 0).div (analyticAt_shiftedEval K a s 0) h0, ?_, ?_⟩
  · have h1 := congrArg (specializationHom hind) key
    rw [map_mul, fieldEval_algebraMap, fieldEval_algebraMap] at h1
    show evalShifted2 K a p 0 / evalShifted2 K a s 0 = _
    rw [shiftedEval_zero] at h0 ⊢; rw [shiftedEval_zero]
    exact (eq_div_of_mul_eq h0 h1).symm
  · have h1 := congrArg (spec hind) key
    rw [map_mul, spec_algebraMap, spec_algebraMap] at h1
    have h2 : ((fun w => evalShifted2 K a p w / evalShifted2 K a s w : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * germEvalHom K a s = germEvalHom K a p := by
      rw [germHom_apply, germHom_apply, ← Germ.coe_mul, Germ.coe_eq]
      filter_upwards [hNeNear] with w hw
      simp [hw]
    exact (isUnit_germHom hind hs).mul_left_inj.1 (h1.trans h2.symm)

theorem spec_comp_algebraMap (hind : AlgebraicIndependent K a) :
    (spec hind).comp (algebraMap (MvPolynomial (Fin n) K) (Frame2 n K)) = germEvalHom K a := IsLocalization.lift_comp _

variable (K a) in
def polyGermEvalHom (y : (Fin n → ℂ) → ℂ) : Polynomial (MvPolynomial (Fin n) K) →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => (Polynomial.evalRingHom (y w)).comp (Polynomial.mapRingHom (shiftedEvalHom K a w)))

theorem eval2RingHom_germHom_eq (y : (Fin n → ℂ) → ℂ) :
    Polynomial.eval₂RingHom (germEvalHom K a) (y : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = polyGermEvalHom K a y := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    show ((fun w => shiftedEvalHom K a w c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (shiftedEvalHom K a w) (Polynomial.C c)) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (shiftedEvalHom K a w) Polynomial.X) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp

theorem exists_analytic_deformation_of_algebraic (hExists21 : Siegel2.AnalyticUniformization.ArithmeticComputability) {κ : Type} [Fintype κ] (x : κ → ℂ) (j : Fin n → κ) (ha : ∀ i, x (j i) = a i)
    (hind : AlgebraicIndependent K a)
    (halg : ∀ k, ∃ P : Polynomial (Frame2 n K), P ≠ 0 ∧ P.eval₂ (specializationHom hind) (x k) = 0) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 →
        ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  letI : Algebra (Frame2 n K) ℂ := (specializationHom hind).toAlgebra
  have hAlgMapEnergy : algebraMap (Frame2 n K) ℂ = specializationHom hind := rfl
  haveI : CharZero (Frame2 n K) := RingHom.charZero (specializationHom hind)
  have hint : ∀ k, IsIntegral (Frame2 n K) (x k) := fun k => by
    obtain ⟨P, hP, h⟩ := halg k
    exact IsAlgebraic.isIntegral (show IsAlgebraic (Frame2 n K) (x k) from ⟨P, hP, by rw [Polynomial.aeval_def]; exact h⟩)
  set E := IntermediateField.adjoin (Frame2 n K) (Set.range x) with hE
  haveI : FiniteDimensional (Frame2 n K) E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact hint k)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (Frame2 n K) E
  set α' : ℂ := (α : ℂ) with hα'
  have hAlphaIntegral : IsIntegral (Frame2 n K) α := IsIntegral.of_finite (Frame2 n K) α
  have hAlphaPrimeInt : IsIntegral (Frame2 n K) α' := hAlphaIntegral.map (IntermediateField.val E)
  have hR : ∀ k, ∃ liftPoly7 : Polynomial (Frame2 n K), Polynomial.aeval α' liftPoly7 = x k := by
    intro k
    have hk : (⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ : E) ∈
        IntermediateField.adjoin (Frame2 n K) ({α} : Set E) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      hAlphaIntegral.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨liftPoly7, hkSpec⟩ := hk
    refine ⟨liftPoly7, ?_⟩
    have h2 := congrArg (fun z : E => (z : ℂ)) hkSpec
    simp only at h2
    rw [← h2]
    exact Polynomial.aeval_algHom_apply (IntermediateField.val E) α liftPoly7
  choose R hR using hR
  set m := minpoly (Frame2 n K) α' with hm
  have hsep : m.Separable := (minpoly.irreducible hAlphaPrimeInt).separable
  have hAevalMin : Polynomial.aeval α' m = 0 := minpoly.aeval _ _
  have hdm : Polynomial.aeval α' (Polynomial.derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero hAevalMin
  obtain ⟨b, hbMem, hNormSpec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin n) K)) m
  set normPoly := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) K)) m with hMBound2
  have hbNe : b ≠ 0 := nonZeroDivisors.ne_zero hbMem
  have hMapEq : normPoly.map (algebraMap _ (Frame2 n K)) = Polynomial.C (algebraMap _ (Frame2 n K) b) * m := by
    rw [hNormSpec, ← algebraMap_smul (Frame2 n K) b m, Polynomial.smul_eq_C_mul]
  let sh : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom (MvPolynomial.C.comp K.subtype) fun i => MvPolynomial.C (a i) + MvPolynomial.X i
  have hEvalComp : ∀ w, (MvPolynomial.eval w).comp sh = shiftedEvalHom K a w := by
    intro w
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sh, shiftedEvalHom]
    · simp [sh, shiftedEvalHom]
  set mt := normPoly.map sh with hmt
  have hNeNear : ∀ w y, Siegel2.AnalyticUniformization.polyEvalAt mt w y = (normPoly.map (shiftedEvalHom K a w)).eval y := by
    intro w y; simp only [Siegel2.AnalyticUniformization.polyEvalAt, hmt, Polynomial.map_map, hEvalComp]
  have hEvalZero : shiftedEvalHom K a 0 = (specializationHom hind).comp (algebraMap (MvPolynomial (Fin n) K) (Frame2 n K)) := by
    refine RingHom.ext fun p => ?_
    rw [shiftedEvalHom_apply, shiftedEval_zero, RingHom.comp_apply, fieldEval_algebraMap]
  have hMapSpec : normPoly.map (shiftedEvalHom K a 0) = Polynomial.C (specializationHom hind (algebraMap _ _ b)) * m.map (specializationHom hind) := by
    rw [hEvalZero, ← Polynomial.map_map, hMapEq, Polynomial.map_mul, Polynomial.map_C]
  have hEnergyNe : specializationHom hind (algebraMap _ (Frame2 n K) b) ≠ 0 := by
    rw [fieldEval_algebraMap]; intro h; exact hbNe (hind (by rw [h, map_zero]))
  have hEvalAlpha : Siegel2.AnalyticUniformization.polyEvalAt mt 0 α' = 0 := by
    rw [hNeNear, hMapSpec, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← hAlgMapEnergy,
      ← Polynomial.aeval_def, hAevalMin, mul_zero]
  have hDerivNe6 : Siegel2.AnalyticUniformization.polyEvalAt (Polynomial.derivative mt) 0 α' ≠ 0 := by
    have e : Siegel2.AnalyticUniformization.polyEvalAt (Polynomial.derivative mt) 0 α' = (Polynomial.derivative (normPoly.map (shiftedEvalHom K a 0))).eval α' := by
      simp only [Siegel2.AnalyticUniformization.polyEvalAt, hmt, Polynomial.derivative_map, Polynomial.map_map, hEvalComp]
    rw [e, hMapSpec, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map, ← hAlgMapEnergy, ← Polynomial.aeval_def]
    exact mul_ne_zero hEnergyNe hdm
  obtain ⟨y, hRootAnalytic, hy0, hySpec, -⟩ := hExists21 (Fin n) mt 0 α' hEvalAlpha hDerivNe6
  set ResidueSubspaceFamily := Polynomial.eval₂RingHom (spec hind) ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) with hSP
  have hResidueZero : ResidueSubspaceFamily m = 0 := by
    have h1 : ResidueSubspaceFamily (normPoly.map (algebraMap _ (Frame2 n K))) = polyGermEvalHom K a y normPoly := by
      rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, spec_comp_algebraMap, ← Polynomial.coe_eval₂RingHom,
        eval2RingHom_germHom_eq]
    have h2 : polyGermEvalHom K a y normPoly = 0 := by
      show ((fun w => (normPoly.map (shiftedEvalHom K a w)).eval (y w) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0
      rw [← Germ.coe_zero, Germ.coe_eq]
      filter_upwards [hySpec] with w hw
      rw [hNeNear] at hw; simpa using hw
    have h4 : ResidueSubspaceFamily (Polynomial.C (algebraMap _ (Frame2 n K) b)) * ResidueSubspaceFamily m = 0 := by rw [← map_mul, ← hMapEq, h1, h2]
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, spec_algebraMap, ← Polynomial.coe_eval₂RingHom, ← hSP] at h4
    exact (isUnit_germHom hind hbNe).mul_right_eq_zero.1 h4
  have key : ∀ G : Polynomial (Frame2 n K), Polynomial.aeval α' G = 0 → ResidueSubspaceFamily G = 0 := by
    intro G hG
    obtain ⟨H, rfl⟩ := minpoly.dvd (Frame2 n K) α' hG
    rw [map_mul, hResidueZero, zero_mul]
  choose f hAnalytic3 hfNeZero2 hFrameEstimate using rep hind
  let Y : (Fin n → ℂ) → κ → ℂ := fun w k =>
    ∑ i ∈ Finset.range ((R k).natDegree + 1), f ((R k).coeff i) w * y w ^ i
  have hAnalyticY : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0 := fun k => by
    have h := Finset.analyticAt_sum (Finset.range ((R k).natDegree + 1))
      (fun i _ => (hAnalytic3 ((R k).coeff i)).mul (hRootAnalytic.pow i))
    convert h using 1
    funext w
    simp [Y, Finset.sum_apply]
  have hYZero : Y 0 = x := by
    funext k
    simp only [Y, hfNeZero2, hy0]
    rw [← hR k, Polynomial.aeval_def, hAlgMapEnergy, Polynomial.eval₂_eq_sum_range]
  have hGermEq : ∀ k, ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = ResidueSubspaceFamily (R k) := by
    intro k
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have e : (fun w => Y w k) = ∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i) := by
      funext w; simp [Y, Finset.sum_apply]
    calc ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i)) := by
          rw [e]; rfl
      _ = ∑ i ∈ Finset.range ((R k).natDegree + 1), Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (f ((R k).coeff i)) *
            Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) y ^ i := by simp only [map_sum, map_mul, map_pow]
      _ = _ := by simp only [hFrameEstimate]; rfl
  have hEvalFun : ∀ P : MvPolynomial κ K, (fun w => eval₂ K.subtype (Y w) P) =
      eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) (fun k w => Y w k) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => funext w; simp
    | add p q hp hq => rw [eval₂_add, ← hp, ← hq]; funext w; simp [eval₂_add]
    | mul_X p k hp => rw [eval₂_mul, eval₂_X, ← hp]; funext w; simp [eval₂_mul]
  set φ : K →+* Polynomial (Frame2 n K) :=
    (Polynomial.C).comp ((algebraMap (MvPolynomial (Fin n) K) (Frame2 n K)).comp MvPolynomial.C) with hφ
  have hrel : ∀ P : MvPolynomial κ K, ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = ResidueSubspaceFamily (eval₂ φ R P) := by
    intro P
    have e1 : (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) =
        ResidueSubspaceFamily.comp φ := by
      ext1 c
      show ((fun _ => (c : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = ResidueSubspaceFamily (φ c)
      rw [hφ, hSP]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, spec_algebraMap, germHom_apply]
      congr 1
      funext w
      simp [evalShifted2]
    have e2 : (⇑(Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) ∘ fun k w => Y w k) = ⇑ResidueSubspaceFamily ∘ R := funext hGermEq
    calc ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype)
            (fun k w => Y w k) P) := by rw [← hEvalFun]; rfl
      _ = _ := by rw [MvPolynomial.eval₂_comp_left, e1, e2, ← MvPolynomial.eval₂_comp_left]
  refine ⟨Y, hAnalyticY, hYZero, fun i => ?_, fun P hP => ?_⟩
  · have hG : Polynomial.aeval α' (R (j i) - Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (Frame2 n K) (MvPolynomial.X i))) = 0 := by
      rw [map_sub, hR, Polynomial.aeval_C, hAlgMapEnergy, fieldEval_algebraMap, aeval_X, ha, sub_self]
    have h1 := key _ hG
    rw [map_sub, sub_eq_zero, ← hGermEq, hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, spec_algebraMap, germHom_apply,
      Germ.coe_eq] at h1
    filter_upwards [h1] with w hw
    rw [hw]; simp [evalShifted2, ha]
  · have hG : Polynomial.aeval α' (eval₂ φ R P) = 0 := by
      have e := MvPolynomial.eval₂_comp_left (Polynomial.aeval α').toRingHom φ R P
      have e1 : (Polynomial.aeval α').toRingHom.comp φ = K.subtype := by
        ext1 c
        show Polynomial.aeval α' (φ c) = (c : ℂ)
        rw [hφ, RingHom.comp_apply, RingHom.comp_apply, Polynomial.aeval_C, hAlgMapEnergy, fieldEval_algebraMap, MvPolynomial.aeval_C]
        rfl
      have e2 : (⇑(Polynomial.aeval α').toRingHom ∘ R) = x := funext hR
      rw [e1, e2] at e
      exact e.trans hP
    have h1 := key _ hG
    rw [← hrel, ← Germ.coe_zero, Germ.coe_eq] at h1
    exact h1

end MixedShimura2.BinaryPolynomial2.ProjectiveVarieties2
