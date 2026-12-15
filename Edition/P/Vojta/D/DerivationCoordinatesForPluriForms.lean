/- Reading edition
Constructs coordinates on Kähler differentials from a basis of rational derivations and
proves that determinant evaluation identifies the top exterior power with the field.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open Module

variable {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]

private theorem derivation_vanishes_on_number_field (d : Derivation ℚ K K) (a : k) :
    d (algebraMap k K a) = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hint).separable
  have hMinpolyZero : Polynomial.aeval (algebraMap k K a) (minpoly ℚ a) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h := d.map_aeval (minpoly ℚ a) (algebraMap k K a)
  rw [hMinpolyZero, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero hMinpolyZero)

private noncomputable def asNumberFieldDerivation (d : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, d.leibniz, derivation_vanishes_on_number_field, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    (fun a b => d.leibniz a b)

private theorem as_number_field_derivation_apply (d : Derivation ℚ K K) (x : K) :
    asNumberFieldDerivation (k := k) d x = d x := rfl

private noncomputable def asRationalDerivation (d : Derivation k K K) : Derivation ℚ K K :=
  Derivation.mk' (d : K →ₗ[k] K).toAddMonoidHom.toRatLinearMap (fun a b => d.leibniz a b)

variable (k) in
private noncomputable def differentialFunctional {n : ℕ} (shiftDerivation : Fin n → Derivation ℚ K K) (j : Fin n) :
    Ω[K⁄k] →ₗ[K] K :=
  (asNumberFieldDerivation (shiftDerivation j)).liftKaehlerDifferential

private theorem differential_functional_apply_D {n : ℕ} (shiftDerivation : Fin n → Derivation ℚ K K) (j : Fin n) (z : K) :
    differentialFunctional k shiftDerivation j (KaehlerDifferential.D k K z) = shiftDerivation j z := by
  simp [differentialFunctional, as_number_field_derivation_apply]

private theorem dual_eq_sum_functionals {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Dual K (Ω[K⁄k])) : φ = ∑ j, shiftDerivation.repr
      (asRationalDerivation (φ.compDer (KaehlerDifferential.D k K))) j • differentialFunctional k shiftDerivation j := by
  apply Derivation.liftKaehlerDifferential_unique
  ext z
  set d := asRationalDerivation (φ.compDer (KaehlerDifferential.D k K))
  have h : d z = ∑ j, shiftDerivation.repr d j * shiftDerivation j z := by
    calc d z = (∑ j, shiftDerivation.repr d j • shiftDerivation j) z := by rw [shiftDerivation.sum_repr]
      _ = ∑ j, shiftDerivation.repr d j * shiftDerivation j z := by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
        simp
  show φ (KaehlerDifferential.D k K z) =
    (∑ j, shiftDerivation.repr d j • differentialFunctional k shiftDerivation j) (KaehlerDifferential.D k K z)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, differential_functional_apply_D, smul_eq_mul]
  exact h

private theorem functionals_linear_independent {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) :
    LinearIndependent K (differentialFunctional k shiftDerivation) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd : ∑ j, g j • shiftDerivation j = 0 := by
    ext z
    have := LinearMap.congr_fun hg (KaehlerDifferential.D k K z)
    simpa [differential_functional_apply_D] using this
  exact Fintype.linearIndependent_iff.mp shiftDerivation.linearIndependent g hd

variable (k) in
private noncomputable def differentialCoordinates {n : ℕ} (shiftDerivation : Fin n → Derivation ℚ K K) :
    Ω[K⁄k] →ₗ[K] (Fin n → K) :=
  LinearMap.pi (differentialFunctional k shiftDerivation)

private theorem differential_coordinates_apply_D {n : ℕ} (shiftDerivation : Fin n → Derivation ℚ K K) (z : K) :
    differentialCoordinates k shiftDerivation (KaehlerDifferential.D k K z) = fun j => shiftDerivation j z := by
  ext j
  simp [differentialCoordinates, differential_functional_apply_D]

private theorem differential_coordinates_injective {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (differentialCoordinates k shiftDerivation) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine (forall_dual_apply_eq_zero_iff K w).mp fun φ => ?_
  rw [dual_eq_sum_functionals shiftDerivation φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congr_fun hw j
  simp only [differentialCoordinates, LinearMap.pi_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem differential_coordinates_bijective {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (differentialCoordinates k shiftDerivation) := by
  have hinj := differential_coordinates_injective (k := k) shiftDerivation
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  have hle : finrank K (Ω[K⁄k]) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hnLeRank : n ≤ finrank K (Ω[K⁄k]) := by
    have := (functionals_linear_independent (k := k) shiftDerivation).fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  simp only [finrank_fin_fun]
  omega

variable (k) in
private noncomputable def topExteriorEvaluation {n : ℕ} (shiftDerivation : Fin n → Derivation ℚ K K) :
    ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (differentialCoordinates k shiftDerivation))

private theorem top_exterior_evaluation_wedge_D {n : ℕ} (shiftDerivation : Fin n → Derivation ℚ K K) (z : Fin n → K) :
    topExteriorEvaluation k shiftDerivation (wedgeD2 k n z) = (Matrix.of fun i j => shiftDerivation j (z i)).det := by
  rw [topExteriorEvaluation, wedgeD2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  simp only [differential_coordinates_apply_D]
  rfl

private theorem top_exterior_evaluation_bijective {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (topExteriorEvaluation k shiftDerivation) := by
  obtain ⟨hinj, hsurj⟩ := differential_coordinates_bijective (k := k) shiftDerivation
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  let e := LinearEquiv.ofBijective (differentialCoordinates k shiftDerivation) ⟨hinj, hsurj⟩
  have hrank : finrank K (Ω[K⁄k]) = n := by simpa using e.finrank_eq
  have hPairingOne : topExteriorEvaluation k shiftDerivation (exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1)) = 1 := by
    rw [topExteriorEvaluation, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    have : (fun i => differentialCoordinates k shiftDerivation (e.symm (Pi.single i 1))) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      change e (e.symm (Pi.single i 1)) j = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Ne.symm hij]
    rw [this]
    exact Matrix.det_one
  have hs : Function.Surjective (topExteriorEvaluation k shiftDerivation) := fun y =>
    ⟨y • exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1), by
      rw [map_smul, hPairingOne, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [exteriorPower.finrank_eq, hrank, Nat.choose_self, finrank_self]

theorem pluriform_evaluation_of_basis : PluriFormEvaluation := by
  intro k K _ _ _ _ _ n m shiftDerivation
  let φ := LinearEquiv.ofBijective (topExteriorEvaluation k shiftDerivation) (top_exterior_evaluation_bijective shiftDerivation)
  let ev : PluriForm2 k K n m ≃ₗ[K] K :=
    (PiTensorProduct.congr fun _ => φ).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv
  refine ⟨ev.toLinearMap, ev.injective, fun z => ?_⟩
  simp only [ev, LinearEquiv.coe_coe, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    AlgEquiv.toLinearEquiv_apply, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact Finset.prod_congr rfl fun e _ => top_exterior_evaluation_wedge_D shiftDerivation (z e)

end ArithmeticCore.V.SchemeSetting2
