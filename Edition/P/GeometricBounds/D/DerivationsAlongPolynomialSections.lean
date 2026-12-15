/- Reading edition
Compares analytic differentiation along local sections with algebraic derivations by
proving a chain rule for their discrepancy on polynomial evaluations.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec restrictToVar evalPolynomialAtParams)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

private lemma fraction_value_const2 (ξ : Fin n → K) (t : K) (a : MvPolynomial (Fin n) k) :
    evalPolynomialAtParams ξ t (Polynomial.C a) = MvPolynomial.aeval ξ a := by
  simp [evalPolynomialAtParams]

private lemma fraction_value_zero (ξ : Fin n → K) (t : K) :
    evalPolynomialAtParams ξ t (0 : Polynomial (MvPolynomial (Fin n) k)) = 0 := by
  simp [evalPolynomialAtParams]

private lemma fraction_value_add (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (p + q) = evalPolynomialAtParams ξ t p + evalPolynomialAtParams ξ t q := by
  simp [evalPolynomialAtParams, Polynomial.eval₂_add]

private lemma fraction_value_mul (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (p * q) = evalPolynomialAtParams ξ t p * evalPolynomialAtParams ξ t q := by
  simp [evalPolynomialAtParams, Polynomial.eval₂_mul]

private lemma fraction_value_mul_X (ξ : Fin n → K) (t : K) (p : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (p * Polynomial.X) = evalPolynomialAtParams ξ t p * t := by
  simp [evalPolynomialAtParams]

private lemma derivative_mul_X (p : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial.derivative (p * Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
  simp [Polynomial.derivative_mul]

private lemma derivation_mem_of_mem_adjoin4 (D : Derivation k K K) {S : Set K} (hS : S ⊆ R)
    (hD : ∀ s ∈ S, D s ∈ R) {s : K} (hs : s ∈ Algebra.adjoin k S) : D s ∈ R := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => simp [R.zero_mem]
  | add x y _ _ ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (Algebra.adjoin_le hS hx) ihy) (R.mul_mem (Algebra.adjoin_le hS hy) ihx)

private lemma deriv_eval_sub_derivative_mul_mem (D : Derivation k K K) (ξ : Fin n → K) (t : K)
    (hξ : ∀ a : MvPolynomial (Fin n) k, D (MvPolynomial.aeval ξ a) ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (evalPolynomialAtParams ξ t S) - evalPolynomialAtParams ξ t (Polynomial.derivative S) * D t ∈ R := by
  induction S using Polynomial.induction_on with
  | C a => simpa [fraction_value_const2, fraction_value_zero] using hξ a
  | add p q hp hq =>
    rw [fraction_value_add, map_add, Polynomial.derivative_add, fraction_value_add]
    convert R.add_mem hp hq using 1
    ring
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, fraction_value_mul_X, derivative_mul_X, fraction_value_add, fraction_value_mul_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    convert R.mul_mem ht ih using 1
    ring

private lemma aeval_mem_adjoin_range6 (ξ : Fin n → K) (a : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ a ∈ Algebra.adjoin k (range ξ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨a, rfl⟩

variable [Algebra k ℂ]

private lemma val_eq_apply_of_mem4 (φ : ComplexPoint R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [ComplexPoint.val, h]

private lemma val_add14 (φ : ComplexPoint R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x + y) = φ.val x + φ.val y := by
  rw [val_eq_apply_of_mem4 φ hx, val_eq_apply_of_mem4 φ hy, val_eq_apply_of_mem4 φ (R.add_mem hx hy), ← map_add]
  rfl

private lemma val_mul43 (φ : ComplexPoint R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  rw [val_eq_apply_of_mem4 φ hx, val_eq_apply_of_mem4 φ hy, val_eq_apply_of_mem4 φ (R.mul_mem hx hy), ← map_mul]
  rfl

private lemma val_algebra_map (φ : ComplexPoint R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [val_eq_apply_of_mem4 φ (R.algebraMap_mem c)]
  exact (show R →ₐ[k] ℂ from φ).commutes c

private lemma val_zero2 (φ : ComplexPoint R) : φ.val (0 : K) = 0 := by
  simpa using val_algebra_map φ 0

private lemma val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  simpa using val_algebra_map φ 1

private def derivationDefect (D : Derivation k K K) (τ : ComplexVec n → ComplexPoint R) (ζ : ComplexVec n) (j : Fin n) (s : K) : ℂ :=
  fderiv ℂ (ComplexPoint.val s ∘ τ) ζ (restrictToVar j) - (τ ζ).val (D s)

section ChartDerivation
variable (D : Derivation k K K) (τ : ComplexVec n → ComplexPoint R) (ζ : ComplexVec n) (j : Fin n)

private lemma chain_defect_algebra_map (c : k) : derivationDefect D τ ζ j (algebraMap k K c) = 0 := by
  have hf : ComplexPoint.val (algebraMap k K c) ∘ τ = fun _ => algebraMap k ℂ c :=
    funext fun z => val_algebra_map (τ z) c
  simp [derivationDefect, hf, val_zero2]

private lemma derivation_defect_zero : derivationDefect D τ ζ j 0 = 0 := by
  simpa using chain_defect_algebra_map D τ ζ j 0

private lemma derivation_defect_one : derivationDefect D τ ζ j 1 = 0 := by
  simpa using chain_defect_algebra_map D τ ζ j 1

variable (hdiff : ∀ s ∈ R, DifferentiableAt ℂ (ComplexPoint.val s ∘ τ) ζ) (hDerivMem24 : ∀ s ∈ R, D s ∈ R)
include hdiff hDerivMem24

private lemma derivation_defect_add {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    derivationDefect D τ ζ j (x + y) = derivationDefect D τ ζ j x + derivationDefect D τ ζ j y := by
  have hf : ComplexPoint.val (x + y) ∘ τ = ComplexPoint.val x ∘ τ + ComplexPoint.val y ∘ τ :=
    funext fun z => val_add14 (τ z) hx hy
  simp only [derivationDefect]
  rw [hf, fderiv_add (hdiff x hx) (hdiff y hy), map_add, val_add14 _ (hDerivMem24 x hx) (hDerivMem24 y hy)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma derivation_defect_mul {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    derivationDefect D τ ζ j (x * y) = (τ ζ).val x * derivationDefect D τ ζ j y + (τ ζ).val y * derivationDefect D τ ζ j x := by
  have hf : ComplexPoint.val (x * y) ∘ τ = (ComplexPoint.val x ∘ τ) * (ComplexPoint.val y ∘ τ) :=
    funext fun z => val_mul43 (τ z) hx hy
  simp only [derivationDefect]
  rw [hf, fderiv_mul (hdiff x hx) (hdiff y hy), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    val_add14 _ (R.mul_mem hx (hDerivMem24 y hy)) (R.mul_mem hy (hDerivMem24 x hx)), val_mul43 _ hx (hDerivMem24 y hy),
    val_mul43 _ hy (hDerivMem24 x hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  ring

private lemma chain_defect_zero_of_mem_adjoin {S : Set K} (hS : S ⊆ R) (h : ∀ s ∈ S, derivationDefect D τ ζ j s = 0)
    {s : K} (hs : s ∈ Algebra.adjoin k S) : derivationDefect D τ ζ j s = 0 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact chain_defect_algebra_map D τ ζ j r
  | add x y hx hy ihx ihy =>
    rw [derivation_defect_add D τ ζ j hdiff hDerivMem24 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    rw [derivation_defect_mul D τ ζ j hdiff hDerivMem24 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy]
    ring

private lemma chain_defect_polynomial_eval (ξ : Fin n → K) (t : K) (hξ : ∀ a : MvPolynomial (Fin n) k, derivationDefect D τ ζ j (MvPolynomial.aeval ξ a) = 0)
    (hValEq14 : ∀ S : Polynomial (MvPolynomial (Fin n) k), evalPolynomialAtParams ξ t S ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    derivationDefect D τ ζ j (evalPolynomialAtParams ξ t S) = (τ ζ).val (evalPolynomialAtParams ξ t (Polynomial.derivative S)) * derivationDefect D τ ζ j t := by
  induction S using Polynomial.induction_on with
  | C a => simp [fraction_value_const2, fraction_value_zero, hξ, val_zero2]
  | add p q hp hq =>
    rw [fraction_value_add, derivation_defect_add D τ ζ j hdiff hDerivMem24 (hValEq14 p) (hValEq14 q), hp, hq, Polynomial.derivative_add,
      fraction_value_add, val_add14 _ (hValEq14 _) (hValEq14 _)]
    ring
  | monomial m a ih =>
    have hp := hValEq14 (Polynomial.C a * Polynomial.X ^ m)
    rw [pow_succ, ← mul_assoc, fraction_value_mul_X, derivation_defect_mul D τ ζ j hdiff hDerivMem24 hp ht, ih, derivative_mul_X,
      fraction_value_add, fraction_value_mul_X, val_add14 _ (R.mul_mem (hValEq14 _) ht) hp, val_mul43 _ (hValEq14 _) ht]
    ring

end ChartDerivation

theorem derivation_compatibility_of_cover : DerivationCompatibilityReduction := by
  intro hPointBounds hPointAux k K _ _ _ _ n ξ t Δ Z fibreInterpInt D hD
  obtain ⟨-, -, hδ, hValEq14, -⟩ := hPointBounds k K n ξ t Δ Z fibreInterpInt
  obtain ⟨-, -, hDvdData⟩ := hPointAux k K n ξ t Δ Z fibreInterpInt
  obtain ⟨-, ⟨P, -, ⟨a, b, hab⟩, hdvd⟩, -⟩ := fibreInterpInt
  set δ := MvPolynomial.aeval ξ Δ with hDeltaDef
  have hValEq14 : ∀ S, evalPolynomialAtParams ξ t S ∈ primitiveAlgebra ξ t Δ := fun S => (hValEq14 S).1
  have ht : t ∈ primitiveAlgebra ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)
  have hinv : δ⁻¹ ∈ primitiveAlgebra ξ t Δ := Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
  have hrange : range ξ ⊆ primitiveAlgebra ξ t Δ := fun _ hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hgen : insert t (insert δ⁻¹ (range ξ)) ⊆ primitiveAlgebra ξ t Δ := Algebra.subset_adjoin
  have hP0 : evalPolynomialAtParams ξ t P = 0 := (hdvd P).2 dvd_rfl
  have hProdEqDelta : evalPolynomialAtParams ξ t b * evalPolynomialAtParams ξ t (Polynomial.derivative P) = δ := by
    have := congrArg (evalPolynomialAtParams ξ t) hab
    rwa [fraction_value_add, fraction_value_mul, fraction_value_mul, hP0, mul_zero, zero_add, fraction_value_const2] at this
  have hDeltaInv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hunit : evalPolynomialAtParams ξ t (Polynomial.derivative P) * (evalPolynomialAtParams ξ t b * δ⁻¹) = 1 := by
    rw [← hDeltaInv, ← hProdEqDelta]
    ring
  have hDerivMem24 : ∀ j, ∀ s ∈ primitiveAlgebra ξ t Δ, D j s ∈ primitiveAlgebra ξ t Δ := by
    intro j
    have hDMem : ∀ a, D j (MvPolynomial.aeval ξ a) ∈ primitiveAlgebra ξ t Δ := fun a =>
      derivation_mem_of_mem_adjoin4 (D j) hrange
        (by rintro _ ⟨i, rfl⟩; rw [hD]; split_ifs <;> simp)
        (aeval_mem_adjoin_range6 ξ a)
    have hDtMem : D j t ∈ primitiveAlgebra ξ t Δ := by
      have h := deriv_eval_sub_derivative_mul_mem (D j) ξ t hDMem ht P
      rw [hP0, map_zero, zero_sub] at h
      have he : D j t = -(-(evalPolynomialAtParams ξ t (Polynomial.derivative P) * D j t) * (evalPolynomialAtParams ξ t b * δ⁻¹)) := by
        linear_combination (-(D j t)) * hunit
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ h (Subalgebra.mul_mem _ (hValEq14 b) hinv))
    have hDInvMem : D j δ⁻¹ ∈ primitiveAlgebra ξ t Δ := by
      have h := congrArg (D j) hDeltaInv
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      have he : D j δ⁻¹ = -(δ⁻¹ * δ⁻¹ * D j δ) := by
        linear_combination δ⁻¹ * h - D j δ⁻¹ * hDeltaInv
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hinv hinv) (hDMem Δ))
    intro s hs
    refine derivation_mem_of_mem_adjoin4 (D j) hgen ?_ hs
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact hDtMem
    · exact hDInvMem
    · simpa using hDMem (MvPolynomial.X i)
  intro s hs j
  refine ⟨hDerivMem24 j s hs, fun O τ hτ ζ hζ => ?_⟩
  have hdiff : ∀ s ∈ primitiveAlgebra ξ t Δ, DifferentiableAt ℂ (ComplexPoint.val s ∘ τ) ζ := fun s hs =>
    ((hDvdData s hs).1 O τ hτ).differentiableAt (hτ.1.mem_nhds hζ)
  have hξ : ∀ i, derivationDefect (D j) τ ζ j (ξ i) = 0 := by
    intro i
    have hCoordEq : ComplexPoint.val (ξ i) ∘ τ =ᶠ[𝓝 ζ] fun z : ComplexVec n => z i := by
      filter_upwards [hτ.1.mem_nhds hζ] with z hz
      exact congrFun (hτ.2.2 z hz).2 i
    have hProjEq : (fun z : ComplexVec n => z i) = ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) :=
      rfl
    simp only [derivationDefect]
    rw [hCoordEq.fderiv_eq, hProjEq, ContinuousLinearMap.fderiv, hD]
    split_ifs with h
    · subst h; simp [restrictToVar, val_one2]
    · simp [restrictToVar, h, val_zero2]
  have hDefectZero : ∀ a, derivationDefect (D j) τ ζ j (MvPolynomial.aeval ξ a) = 0 := fun a =>
    chain_defect_zero_of_mem_adjoin (D j) τ ζ j hdiff (hDerivMem24 j) hrange (by rintro _ ⟨i, rfl⟩; exact hξ i)
      (aeval_mem_adjoin_range6 ξ a)
  have hDerivNeZero : (τ ζ).val (evalPolynomialAtParams ξ t (Polynomial.derivative P)) ≠ 0 := by
    intro h0
    have := congrArg (τ ζ).val hunit
    rw [val_mul43 _ (hValEq14 _) (Subalgebra.mul_mem _ (hValEq14 b) hinv), h0, zero_mul, val_one2] at this
    exact zero_ne_one this
  have hdt : derivationDefect (D j) τ ζ j t = 0 := by
    have h := chain_defect_polynomial_eval (D j) τ ζ j hdiff (hDerivMem24 j) ξ t hDefectZero hValEq14 ht P
    rw [hP0, derivation_defect_zero (D j) τ ζ j] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hDerivNeZero
  have hDefectInvZero : derivationDefect (D j) τ ζ j δ⁻¹ = 0 := by
    have hDeltaMem : δ ∈ primitiveAlgebra ξ t Δ := Algebra.adjoin_le hrange (aeval_mem_adjoin_range6 ξ Δ)
    have h := derivation_defect_mul (D j) τ ζ j hdiff (hDerivMem24 j) hDeltaMem hinv
    rw [hDeltaInv, derivation_defect_one (D j) τ ζ j, hDefectZero Δ, mul_zero, add_zero] at h
    have hDeltaNe : (τ ζ).val δ ≠ 0 := by
      intro h0
      have := congrArg (τ ζ).val hDeltaInv
      rw [val_mul43 _ hDeltaMem hinv, h0, zero_mul, val_one2] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 h.symm).resolve_left hDeltaNe
  have hDiffSpec := chain_defect_zero_of_mem_adjoin (D j) τ ζ j hdiff (hDerivMem24 j) hgen
    (by rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [hdt, hDefectInvZero, hξ i]) hs
  exact sub_eq_zero.1 hDiffSpec

end ArithmeticCore.MilnorWood2.ArithmeticModel
