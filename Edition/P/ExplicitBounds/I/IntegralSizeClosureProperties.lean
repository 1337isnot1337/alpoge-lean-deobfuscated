/- Reading edition
Proves that the size bound on elements of the integral closure is monotone and stable
under negation, addition, multiplication, polynomial evaluation, embedding of small
polynomials and Galois conjugation.
-/

import P.ExplicitBounds.I.IntegralClosureSizeFramework

section

noncomputable section
namespace ArithBounds.Construction6

private theorem two_le_mul_of_two_le {X : ℕ} (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) :
    2 ≤ (X : ℝ) * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem ringHom_eq_aeval_X {σ A : Type} [CommRing A] (f : MvPolynomial σ ℤ →+* A)
    (P : MvPolynomial σ ℤ) : f P = MvPolynomial.aeval (fun i => f (MvPolynomial.X i)) P :=
  DFunLike.congr_fun (MvPolynomial.aeval_unique f.toIntAlgHom) P

private theorem norm_aeval_le_coeffL1Norm_mul_pow {ι : Type} (P : MvPolynomial ι ℤ) (z : ι → ℂ) {R : ℝ}
    {a : ℕ} (hR : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (hP : P.totalDegree ≤ a) :
    ‖MvPolynomial.aeval z P‖ ≤ (coeffL1Norm P : ℝ) * R ^ a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, coeffL1Norm, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i ∈ d.support, ‖z i ^ d i‖ = ∏ i ∈ d.support, ‖z i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, R ^ d i := by gcongr with i; exact hz i
    _ = R ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ a := pow_le_pow_right₀ hR ((MvPolynomial.le_totalDegree hd).trans hP)

namespace HasEvaluationBound
variable {X a b s : ℕ} {y y' : IntegralClosureRing s}

theorem mono (h : HasEvaluationBound X a y) (hX : 2 ≤ X) (hab : a ≤ b) : HasEvaluationBound X b y := by
  intro χ r hr ht
  exact (h χ r hr ht).trans (pow_le_pow_right₀ (by linarith [two_le_mul_of_two_le hX hr]) hab)

theorem neg2 (h : HasEvaluationBound X b y) : HasEvaluationBound X b (-y) := by
  intro χ r hr ht
  simpa using h χ r hr ht

theorem add (h : HasEvaluationBound X a y) (h' : HasEvaluationBound X b y') (hX : 2 ≤ X) : HasEvaluationBound X (max a b + 1)
    (y + y') := by
  intro χ r hr ht
  have h2 := two_le_mul_of_two_le hX hr
  have h1 : 1 ≤ (X : ℝ) * r := by linarith
  have e1 := (h χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_left a b))
  have e2 := (h' χ r hr ht).trans (pow_le_pow_right₀ h1 (le_max_right a b))
  have hScaledLe := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ X * r) (max a b))
  rw [map_add, pow_succ]
  linarith [norm_add_le (χ y) (χ y')]

theorem mul (h : HasEvaluationBound X a y) (h' : HasEvaluationBound X b y') : HasEvaluationBound X (a + b) (y * y') := by
  intro χ r hr ht
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (h χ r hr ht) (h' χ r hr ht) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) _)

theorem of_small_polynomial (hX : 2 ≤ X) {P : IntPoly s} (hP : Small2 X b P) : HasEvaluationBound X b (intPolyEmbed P) := by
  intro χ r hr ht
  rw [show χ (intPolyEmbed P) = _ from ringHom_eq_aeval_X (χ.comp intPolyEmbed) P]
  refine (norm_aeval_le_coeffL1Norm_mul_pow P _ hr ht hP.1).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP.2) (pow_nonneg (by linarith) _)

theorem aeval_of_small (hX : 2 ≤ X) {ι : Type} {P : MvPolynomial ι ℤ} {v : ι → IntegralClosureRing s}
    (hP : Small2 X a P)
    (hWitness : ∀ i, HasEvaluationBound X b (v i)) : HasEvaluationBound X (a + a * b) (MvPolynomial.aeval v P) := by
  intro χ r hr ht
  have h1 : 1 ≤ (X : ℝ) * r := by linarith [two_le_mul_of_two_le hX hr]
  have e : χ (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => χ (v i)) P := by
    simpa using ringHom_eq_aeval_X (χ.comp (MvPolynomial.aeval v).toRingHom) P
  rw [e]
  refine (norm_aeval_le_coeffL1Norm_mul_pow P _ (one_le_pow₀ h1) (fun i => hWitness i χ r hr ht) hP.1).trans ?_
  rw [pow_add, ← pow_mul, mul_comm b a]
  have hPBound : (coeffL1Norm P : ℝ) ≤ ((X : ℝ) * r) ^ a :=
    (by exact_mod_cast hP.2 : (coeffL1Norm P : ℝ) ≤ (X : ℝ) ^ a).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) a)
  exact mul_le_mul_of_nonneg_right hPBound (pow_nonneg (by linarith) _)

theorem algEquiv_apply (h : HasEvaluationBound X b y) (φ : FracClosure s ≃ₐ[IntPolyFrac s] FracClosure s) (hφ : IsIntegral
    (IntPoly s) (φ y)) :
    HasEvaluationBound X b (⟨φ y, hφ⟩ : IntegralClosureRing s) := by
  intro χ r hr ht
  let φ' := (φ : FracClosure s →ₐ[IntPolyFrac s] FracClosure s).restrictScalars (IntPoly s)
  let ψ : IntegralClosureRing s →ₐ[IntPoly s] IntegralClosureRing s :=
    (φ'.comp (integralClosure (IntPoly s) (FracClosure s)).val).codRestrict _ fun w => w.2.map φ'
  refine h (χ.comp (ψ : IntegralClosureRing s →+* IntegralClosureRing s)) r hr fun i => ?_
  change ‖χ (ψ (intPolyEmbed (MvPolynomial.X i)))‖ ≤ r
  rw [ψ.commutes]
  exact ht i

end HasEvaluationBound

theorem integral_size_closure : IntegralSizeClosure := by
  intro s X a b y y' hX
  exact ⟨fun h hab => h.mono hX hab, fun h => h.neg2, fun h h' => h.add h' hX, fun h h' => h.mul h',
    fun P hP => HasEvaluationBound.of_small_polynomial hX hP, fun ι P v hP hWitness => HasEvaluationBound.aeval_of_small hX hP hWitness,
    fun φ hφ h => h.algEquiv_apply φ hφ⟩

end ArithBounds.Construction6
