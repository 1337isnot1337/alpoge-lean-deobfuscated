/- Reading edition
Writes the mixed theta series as a sum of explicit summands, proves absolute summability
on the domain, factors it as a twisted theta value times a quadratic exponential, and
proves analyticity.
-/

import P.MixedShimura.S.ShiftedThetaSeriesAndStripParameter
import P.Siegel.T.ThetaUniformizationAssembly

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open Matrix Complex Siegel2

variable {g r : ℕ}

def paddedIntSubRight (y : SymplecticIndex (g + r) → ℚ) (n : Fin g → ℤ) : Fin (g + r) → ℝ :=
  fun j => Fin.addCases (fun i => (n i : ℝ)) (fun _ => 0) j - y (.inr j)
def realPeriodCoords {κ : Type} (u : κ → ℝ) : κ → ℂ := fun j => (u j : ℂ)
def ratVecToReal {κ : Type} (u : κ → ℚ) : κ → ℝ := fun j => (u j : ℝ)
def thetaSummand6 (T : CoordinateFamily (g + r)) (y : SymplecticIndex (g + r) → ℚ) (n : Fin g → ℤ) : ℂ :=
  ex (realPeriodCoords (paddedIntSubRight y n) ⬝ᵥ T *ᵥ realPeriodCoords (paddedIntSubRight y n) / 2 + ((paddedIntSubRight y n ⬝ᵥ ratVecToReal (y ∘ .inl) + ratVecToReal (y ∘ .inr) ⬝ᵥ ratVecToReal (y ∘ .inl) / 2 : ℝ) : ℂ))
def restrictBaseCoordinates (y : SymplecticIndex (g + r) → ℚ) : SymplecticIndex g → ℚ := fun i => y (e3 g r (.inl i))
def leftTail (y : SymplecticIndex (g + r) → ℚ) : Fin r → ℚ := fun j => y (.inl (Fin.natAdd g j))
def negRightTail (y : SymplecticIndex (g + r) → ℚ) : Fin r → ℚ := fun j => -y (.inr (Fin.natAdd g j))

theorem of_real_dot_product {κ : Type} [Fintype κ] (u v : κ → ℝ) : ((u ⬝ᵥ v : ℝ) : ℂ) = realPeriodCoords u ⬝ᵥ realPeriodCoords v := by simp [dotProduct, realPeriodCoords]

theorem realToComplex_mulVec {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℝ) (v : κ → ℝ) : realPeriodCoords (A *ᵥ v) = local_rules A *ᵥ realPeriodCoords v := by
  ext i; simp [mulVec, dotProduct, realPeriodCoords, local_rules]

theorem ratToReal_mulVec {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℚ) (v : κ → ℚ) : ratVecToReal (A *ᵥ v) = realMatrix A *ᵥ ratVecToReal v := by
  ext i; simp [mulVec, dotProduct, ratVecToReal, realMatrix]

theorem mixedTheta_eq_tsum (T : CoordinateFamily (g + r)) (y : SymplecticIndex (g + r) → ℚ) : rankStructure T y = ∑' n, thetaSummand6 T y n := by
  refine tsum_congr fun n => ?_
  have hu : (fun j => Fin.addCases (motive := fun _ => ℂ) (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      realPeriodCoords (paddedIntSubRight y n) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [realPeriodCoords, paddedIntSubRight, sub_eq_add_neg]
  have ha : (fun j => -(y (.inr j) : ℂ)) = -realPeriodCoords (ratVecToReal (y ∘ .inr)) := by funext j; simp [realPeriodCoords, ratVecToReal]
  have hb : (fun j => (y (.inl j) : ℂ)) = realPeriodCoords (ratVecToReal (y ∘ .inl)) := by funext j; simp [realPeriodCoords, ratVecToReal]
  simp only []
  rw [hu, ha, hb, thetaSummand6, ofReal_add, ofReal_div, of_real_dot_product, of_real_dot_product, neg_dotProduct]
  congr 1
  push_cast; ring

theorem dotProduct_fin_add_split {R : Type} [CommRing R] (u v : Fin (g + r) → R) :
    u ⬝ᵥ v = (u ∘ Fin.castAdd r) ⬝ᵥ (v ∘ Fin.castAdd r) + (u ∘ Fin.natAdd g) ⬝ᵥ (v ∘ Fin.natAdd g) :=
  Fin.sum_univ_add _

theorem thetaSummand_factor {T : CoordinateFamily (g + r)} (hT : T.IsSymm) (y : SymplecticIndex (g + r) → ℚ) (n : Fin g → ℤ) :
    thetaSummand6 T y n = shiftedThetaSummand (tau2 T) (ratVecToReal (restrictBaseCoordinates y)) (traceOrthogonalCenter T *ᵥ realPeriodCoords (ratVecToReal (negRightTail y))) n *
      ex (realPeriodCoords (ratVecToReal (negRightTail y)) ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ realPeriodCoords (ratVecToReal (negRightTail y)) + realPeriodCoords (ratVecToReal (leftTail y))) / 2) := by
  have e1 : realPeriodCoords (paddedIntSubRight y n) ∘ Fin.castAdd r = intVecToComplex n - finiteness_statement_holds (ratVecToReal (restrictBaseCoordinates y)) := by
    funext i; simp only [realPeriodCoords, paddedIntSubRight, Function.comp, Fin.addCases_left, ofReal_sub, ofReal_intCast]; rfl
  have e2 : realPeriodCoords (paddedIntSubRight y n) ∘ Fin.natAdd g = realPeriodCoords (ratVecToReal (negRightTail y)) := by funext i; simp [realPeriodCoords, paddedIntSubRight, ratVecToReal, negRightTail]
  have e3 : realPeriodCoords (ratVecToReal (y ∘ .inr)) ∘ Fin.natAdd g = -realPeriodCoords (ratVecToReal (negRightTail y)) := by funext i; simp [realPeriodCoords, ratVecToReal, negRightTail]
  have hMulVecCastAdd : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.castAdd r =
      tau2 T *ᵥ (u ∘ Fin.castAdd r) + traceOrthogonalCenter T *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => dotProduct_fin_add_split _ _
  have hMulVecNatAdd : ∀ u : Fin (g + r) → ℂ, (T *ᵥ u) ∘ Fin.natAdd g = (traceOrthogonalCenter T)ᵀ *ᵥ (u ∘ Fin.castAdd r) +
      T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ (u ∘ Fin.natAdd g) := fun u => funext fun i => by
    refine (dotProduct_fin_add_split _ _).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg (· * _) (hT.apply _ _)
  rw [thetaSummand6, shiftedThetaSummand, ← ex_add, ofReal_add, ofReal_div, of_real_dot_product, of_real_dot_product, dotProduct_fin_add_split, dotProduct_fin_add_split (realPeriodCoords (paddedIntSubRight y n)),
    dotProduct_fin_add_split (realPeriodCoords (ratVecToReal (y ∘ .inr))), hMulVecCastAdd, hMulVecNatAdd, e1, e2, e3,
    show realPeriodCoords (ratVecToReal (y ∘ .inl)) ∘ Fin.castAdd r = pre_finiteness_statement_holds (ratVecToReal (restrictBaseCoordinates y)) from rfl,
    show realPeriodCoords (ratVecToReal (y ∘ .inr)) ∘ Fin.castAdd r = finiteness_statement_holds (ratVecToReal (restrictBaseCoordinates y)) from rfl,
    show realPeriodCoords (ratVecToReal (y ∘ .inl)) ∘ Fin.natAdd g = realPeriodCoords (ratVecToReal (leftTail y)) from rfl]
  generalize intVecToComplex n - finiteness_statement_holds (ratVecToReal (restrictBaseCoordinates y)) = u
  generalize realPeriodCoords (ratVecToReal (negRightTail y)) = m
  congr 1
  have h : m ⬝ᵥ (traceOrthogonalCenter T)ᵀ *ᵥ u = u ⬝ᵥ traceOrthogonalCenter T *ᵥ m := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [dotProduct_add, neg_dotProduct, h]
  push_cast; ring

theorem summable_norm_thetaSummand2 {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℚ) :
    Summable fun n => ‖thetaSummand6 T y n‖ := by
  have e : ∀ (x : SymplecticIndex g → ℝ) z n, shiftedThetaSummand (tau2 T) x z n =
      GaloisActionOnDomainPoints.term (tau2 T) (Sum.elim (pre_finiteness_statement_holds x + z) (finiteness_statement_holds x)) n * ex (-(finiteness_statement_holds x ⬝ᵥ z) / 2) := fun x z n => by
    show _ = ex ((intVecToComplex n - finiteness_statement_holds x) ⬝ᵥ tau2 T *ᵥ (intVecToComplex n - finiteness_statement_holds x) / 2 + (intVecToComplex n - finiteness_statement_holds x) ⬝ᵥ (pre_finiteness_statement_holds x + z) +
      finiteness_statement_holds x ⬝ᵥ (pre_finiteness_statement_holds x + z) / 2) * _
    rw [shiftedThetaSummand, ← ex_add, dotProduct_add (finiteness_statement_holds x)]
    congr 1; ring
  simp only [thetaSummand_factor hT.1, e, norm_mul]
  exact ((GaloisActionOnDomainPoints.summable_norm_term2 hT.2 _).mul_right _).mul_right _

theorem pairedStripParam_eq {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (m : Fin r → ℝ) : periodMap2 (tau2 T) (lowerUnit T *ᵥ m) = traceOrthogonalCenter T *ᵥ realPeriodCoords m := by
  have hu : IsUnit ((tau2 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  refine funext fun j => Complex.ext ((congrFun (stripParam_re _ _) j).trans ?_) ((congrFun (stripParam_im _ _) j).trans ?_)
  · show ((((traceOrthogonalCenter T).map re - (tau2 T).map re * (((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im)) *ᵥ m) -
      (tau2 T).map re *ᵥ ((-(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im)) *ᵥ m)) j = _
    rw [mulVec_mulVec, ← sub_mulVec, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
    simp [mulVec, dotProduct, re_sum, realPeriodCoords]
  · show (-((tau2 T).map im *ᵥ ((-(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im)) *ᵥ m))) j = _
    rw [mulVec_mulVec, Matrix.mul_neg, neg_mulVec, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
    simp [mulVec, dotProduct, im_sum, realPeriodCoords]

theorem mixedTheta_eq_twisted_mul_exp {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℚ) :
    rankStructure T y = lowerTail (tau2 T) (ratVecToReal (restrictBaseCoordinates y)) (lowerUnit T *ᵥ ratVecToReal (negRightTail y)) *
      ex (realPeriodCoords (ratVecToReal (negRightTail y)) ⬝ᵥ (hSignSq T *ᵥ realPeriodCoords (ratVecToReal (negRightTail y)) + realPeriodCoords (ratVecToReal (leftTail y))) / 2) := by
  rw [mixedTheta_eq_tsum, tsum_congr (thetaSummand_factor hT.1 y), tsum_mul_right, lower_tail_eq_ex_mul (τ := tau2 T) hT.2.1, pairedStripParam_eq hT, mul_comm (ex _), mul_assoc,
    ← ex_add, show finiteness_statement_holds (lowerUnit T *ᵥ ratVecToReal (negRightTail y)) = realPeriodCoords ((lowerUnit T).toRows₂ *ᵥ ratVecToReal (negRightTail y)) from rfl, realToComplex_mulVec, hSignSq]
  generalize realPeriodCoords (ratVecToReal (negRightTail y)) = m
  generalize local_rules (lowerUnit T).toRows₂ = V
  have h1 : m ⬝ᵥ (Vᵀ * traceOrthogonalCenter T) *ᵥ m = V *ᵥ m ⬝ᵥ traceOrthogonalCenter T *ᵥ m := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h2 : m ⬝ᵥ ((traceOrthogonalCenter T)ᵀ * V) *ᵥ m = V *ᵥ m ⬝ᵥ traceOrthogonalCenter T *ᵥ m := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  refine congrArg (shiftedTeich _ _ _ * ex ·) ?_
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, h1, h2, smul_eq_mul]
  ring

theorem analyticAt_mixedTheta (hA : AnalyticUniformization.ExpSeriesAnalyticity) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℚ) :
    AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => rankStructure (Matrix.of T') y) T := by
  obtain ⟨lam, hl, hY⟩ := GaloisActionOnDomainPoints.posDef_quadratic_lower_bound hT.2.2
  let ℓ : (Fin g → ℤ) → (Fin (g + r) → Fin (g + r) → ℂ) →L[ℂ] ℂ := fun n => LinearMap.toContinuousLinearMap
    { toFun := fun T' => Real.pi * I * (realPeriodCoords (paddedIntSubRight y n) ⬝ᵥ Matrix.of T' *ᵥ realPeriodCoords (paddedIntSubRight y n))
      map_add' := fun A B => by rw [← Matrix.of_add_of, add_mulVec, dotProduct_add, mul_add]
      map_smul' := fun s A => by rw [← Matrix.smul_of, smul_mulVec, dotProduct_smul]; simp; ring }
  have hℓ : ∀ n T', ℓ n T' = Real.pi * I * (realPeriodCoords (paddedIntSubRight y n) ⬝ᵥ Matrix.of T' *ᵥ realPeriodCoords (paddedIntSubRight y n)) := fun _ _ => rfl
  let c : (Fin g → ℤ) → ℂ := fun n => ex ((paddedIntSubRight y n ⬝ᵥ ratVecToReal (y ∘ .inl) + ratVecToReal (y ∘ .inr) ⬝ᵥ ratVecToReal (y ∘ .inl) / 2 : ℝ) : ℂ)
  have e : ∀ T' n, thetaSummand6 (Matrix.of T') y n = c n * exp (ℓ n T') := fun T' n => by
    rw [thetaSummand6, ex_add, mul_comm, hℓ]
    congr 1
    rw [ex]; congr 1; ring
  have hn : ∀ n, ‖ℓ n‖ ≤ Real.pi * ((g + r + 1 : ℕ) * (paddedIntSubRight y n ⬝ᵥ paddedIntSubRight y n)) := fun n => by
    have h0 : 0 ≤ paddedIntSubRight y n ⬝ᵥ paddedIntSubRight y n := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : ‖realPeriodCoords (paddedIntSubRight y n) ⬝ᵥ Matrix.of A *ᵥ realPeriodCoords (paddedIntSubRight y n)‖ ≤ (∑ a, |paddedIntSubRight y n a|) ^ 2 * ‖A‖ := by
      rw [sq, mul_assoc, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, realPeriodCoords, Complex.norm_real, Real.norm_eq_abs, Finset.sum_mul, mulVec, dotProduct]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (abs_nonneg _)
      rw [norm_mul, realPeriodCoords, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A a) b).trans (norm_le_pi_norm A a)) (abs_nonneg _)
    refine h1.trans (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans ?_) (norm_nonneg _))
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (by exact_mod_cast Nat.le_succ _) (le_of_eq (Finset.sum_congr rfl fun _ _ => sq _))
      (by positivity) (by positivity)
  have hT₁ : T - (I * (lam / 2 : ℝ)) • (1 : CoordinateFamily (g + r)) ∈ siegelBlockMatrices g r := by
    have hs : (T - (I * (lam / 2 : ℝ)) • (1 : CoordinateFamily (g + r))).IsSymm := hT.1.sub (isSymm_one.smul _)
    have e1 : ((T - (I * (lam / 2 : ℝ)) • (1 : CoordinateFamily (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r)).map im =
        (T.submatrix (Fin.castAdd r) (Fin.castAdd r)).map im - (lam / 2) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    refine ⟨hs, hs.submatrix _, ?_⟩
    rw [e1]
    refine PosDef.of_dotProduct_mulVec_pos (hT.2.2.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
      fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have h2 := hY x
    rw [show ∑ i, x i ^ 2 = x ⬝ᵥ x from Finset.sum_congr rfl fun _ _ => sq _] at h2
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  simp only [mixedTheta_eq_tsum, e]
  refine (hA _ _ c ℓ T (lam / 2 / (g + r + 1 : ℕ)) (by positivity)
    (Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (summable_norm_thetaSummand2 hT₁ y))).1
  rw [show thetaSummand6 (T - (I * (lam / 2 : ℝ)) • (1 : CoordinateFamily (g + r))) y n = _ from e _ n, norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have e2 : ℓ n (T - (I * (lam / 2 : ℝ)) • (1 : CoordinateFamily (g + r))) =
      ℓ n T + ((Real.pi * (lam / 2 * (paddedIntSubRight y n ⬝ᵥ paddedIntSubRight y n)) : ℝ) : ℂ) := by
    show Real.pi * I * (realPeriodCoords (paddedIntSubRight y n) ⬝ᵥ (T - (I * (lam / 2 : ℝ)) • (1 : CoordinateFamily (g + r))) *ᵥ realPeriodCoords (paddedIntSubRight y n)) =
      Real.pi * I * (realPeriodCoords (paddedIntSubRight y n) ⬝ᵥ T *ᵥ realPeriodCoords (paddedIntSubRight y n)) + _
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← of_real_dot_product, smul_eq_mul]
    generalize paddedIntSubRight y n ⬝ᵥ paddedIntSubRight y n = w
    push_cast
    linear_combination (-(Real.pi : ℂ) * (lam / 2) * w) * I_mul_I
  refine le_trans ?_ (congrArg re e2).ge
  rw [add_re, ofReal_re]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hn n) (by positivity)).trans (le_of_eq ?_))
  field_simp

end MixedShimura2.B
