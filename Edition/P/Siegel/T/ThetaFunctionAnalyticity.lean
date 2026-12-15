/- Reading edition
Shows that the Riemann theta function and its gradient are jointly analytic in the Siegel
period and the characteristic, by rewriting them as exponential series with linear
exponents and controlling Gaussian decay.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
import P.Siegel.T.ThetaSeriesSummabilityLemmas
import P.Siegel.S.SymmetricMatrixLinearityAndNorms

set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Siegel2.AnalyticUniformization.ThetaSummability Siegel2.AnalyticUniformization.SymCoords

variable {g : ℕ}

private def intVecToComplex3 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def thetaExponentLinear2 (n : Fin g → ℤ) : (Point3 g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (intVecToComplex3 n ⬝ᵥ sym e.1 *ᵥ intVecToComplex3 n / 2 + intVecToComplex3 n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, sym_add, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, sym_smul, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma thetaExponent_apply (n : Fin g → ℤ) (e : Point3 g × (Fin g → ℂ)) :
    thetaExponentLinear2 n e = 2 * Real.pi * I * (intVecToComplex3 n ⬝ᵥ sym e.1 *ᵥ intVecToComplex3 n / 2 + intVecToComplex3 n ⬝ᵥ e.2) :=
  rfl

private def negLowerCoords (y : hNLeMul3 g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def upperCoords (y : hNLeMul3 g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def thetaPrefactor (v : Point3 g) (y : hNLeMul3 g → ℂ) : ℂ :=
  ex (negLowerCoords y ⬝ᵥ sym v *ᵥ negLowerCoords y / 2 + negLowerCoords y ⬝ᵥ upperCoords y / 2)

private def shiftedArgument (v : Point3 g) (y : hNLeMul3 g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ negLowerCoords y + upperCoords y

private lemma analyticAt_coord_fst (k : archimedeanSum g) (q : Point3 g × (hNLeMul3 g → ℂ)) :
    AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (Point3 g) (hNLeMul3 g → ℂ))).analyticAt q

private lemma analyticAt_coord_snd (k : hNLeMul3 g) (q : Point3 g × (hNLeMul3 g → ℂ)) :
    AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (Point3 g) (hNLeMul3 g → ℂ))).analyticAt q

private lemma analyticAt_sym_entry (i j : Fin g) (q : Point3 g × (hNLeMul3 g → ℂ)) :
    AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact analyticAt_coord_fst _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact analyticAt_coord_fst _ q

private lemma analyticAt_shiftedArg (q : Point3 g × (hNLeMul3 g → ℂ)) :
    AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => shiftedArgument p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => fun i => shiftedArgument p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => analyticAt_sym_entry i j q
  have h2 := fun k => analyticAt_coord_snd (g := g) k q
  simp only [shiftedArgument, Pi.add_apply, mulVec, dotProduct, negLowerCoords, upperCoords]
  fun_prop

private lemma analyticAt_thetaPrefactor (q : Point3 g × (hNLeMul3 g → ℂ)) :
    AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => thetaPrefactor p.1 p.2) q := by
  have h1 := fun i j => analyticAt_sym_entry (g := g) i j q
  have h2 := fun k => analyticAt_coord_snd (g := g) k q
  simp only [thetaPrefactor, ex, mulVec, dotProduct, negLowerCoords, upperCoords]
  fun_prop


private lemma norm_thetaExponent_le (n : Fin g → ℤ) :
    ‖thetaExponentLinear2 n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖intVecToComplex3 n‖ ^ 2 + g * ‖intVecToComplex3 n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [thetaExponent_apply]
  have hQ := (norm_dotProduct_le3 (intVecToComplex3 n) (sym e.1 *ᵥ intVecToComplex3 n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sym_mulVec_le e.1 (intVecToComplex3 n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := norm_dotProduct_le3 (intVecToComplex3 n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (intVecToComplex3 n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hFstNormMulLe : (g : ℝ) ^ 2 * ‖intVecToComplex3 n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖intVecToComplex3 n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖intVecToComplex3 n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖intVecToComplex3 n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hQuadraticNormLe : ‖intVecToComplex3 n ⬝ᵥ sym e.1 *ᵥ intVecToComplex3 n / 2 + intVecToComplex3 n ⬝ᵥ e.2‖ ≤
      ‖intVecToComplex3 n ⬝ᵥ sym e.1 *ᵥ intVecToComplex3 n‖ / 2 + ‖intVecToComplex3 n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖intVecToComplex3 n ⬝ᵥ sym e.1 *ᵥ intVecToComplex3 n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma im_dotProduct_intVec (A : CoordinateFamily g) (n : Fin g → ℤ) :
    (intVecToComplex3 n ⬝ᵥ A *ᵥ intVecToComplex3 n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, intVecToComplex3, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma norm_realCast_eq (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖intVecToComplex3 n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖intVecToComplex3 n j‖ := fun j => by simp [intVecToComplex3]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (intVecToComplex3 n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma re_thetaExponent_le {v : Point3 g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (thetaExponentLinear2 n (v, z)).re ≤ -(Real.pi * m * ‖intVecToComplex3 n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖intVecToComplex3 n‖ := by
  have hRePart2 : (thetaExponentLinear2 n (v, z)).re = -(Real.pi * (intVecToComplex3 n ⬝ᵥ sym v *ᵥ intVecToComplex3 n).im) -
      2 * Real.pi * (intVecToComplex3 n ⬝ᵥ z).im := by
    rw [thetaExponent_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [norm_realCast_eq, ← im_dotProduct_intVec] at hQ
  have hL : -(intVecToComplex3 n ⬝ᵥ z).im ≤ g * (‖intVecToComplex3 n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_dotProduct_le3 _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [hRePart2]
  nlinarith

private lemma shiftedArg_add_smul (v : Point3 g) (y η : hNLeMul3 g → ℂ) (s : ℂ) :
    shiftedArgument v (y + s • η) = shiftedArgument v y + s • shiftedArgument v η := by
  have h1 : negLowerCoords (y + s • η) = negLowerCoords y + s • negLowerCoords η := by
    ext j; simp only [negLowerCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : upperCoords (y + s • η) = upperCoords y + s • upperCoords η := by
    ext j; simp only [upperCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [shiftedArgument, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma thetaPrefactor_add_smul (v : Point3 g) (y η : hNLeMul3 g → ℂ) (s : ℂ) :
    thetaPrefactor v (y + s • η) = exp (2 * Real.pi * I *
      ((negLowerCoords y ⬝ᵥ sym v *ᵥ negLowerCoords y / 2 + negLowerCoords y ⬝ᵥ upperCoords y / 2) +
        s * (negLowerCoords η ⬝ᵥ sym v *ᵥ negLowerCoords y +
          (negLowerCoords η ⬝ᵥ upperCoords y + negLowerCoords y ⬝ᵥ upperCoords η) / 2) +
        s ^ 2 * (negLowerCoords η ⬝ᵥ sym v *ᵥ negLowerCoords η / 2 + negLowerCoords η ⬝ᵥ upperCoords η / 2))) := by
  have h1 : negLowerCoords (y + s • η) = negLowerCoords y + s • negLowerCoords η := by
    ext j; simp only [negLowerCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : upperCoords (y + s • η) = upperCoords y + s • upperCoords η := by
    ext j; simp only [upperCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := dotProduct_mulVec_symm_comm (sym_isSymm2 v) (negLowerCoords y) (negLowerCoords η)
  rw [thetaPrefactor, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma dotProduct_J_mulVec (η X : hNLeMul3 g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma thetaTerm_eq_prefactor_mul (v : Point3 g) (y : hNLeMul3 g → ℂ) (n : Fin g → ℤ) :
    thetaTerm7 (sym v) y n = thetaPrefactor v y * exp (thetaExponentLinear2 n (v, shiftedArgument v y)) := by
  have hs := sym_isSymm2 v
  have e1 : negLowerCoords y = fun j => -y (.inr j) := rfl
  have e2 : upperCoords y = fun j => y (.inl j) := rfl
  have hEmbed5 : intVecToComplex3 n = fun j => (n j : ℂ) := rfl
  simp only [thetaTerm7, thetaPrefactor, thetaExponent_apply, shiftedArgument, ex, e1, e2, hEmbed5]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma theta_eq_prefactor_mul_tsum (v : Point3 g) (y : hNLeMul3 g → ℂ) :
    complexEquality (sym v) y = thetaPrefactor v y * ∑' n, exp (thetaExponentLinear2 n (v, shiftedArgument v y)) := by
  simp only [complexEquality, thetaTerm_eq_prefactor_mul, tsum_mul_left]

private lemma summable_weighted_exp {v : Point3 g} (hWitness : v ∈ heightSubmodule g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖intVecToComplex3 n‖) * Real.exp ((thetaExponentLinear2 n (v, z)).re + r * ‖thetaExponentLinear2 n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ siegelProof g := hWitness
  obtain ⟨m, hm, hLowerBound⟩ := exists_pos_lower_bound_posDef hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hRadiusMulSqLe : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((summable_pi_prod_of_summable (fun x => (Real.exp_pos _).le)
    (summable_exp_neg_abs2 hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have hBasisNormNonneg : 0 ≤ ‖intVecToComplex3 n‖ := norm_nonneg _
  have hnorm := norm_thetaExponent_le n
  have hRePart2 := re_thetaExponent_le hLowerBound n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖intVecToComplex3 n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖intVecToComplex3 n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖intVecToComplex3 n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖intVecToComplex3 n j‖ := by simp [intVecToComplex3]
            rw [hj]
            exact norm_le_pi_norm (intVecToComplex3 n) j
        _ = g * ‖intVecToComplex3 n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg hBasisNormNonneg]
  have hProdExpEq : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hProdExpEq, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖intVecToComplex3 n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖intVecToComplex3 n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖intVecToComplex3 n‖ ^ 2 + (D + 2) * ‖intVecToComplex3 n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖intVecToComplex3 n‖ ^ 2 + (D + 2) * ‖intVecToComplex3 n‖) =
        (Real.pi * m * ‖intVecToComplex3 n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖intVecToComplex3 n‖) * Real.exp ((thetaExponentLinear2 n (v, z)).re + r * ‖thetaExponentLinear2 n‖)
      ≤ Real.exp ‖intVecToComplex3 n‖ * Real.exp ((thetaExponentLinear2 n (v, z)).re + r * ‖thetaExponentLinear2 n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖intVecToComplex3 n‖]
    _ = Real.exp (‖intVecToComplex3 n‖ + ((thetaExponentLinear2 n (v, z)).re + r * ‖thetaExponentLinear2 n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma summable_on_ball {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma thetaGradient_eq_prefactor (v : Point3 g) (y : hNLeMul3 g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (thetaExponentLinear2 n (v, shiftedArgument v y)))
    (h2 : Summable fun n => intVecToComplex3 n j * exp (thetaExponentLinear2 n (v, shiftedArgument v y))) :
    thetaGradient (sym v) y j = thetaPrefactor v y * (∑' n, intVecToComplex3 n j * exp (thetaExponentLinear2 n (v, shiftedArgument v y)) +
      negLowerCoords y j * ∑' n, exp (thetaExponentLinear2 n (v, shiftedArgument v y))) := by
  have hFactor28 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thetaTerm7 (sym v) y n =
      thetaPrefactor v y * (intVecToComplex3 n j * exp (thetaExponentLinear2 n (v, shiftedArgument v y)) +
        negLowerCoords y j * exp (thetaExponentLinear2 n (v, shiftedArgument v y))) := by
    intro n
    rw [thetaTerm_eq_prefactor_mul]
    simp only [intVecToComplex3, negLowerCoords]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thetaTerm7 (sym v) y n = _
  simp_rw [hFactor28]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma ratTheta_eq_theta (τ : CoordinateFamily g) (y : hNLeMul3 g → ℚ) : exceptionRateNNReal τ y = complexEquality τ fun i => (y i : ℂ) := by
  simp only [exceptionRateNNReal, complexEquality, thetaTerm7]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma analyticAt_theta_joint (hM : ExpSeriesAnalyticity) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) (y : hNLeMul3 g → ℂ) :
    AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => complexEquality (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := summable_weighted_exp hWitness (shiftedArgument v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((thetaExponentLinear2 n (v, shiftedArgument v y)).re + r * ‖thetaExponentLinear2 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (intVecToComplex3 n)]
  have hG := (hM (Point3 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) thetaExponentLinear2
    (v, shiftedArgument v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => (p.1, shiftedArgument p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (analyticAt_shiftedArg _)
  refine ((analyticAt_thetaPrefactor (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show thetaPrefactor p.1 p.2 * ∑' n, 1 * exp (thetaExponentLinear2 n (p.1, shiftedArgument p.1 p.2)) =
    complexEquality (sym p.1) p.2
  rw [theta_eq_prefactor_mul_tsum]
  simp only [one_mul]

private lemma analyticAt_thetaGradient_joint (hM : ExpSeriesAnalyticity) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) (y : hNLeMul3 g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => thetaGradient (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := summable_weighted_exp hWitness (shiftedArgument v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((thetaExponentLinear2 n (v, shiftedArgument v y)).re + r * ‖thetaExponentLinear2 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (intVecToComplex3 n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖intVecToComplex3 n j‖ * Real.exp ((thetaExponentLinear2 n (v, shiftedArgument v y)).re + r * ‖thetaExponentLinear2 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (intVecToComplex3 n) j]
  have hG := (hM (Point3 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) thetaExponentLinear2
    (v, shiftedArgument v y) r hr hs1).1
  have hH := (hM (Point3 g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => intVecToComplex3 n j) thetaExponentLinear2
    (v, shiftedArgument v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => (p.1, shiftedArgument p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (analyticAt_shiftedArg _)
  have hu : AnalyticAt ℂ (fun p : Point3 g × (hNLeMul3 g → ℂ) => negLowerCoords p.2 j) (v, y) :=
    (analyticAt_coord_snd _ (v, y)).neg
  refine ((analyticAt_thetaPrefactor (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, shiftedArgument p.1 p.2) ∈ Metric.ball (v, shiftedArgument v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [thetaGradient_eq_prefactor p.1 p.2 j (by simpa using summable_on_ball hs1 hp) (summable_on_ball hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma fderiv_theta_eq (hM : ExpSeriesAnalyticity) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) (y : hNLeMul3 g → ℂ) (η : hNLeMul3 g → ℂ) :
    fderiv ℂ (complexEquality (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : CoordinateFamily g) *ᵥ thetaGradient (sym v) y + (complexEquality (sym v) y / 2) • y)) := by
  have hτ := sym_isSymm2 v
  obtain ⟨r, hr, hs⟩ := summable_weighted_exp hWitness (shiftedArgument v y)
  set e0 : Point3 g × (Fin g → ℂ) := (v, shiftedArgument v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((thetaExponentLinear2 n e0).re + r * ‖thetaExponentLinear2 n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (intVecToComplex3 n)]
  obtain ⟨hA, hD⟩ := hM (Point3 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) thetaExponentLinear2 e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : Point3 g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (thetaExponentLinear2 n e) with hG
  have hsj : ∀ j, Summable fun n => intVecToComplex3 n j * exp (thetaExponentLinear2 n e0) := fun j =>
    summable_on_ball (c := fun n => intVecToComplex3 n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (intVecToComplex3 n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (thetaExponentLinear2 n e0) := by
    simpa using summable_on_ball hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, intVecToComplex3 n j * exp (thetaExponentLinear2 n e0) with hS
  set P := thetaPrefactor v y with hP
  have hW : thetaGradient (sym v) y = P • (S + G e0 • negLowerCoords y) := by
    ext j
    rw [thetaGradient_eq_prefactor v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : complexEquality (sym v) y = P * G e0 := theta_eq_prefactor_mul_tsum v y
  set w : Point3 g × (Fin g → ℂ) := (0, shiftedArgument v η) with hw
  have hFderivG : fderiv ℂ G e0 w = 2 * Real.pi * I * (shiftedArgument v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (shiftedArgument v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [thetaExponent_apply, hw, sym_zero, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [intVecToComplex3]
    ring
  have hdiff : DifferentiableAt ℂ (complexEquality (sym v)) y := by
    have h := (analyticAt_theta_joint hM hWitness y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : hNLeMul3 g → ℂ => ((v, y') : Point3 g × (hNLeMul3 g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have hLineDeriv : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => complexEquality (sym v) (y + s • η)) (fderiv ℂ (complexEquality (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hLineDeriv (by simp)
  set constantTerm := negLowerCoords y ⬝ᵥ sym v *ᵥ negLowerCoords y / 2 + negLowerCoords y ⬝ᵥ upperCoords y / 2 with hQNonneg
  set linearTerm := negLowerCoords η ⬝ᵥ sym v *ᵥ negLowerCoords y +
    (negLowerCoords η ⬝ᵥ upperCoords y + negLowerCoords y ⬝ᵥ upperCoords η) / 2 with hQLower
  set quadraticTerm := negLowerCoords η ⬝ᵥ sym v *ᵥ negLowerCoords η / 2 + negLowerCoords η ⬝ᵥ upperCoords η / 2 with hQBound
  have hLineExpansion : (fun s : ℂ => complexEquality (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (constantTerm + s * linearTerm + s ^ 2 * quadraticTerm)) * G (e0 + s • w) := by
    funext s
    rw [theta_eq_prefactor_mul_tsum, thetaPrefactor_add_smul, shiftedArg_add_smul]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (constantTerm + s * linearTerm + s ^ 2 * quadraticTerm)))
      (exp (2 * Real.pi * I * constantTerm) * (2 * Real.pi * I * linearTerm)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (constantTerm + s * linearTerm + s ^ 2 * quadraticTerm))
        (2 * Real.pi * I * linearTerm) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const linearTerm).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const quadraticTerm)).const_add constantTerm).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have hDerivAt : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have hGLineDeriv : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hDerivAt (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (constantTerm + s * linearTerm + s ^ 2 * quadraticTerm)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * constantTerm) * (2 * Real.pi * I * linearTerm) * G e0 +
        exp (2 * Real.pi * I * constantTerm) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul hGLineDeriv using 1
    simp
  rw [← hLineExpansion] at h2
  rw [h1.unique h2, hFderivG, hW, hT]
  have hPQ : exp (2 * Real.pi * I * constantTerm) = P := rfl
  rw [hPQ, dotProduct_J_mulVec]
  have e1 : (fun j => η (Sum.inr j)) = -negLowerCoords η := by ext j; simp [negLowerCoords]
  have e2 : (fun j => η (Sum.inl j)) = upperCoords η := rfl
  have hEmbed5 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : CoordinateFamily g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • upperCoords y := by
    intro V c; ext j; simp [fromRows_mulVec, upperCoords]
  have hRightBlock : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : CoordinateFamily g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • negLowerCoords y := by
    intro V c; ext j; simp [fromRows_mulVec, negLowerCoords, sub_eq_add_neg]
  rw [e1, e2, hEmbed5, hRightBlock, hQLower]
  have hSymDot : (sym v *ᵥ negLowerCoords η) ⬝ᵥ S = negLowerCoords η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, dotProduct_mulVec_symm_comm hτ]
  have hDotComm : negLowerCoords y ⬝ᵥ upperCoords η = upperCoords η ⬝ᵥ negLowerCoords y := dotProduct_comm _ _
  simp only [shiftedArgument, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, hSymDot, hDotComm]
  ring

private lemma thetaGradient_shift_lattice {v : Point3 g} (hWitness : v ∈ heightSubmodule g) (y : hNLeMul3 g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      thetaGradient (sym v) (y + fromRows (sym v) (1 : CoordinateFamily g) *ᵥ t) = κ • (thetaGradient (sym v) y - complexEquality (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := summable_weighted_exp hWitness (shiftedArgument v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖intVecToComplex3 n‖) →
      Summable fun n => c n * exp (thetaExponentLinear2 n (v, shiftedArgument v y)) := fun c hc =>
    summable_on_ball (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (thetaExponentLinear2 n (v, shiftedArgument v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => intVecToComplex3 n j * exp (thetaExponentLinear2 n (v, shiftedArgument v y)) := fun j =>
    hle (fun n => intVecToComplex3 n j) (fun n => (norm_le_pi_norm (intVecToComplex3 n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => thetaTerm7 (sym v) y n := by
    simp_rw [thetaTerm_eq_prefactor_mul]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * thetaTerm7 (sym v) y n := by
    intro j
    have hFactor28 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thetaTerm7 (sym v) y n =
        thetaPrefactor v y * (intVecToComplex3 n j * exp (thetaExponentLinear2 n (v, shiftedArgument v y)) +
          negLowerCoords y j * exp (thetaExponentLinear2 n (v, shiftedArgument v y))) := by
      intro n
      rw [thetaTerm_eq_prefactor_mul]
      simp only [intVecToComplex3, negLowerCoords]
      ring
    simp_rw [hFactor28]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : CoordinateFamily g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (sym_isSymm2 v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, thetaTerm7 τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * thetaTerm7 τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [thetaTerm7, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * thetaTerm7 τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * thetaTerm7 τ y n - t j * thetaTerm7 τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * thetaTerm7 τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, thetaGradient, complexEquality]
  ring

theorem theta_analytic_from_exp_series : ThetaAnalyticFromExpSeries := fun hM _ =>
  ⟨fun τ y => ratTheta_eq_theta τ y, fun _ hWitness y =>
    ⟨analyticAt_theta_joint hM hWitness y, fun j => analyticAt_thetaGradient_joint hM hWitness y j, fun η => fderiv_theta_eq hM hWitness y η,
      fun t => thetaGradient_shift_lattice hWitness y t⟩⟩

end Siegel2.AnalyticUniformization
