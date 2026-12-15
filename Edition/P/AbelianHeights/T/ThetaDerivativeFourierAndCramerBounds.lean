/- Reading edition
Shows that theta derivative phases have finite order, gives bounded Fourier expansions and
norm bounds for theta derivatives, and expresses Cramer row polynomials through adjugate
entries and updated-row determinants.
-/

import P.AbelianHeights.M.ModularThetaFormInterfaces
import P.AdditionalResults.B.BoundedFourierExpansionArithmetic
import P.Periods.W.WeightedThetaFourierExpansions
import P.Periods.W.WeightedThetaKernelEstimates
import P.Periods.T.ThetaJetSeriesConvergence

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.UniformityReduction

open MvPolynomial Matrix ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.VectorFiltrationSystem PeriodLatticeRealization HeightConstants Transcendence.K
open scoped Nat

variable {g M : ℕ}

theorem theta_deriv_zero_eq_phase_mul_tsum (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    weightedThetaSeries2 s M τ 0 c = ex (hcLe2 (point2 c).1 ⬝ᵥ hcLe2 (point2 c).2) *
      ∑' l, (s.map fun j => characteristicShift (point2 c) l j).prod * term τ (point2 c) l := by
  rw [weightedThetaSeries2, weightedShiftedThetaSum, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have hu : (fun j => (((l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = characteristicShift (point2 c) l := by
    funext j
    simp [characteristicShift, point2]
  have h1 : multisetMonomial s (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) =
      (s.map fun j => characteristicShift (point2 c) l j).prod := by
    rw [multisetMonomial, ← hu]
  have h2 : thetaExpTerm τ (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      (fun j => (l j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) = ex (hcLe2 (point2 c).1 ⬝ᵥ hcLe2 (point2 c).2) * term τ (point2 c) l := by
    rw [thetaExpTerm, hu, term, ex, ex, ← Complex.exp_add]
    congr 1
    simp only [dotProduct, characteristicShift, point2, hcLe2, Pi.zero_apply, zero_add, mul_add, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h1, h2]
  ring

theorem theta_phase_isOfFinOrder (c : ThetaCharacteristic g M) : IsOfFinOrder (ex (hcLe2 (point2 c).1 ⬝ᵥ hcLe2 (point2 c).2)) := by
  have h := isOfFinOrder_exp_characteristic_pairing c 0
  convert h using 3
  funext i
  simp [hcLe2]

theorem thetaDeriv_bounded_fourier (s : Multiset (Fin g)) (c : ThetaCharacteristic g M) :
    HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (Multiset.card s + 2 * g) fun ξ =>
      (M : ℂ) ^ Multiset.card s * weightedThetaSeries2 s M (periodMatrixOfCoords M ξ) 0 c := by
  have key := hasBoundedFourierExpansion_weightedThetaSum (A := Multiset.card s) c (p := fun v => (s.map v).prod)
    (w := fun l => (s.map fun j => (M : ℂ) * characteristicShift (point2 c) l j).prod) (fun v n h => ?_) (fun v l h => ?_)
    fun Ω h => ?_
  · refine (key.root_of_unity_mul (theta_phase_isOfFinOrder c)).congr fun ξ _ => ?_
    rw [theta_deriv_zero_eq_phase_mul_tsum]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, mul_assoc, tsum_mul_left]
    ring
  · induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul, Multiset.card_cons, pow_succ, mul_comm]
      exact Nat.mul_le_mul ih ((h a).trans (Nat.le_add_right n 2))
  · rw [Int.cast_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [h j])
  · refine ((summable_monomial_mul_term h.2 (point2 c) s.toList).of_norm.mul_left ((M : ℂ) ^ Multiset.card s)).congr
      fun l => ?_
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    ring

theorem norm_multiset_prod_le_pow2 {ι : Type} {s : Multiset ι} {f : ι → ℂ} {T : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ T) :
    ‖(s.map f).prod‖ ≤ T ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    have ha := h a (Multiset.mem_cons_self a s)
    exact mul_le_mul ha (ih fun i hi => h i (Multiset.mem_cons_of_mem hi)) (norm_nonneg _)
      ((norm_nonneg _).trans ha)

theorem normalized_monomial_semicontinuous (s : Multiset (Fin g)) :
    IsExpBounded2 fun x : Fin g → ℝ => (((Multiset.card s : ℕ) : ℂ) ^ Multiset.card s)⁻¹ *
      (s.map fun j => ((x j : ℝ) : ℂ)).prod := by
  intro x
  set k := Multiset.card s
  set T := ∑ i, |x i|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖(s.map fun j => ((x j : ℝ) : ℂ)).prod‖ ≤ T ^ k := norm_multiset_prod_le_pow2 fun j _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg (x i)) (Finset.mem_univ j)
  have hkPowPos : (0 : ℝ) < (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · positivity
  have h2 : T ^ k ≤ (k : ℝ) ^ k * Real.exp T := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simpa [h0] using Real.one_le_exp hT
    · have hk : (0 : ℝ) < k := by exact_mod_cast h0
      have h3 : T / k ≤ Real.exp (T / k) := by linarith [Real.add_one_le_exp (T / k)]
      calc T ^ k = (k : ℝ) ^ k * (T / k) ^ k := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hk.ne')]
        _ ≤ (k : ℝ) ^ k * Real.exp (T / k) ^ k := by gcongr
        _ = (k : ℝ) ^ k * Real.exp T := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk.ne']
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hkPowPos]
  exact h1.trans h2

theorem norm_thetaDeriv_le {K : ℕ} (hK : 0 < K) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hPos22 : ImaginaryPartLowerBound (1 / (K : ℝ)) Ω) :
    ‖weightedThetaSeries2 s M Ω 0 c‖ ≤ (Multiset.card s : ℝ) ^ Multiset.card s * 12 ^ (K * g) := by
  set k := Multiset.card s
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hA : RationalPairAbove K Ω := fun x => by
    have h := mul_le_mul_of_nonneg_left (hPos22 x) hK'.le
    rw [← mul_assoc, mul_one_div_cancel hK'.ne', one_mul] at h
    have e : ∑ i, x i ^ 2 = x ⬝ᵥ x := by simp [dotProduct, sq]
    rw [e]
    exact h
  have hm : ∀ l : Fin g → ℤ, (0 : ℝ) ≤ imaginaryQuadForm Ω fun i => (point2 c).1 i + l i := fun l => by
    refine le_trans ?_ (hPos22 fun i => (point2 c).1 i + l i)
    refine mul_nonneg (by positivity) ?_
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hb := hA.monomial_growth_bound (normalized_monomial_semicontinuous s) (point2 c) hm
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, Fintype.card_fin] at hb
  have hk : ((k : ℂ)) ^ k ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (by exact_mod_cast h0.ne')
  have e : weightedThetaSeries2 s M Ω 0 c = ex (hcLe2 (point2 c).1 ⬝ᵥ hcLe2 (point2 c).2) * (((k : ℂ)) ^ k *
      weightedThetaConstant Ω (point2 c) fun x => (((k : ℕ) : ℂ) ^ k)⁻¹ * (s.map fun j => ((x j : ℝ) : ℂ)).prod) := by
    rw [theta_deriv_zero_eq_phase_mul_tsum, weightedThetaConstant_eq_tsum]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    congr 1
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun j _ => by simp [characteristicShift])
  have h0 : ‖ex (hcLe2 (point2 c).1 ⬝ᵥ hcLe2 (point2 c).2)‖ = 1 := by simp [norm_ex, complexify_dotProduct]
  rw [e, norm_mul, h0, one_mul, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem norm_det_le_factorial_mul_pow5 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ n ! * B ^ n := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hp : ∀ σ : Equiv.Perm (Fin n), ‖∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rw [norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin n, B := by gcongr with i; exact h _ _
      _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hTermBound : ∀ σ : Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ B ^ n := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rw [one_smul]
      exact hp σ
    · rw [Units.neg_smul, one_smul, norm_neg]
      exact hp σ
  calc ∑ σ, ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n :=
        Finset.sum_le_sum fun σ _ => hTermBound σ
    _ = n ! * B ^ n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

def cramerCoeff (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenChar g M) × Fin g) (l : Fin g) : ℂ :=
  (of fun i j => thetaGradient2 τ (q.1 i) j)ᵀ.adjugate q.2 l

theorem cramerRowPoly_eq_sum (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenChar g M) × Fin g) :
    cramerRowPoly τ q = ∑ l, C (cramerCoeff τ q l) * X l := by
  set A : Matrix (Fin g) (Fin g) ℂ := of fun i j => thetaGradient2 τ (q.1 i) j
  have hB : (of fun i l => C (thetaGradient2 τ (q.1 i) l) : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ)) =
      ((C : ℂ →+* MvPolynomial (Fin g) ℂ).mapMatrix Aᵀ)ᵀ := rfl
  rw [cramerRowPoly, hB, updateRow_transpose, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec,
    ← RingHom.map_adjugate]
  rfl

theorem scaled_cramerCoeff_eq_det (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → EvenChar g M) × Fin g)
    (l : Fin g) : (M : ℂ) ^ (g - 1) * cramerCoeff τ q l =
      (((M : ℂ) • (of fun i j => thetaGradient2 τ (q.1 i) j)ᵀ).updateRow l (Pi.single q.2 1)).det := by
  rw [← adjugate_apply, adjugate_smul, Fintype.card_fin]
  rfl

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.UniformityReduction
