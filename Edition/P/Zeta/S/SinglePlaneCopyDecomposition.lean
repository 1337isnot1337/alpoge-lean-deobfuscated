/- Reading edition
For a single marked plane, shows every index is the top or lower coordinate, the pair of
coordinates stays nondegenerate, and most primes admit reductions agreeing with integer
lifts up to τ.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.Zeta.S.SinglePlaneExpansionDistribution
import P.ZeroEstimates.C.CoupledModularShiftApproximations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nondegenerate_coord_family {q : σ → ℕ} [∀ α, NeZero (q α)] {X : SampleDomain → Box q} (hX : Uniform2 X) (α : σ) :
    Uniform2 fun o => X o α := by
  exact ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := fun β o => X o β)).mp hX).1 α

theorem lo_not_top (e : PairDecomposition Unit Empty σ) : ¬ e.IsUpperIndex (e.lo ()) := by
  rintro ⟨π, h⟩
  simp [PairDecomposition.up, PairDecomposition.lo] at h

theorem eq_up_or_eq_lo (e : PairDecomposition Unit Empty σ) (α : σ) : α = e.up () ∨ α = e.lo () := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨⟨⟩, i⟩ | x
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact x.elim

theorem nondegenerate_up_lo_pair (e : PairDecomposition Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : SampleDomain → Box q}
    (hX : Uniform2 X) : Uniform2 (pair2 (fun o => X o (e.up ())) (fun o => X o (e.lo ()))) := by
  have hUpNeLo : e.up () ≠ e.lo () := fun h => lo_not_top e ⟨(), h⟩
  have hbij : Function.Bijective fun b : Box q => (b (e.up ()), b (e.lo ())) := by
    constructor
    · intro b b' h
      simp only [Prod.mk.injEq] at h
      funext α
      rcases eq_up_or_eq_lo e α with rfl | rfl
      · exact h.1
      · exact h.2
    · rintro ⟨x, y⟩
      refine ⟨Function.update (Function.update (0 : Box q) (e.up ()) x) (e.lo ()) y, ?_⟩
      simp [Function.update_of_ne hUpNeLo]
  exact Locality.nondegenerate_comp_equiv hX (Equiv.ofBijective _ hbij)

theorem comap_shear_stack_y_eq_box (e : PairDecomposition Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {sc : InfiniteDepthScaling}
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (st α)) (s : ℤ) (X : SampleDomain → Box q) :
    (comap2 (e.shearMatrix s) (e.shear_matrix_balanced s) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X =
      (J (e.up ())).Y (fun o => e.shearMatrix s (X o) (e.up ())) ⊞₂ (J (e.lo ())).Y (fun o => X o (e.lo ())) := by
  have hlo : (fun o => e.shearMatrix s (X o) (e.lo ())) = fun o => X o (e.lo ()) :=
    funext fun o => PairDecomposition.shear_matrix_of_not_upper e s (X o) (e.lo ()) (lo_not_top e)
  show (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => e.shearMatrix s (X o)) = _
  rw [stack_eq_up_add_lo e]
  exact congrArg (_ ⊞₂ ·) (congrArg (J (e.lo ())).Y hlo)

theorem exists_good_reductions_up_lo (e : PairDecomposition Unit Empty σ) {sc : InfiniteDepthScaling} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (st α)) {X : SampleDomain → Box q} (hX : Uniform2 X)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E₁ E₂ : SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (pair2 E₁ E₂) ∧
      prob (fun o => E₁ o ≠ project2 _ (lift2 fun o => X o (e.up ())) o) ≤ sc.τ ∧
      prob (fun o => E₂ o ≠ project2 _ (lift2 fun o => X o (e.lo ())) o) ≤ sc.τ := by
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
  have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have hq : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (q α) ≤ sc.τ := by
    intro α
    have hQAlphaPos : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ hQAlphaPos]
    push_cast
    linarith only [hPowLeYPow, hPPowNonneg, (J α).hat]
  obtain ⟨E₁, E₂, hE, h₁, h₂, -⟩ := exists_pair_shift_approximation (nondegenerate_up_lo_pair e hX) ((P : ℕ) ^ sc.n)
  exact ⟨E₁, E₂, hE, h₁.trans (hq _), h₂.trans (hq _)⟩

theorem thirty_div_le_neg_rpow {T : ℝ} (hT : 100 ≤ T) : 30 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have hTPos4 : 0 < T := by linarith
  have hLogHundredLeLogT : Real.log 100 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h4 : 4 * Real.log 30 ≤ 3 * Real.log 100 := by
    have h1 : Real.log ((30 : ℝ) ^ 4) ≤ Real.log ((100 : ℝ) ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have e1 : 30 / T = Real.exp (Real.log 30 - Real.log T) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log hTPos4]
  have e2 : ((1 / 3 : ℝ)) ^ 5 = 1 / 243 := by norm_num
  rw [e1, Real.rpow_def_of_pos hTPos4, e2]
  apply Real.exp_le_exp.2
  linarith

theorem scale_bounds_of_large_lambda {T G t Λ : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (ht : 1 ≤ t) (hΛ : (t * G * T) ^ 1000 ≤ Λ) :
    (G * T ^ 2) ^ 10 ≤ Λ ∧
    (t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 100 ≤ Λ ∧
    ((t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 10 +
        (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 2000 * (3 * G) * (2 * (3 * G) / (1 / T))) /
      ((8 * (3 * G) * T ^ 2)⁻¹ * Λ) ≤ 1 / 4 ∧
    T ^ 6 ≤ Λ / 100 := by
  have hG : 100 ≤ G := hT.trans hTLeG
  have hTPos4 : 0 ≤ T := by linarith
  have hGNonneg : 0 ≤ G := by linarith
  have htNonneg : 0 ≤ t := by linarith
  have htT : 1 ≤ t * T := by nlinarith
  have hOneLeTMulG : 1 ≤ t * G := by nlinarith
  have hGLeProduct : G ≤ t * G * T := by
    calc G = G * 1 := by ring
      _ ≤ G * (t * T) := mul_le_mul_of_nonneg_left htT hGNonneg
      _ = t * G * T := by ring
  have hTLeProduct : T ≤ t * G * T := by
    calc T = T * 1 := by ring
      _ ≤ T * (t * G) := mul_le_mul_of_nonneg_left hOneLeTMulG hTPos4
      _ = t * G * T := by ring
  have htTLe : t * T ≤ t * G * T := by
    calc t * T = t * T * 1 := by ring
      _ ≤ t * T * G := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t * G * T := by ring
  have hHundredSqLeGT : 100 * 100 ≤ G * T := mul_le_mul hG hT (by norm_num) hGNonneg
  have hGTLe : G * T ≤ t * G * T := by
    calc G * T = G * T * 1 := by ring
      _ ≤ G * T * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = t * G * T := by ring
  have hGTSqLe : G * T ^ 2 ≤ (t * G * T) ^ 2 := by
    have e : G * T ^ 2 = (G * T) * T := by ring
    rw [e, sq]
    exact mul_le_mul hGTLe hTLeProduct hTPos4 (by positivity)
  have hGTSqPos : 0 < G * T ^ 2 := by positivity
  have hOneLeGTSq : 1 ≤ G * T ^ 2 := by nlinarith
  have hK : 2000 * (3 * G) * (2 * (3 * G) / (1 / T)) = 36000 * (G * (G * T)) := by
    have hTNeZero : T ≠ 0 := by positivity
    field_simp
    ring
  have hK1 : G * (G * T) ≤ (t * G * T) ^ 2 := by
    rw [sq]; exact mul_le_mul hGLeProduct hGTLe (by positivity) (by positivity)
  have hc0 : 0 < 8 * (3 * G) * T ^ 2 := by positivity
  have hcx : 8 * (3 * G) * T ^ 2 ≤ 24 * (t * G * T) ^ 2 := by nlinarith
  have hinv : 1 / (G * T ^ 2) ≤ 1 := by rw [div_le_iff₀ hGTSqPos]; linarith
  have hInvGTSqNonneg : 0 ≤ 1 / (G * T ^ 2) := by positivity
  have hLogGTSqNonneg : 0 ≤ Real.log (G * T ^ 2) := Real.log_nonneg hOneLeGTSq
  have hLogGTSqLeProductSq : Real.log (G * T ^ 2) ≤ (t * G * T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos hGTSqPos
    linarith
  rw [hK]
  generalize Real.log (G * T ^ 2) = L at hLogGTSqNonneg hLogGTSqLeProductSq ⊢
  generalize 1 / (G * T ^ 2) = I at hinv hInvGTSqNonneg ⊢
  generalize 8 * (3 * G) * T ^ 2 = c at hc0 hcx ⊢
  generalize t * G * T = x at hGLeProduct hTLeProduct htTLe hGTLe hGTSqLe hK1 hcx hLogGTSqLeProductSq hΛ ⊢
  have hx : 10000 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hXPowMono : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hXLeFourthPow : x ≤ x ^ 4 := by simpa using hXPowMono (a := 1) (b := 4) (by norm_num)
  have hScaledLLeProduct : (10 : ℝ) ^ 4 * (G + G + 1) * L ≤ x * (3 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]) (by linarith)
      (by positivity) hx0) hLogGTSqLeProductSq hLogGTSqNonneg (by positivity)
  have hB0 : 0 ≤ G + G + 10 ^ 4 * (G + G + 1) * L := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by linarith : (0 : ℝ) ≤ G + G + 1)) hLogGTSqNonneg
    linarith
  have hScaledSumLeFiveXFourth : G + G + 10 ^ 4 * (G + G + 1) * L ≤ 5 * x ^ 4 := by
    have e : x * (3 * x) * x ^ 2 = 3 * x ^ 4 := by ring
    linarith
  generalize G + G + 10 ^ 4 * (G + G + 1) * L = B at hB0 hScaledSumLeFiveXFourth ⊢
  have hS0 : 0 ≤ G + G + I + B + 1 := by linarith
  have hSumLeNineXFourth : G + G + I + B + 1 ≤ 9 * x ^ 4 := by linarith
  have hMNonneg : 0 ≤ t * (G + G + I + B + 1) * T := by positivity
  have hMLeXSixth : t * (G + G + I + B + 1) * T ≤ x ^ 6 := by
    calc t * (G + G + I + B + 1) * T = (G + G + I + B + 1) * (t * T) := by ring
      _ ≤ (9 * x ^ 4) * x := mul_le_mul hSumLeNineXFourth htTLe (by positivity) (by positivity)
      _ = 9 * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 6 := by ring
  generalize t * (G + G + I + B + 1) * T = M at hMNonneg hMLeXSixth ⊢
  have hK2 : 36000 * (G * (G * T)) ≤ 4 * x ^ 4 := by
    have hx2 : 10000 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 9000)]
  generalize 36000 * (G * (G * T)) = K at hK2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (G * T ^ 2) ^ 10 ≤ (x ^ 2) ^ 10 := pow_le_pow_left₀ hGTSqPos.le hGTSqLe 10
      _ = x ^ 20 := by ring
      _ ≤ x ^ 1000 := hXPowMono (by norm_num)
      _ ≤ Λ := hΛ
  · calc M ^ 100 ≤ (x ^ 6) ^ 100 := pow_le_pow_left₀ hMNonneg hMLeXSixth 100
      _ = x ^ 600 := by ring
      _ ≤ x ^ 1000 := hXPowMono (by norm_num)
      _ ≤ Λ := hΛ
  · have hMTenthLeXPowSixty : M ^ 10 ≤ x ^ 60 := by
      calc M ^ 10 ≤ (x ^ 6) ^ 10 := pow_le_pow_left₀ hMNonneg hMLeXSixth 10
        _ = x ^ 60 := by ring
    have hNineXFourthLeXPowSixty : 9 * x ^ 4 ≤ x ^ 60 := by
      calc 9 * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
        _ ≤ x ^ 60 := hXPowMono (by norm_num)
    have hN : M ^ 10 + B + K ≤ 2 * x ^ 60 := by linarith
    have key : 4 * (M ^ 10 + B + K) * c ≤ Λ := by
      calc 4 * (M ^ 10 + B + K) * c ≤ 4 * (2 * x ^ 60) * (24 * x ^ 2) :=
            mul_le_mul (by linarith) hcx hc0.le (by positivity)
        _ = 192 * x ^ 62 := by ring
        _ ≤ x * x ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 63 := by ring
        _ ≤ x ^ 1000 := hXPowMono (by norm_num)
        _ ≤ Λ := hΛ
    rw [div_le_iff₀ (mul_pos (inv_pos.2 hc0) hLambdaPos)]
    calc M ^ 10 + B + K = 1 / 4 * (c⁻¹ * (4 * (M ^ 10 + B + K) * c)) := by
          rw [mul_comm (4 * (M ^ 10 + B + K)) c, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_mul]; ring
      _ ≤ 1 / 4 * (c⁻¹ * Λ) := by gcongr
  · rw [le_div_iff₀ (by norm_num)]
    calc T ^ 6 * 100 ≤ x ^ 6 * x := mul_le_mul (pow_le_pow_left₀ hTPos4 hTLeProduct 6) (by linarith) (by norm_num) (by positivity)
      _ = x ^ 7 := by ring
      _ ≤ x ^ 1000 := hXPowMono (by norm_num)
      _ ≤ Λ := hΛ

end ZetaTheory.WeightedStepFiberCompatibility.Approximation15
