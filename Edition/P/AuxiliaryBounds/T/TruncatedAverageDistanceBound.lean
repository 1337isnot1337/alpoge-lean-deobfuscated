/- Reading edition
Combines elementary numeric estimates to bound the distance between a scaled truncated
filtration average and a target point by errors depending on profile bounds and the count.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
import P.AuxiliaryBounds.I.InterpolatedReductionDistanceBound
public import P.ZeroEstimates.U.UnipotentShearMatrix
public import P.AuxiliaryBounds.R.ReducedFiltrationInterpolationBound
import P.AuxiliaryBounds.I.IntegerMatrixPencilExpansion
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.AuxiliaryBounds.T.ThreePointChartDataAtSix
import P.Auxiliary.C.ColumnSpanFiltration
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

private theorem div_scaled_lambda_le_eighth {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 4) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have hXPos : 0 < X := by linarith
  have h5 : (300 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have hXPowNonneg : 0 ≤ X ^ 5 := by positivity
  have key : 1280000 * X ^ 5 ≤ Λ := by
    have e : X ^ 10 = X ^ 5 * X ^ 5 := by ring
    nlinarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 4 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 4 * (64 * X) = 1280000 * X ^ 5 := by ring
  linarith

private theorem product_bound_le_pow_four {X k r b L : ℝ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hr : 0 ≤ r) (hKRLe : k * r ≤ X) (hb : b ≤ X)
    (hL : L ≤ X) : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) ≤ 20000 * X ^ 4 := by
  have ha0 : 0 ≤ k * r := mul_nonneg hk hr
  have hsq : (k * r) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 hKRLe 2
  have h1 : (k * r) ^ 2 * L ≤ X ^ 2 * X := by
    calc (k * r) ^ 2 * L ≤ (k * r) ^ 2 * X := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hsq (by linarith)
  have h2 : b + 2000 * (k * r) ^ 2 * L ≤ X + 2000 * X ^ 3 := by nlinarith
  have hY : 0 ≤ X + 2000 * X ^ 3 := by positivity
  have h3 : 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * X * (X + 2000 * X ^ 3) := by
    calc 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * (k * r) * (X + 2000 * X ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * X * (X + 2000 * X ^ 3) := mul_le_mul_of_nonneg_right (by linarith) hY
  have h4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have e : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) = 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) := by ring
  rw [e]
  nlinarith

private theorem common_product_upper_bounds {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

private theorem le_one_of_sq_le_half {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

set_option maxHeartbeats 800000 in
theorem dist_truncated_average_le (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (hb : ∀ α, IsDecreasingProfile n (b α)) (hOneLeScale9 : 1 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper) (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    {k : ℕ} (hk : 3 ≤ k) (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      μ ≤ scale12 ∧ 2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (c : Fin k → ℤ) (hc : Function.Injective c) (u : ℤ) (hu : ∀ v, c v ≠ u)
    (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) (hLogU : Real.log (1 + |(u : ℝ)|) ≤ T)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective (fun v => (c v : ZMod P)) ∧ ∀ v, (c v : ZMod P) ≠ u)
    (D : LocalModels.Data2 w.A.M k) (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.A.isFiniteBasic (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : SampleDomain → ℤ} {τ₀ τ' density2 : ℝ} (hVLeft : Loc V₀)
    (hVZeroErrorLe : prob (fun ω => V₀ ω ≠ V none ω + u * V (some (.inr j)) ω) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.A.M.F} (hx₀ : x.mean2 = 0) (hxA : w.PathApproximation x R B e)
    (hx : ω.ForMostGoodPrimes density2 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n),
      Bounds5 τ' E' (fun α => Option.elim α V₀ fun β => V (some β)) → dist (w.A.restrictValue P x) (w.coneSum2 P n b E') ≤ e)
    (hε : density2 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ) (hTauSmall3 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2) x ≤ 3 * (e₁ + e) + 2 * scale12 * T / k + 10 := by
  classical
  have hkPos : 0 < k := by omega
  have hkRealPos : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hKGeOne : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.d.D_nonneg (hfin ⟨0, hkPos⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have hRNonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hkPos⟩)
  have hTNonneg : 0 ≤ T := by linarith only [hT]
  set shiftMatrix : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -(c v); 0, 1] with hzSpec3
  set maxRadius : ℕ := Finset.univ.sup D.R with hMaxDef4
  have hRadiusLeMax : ∀ v, D.R v ≤ maxRadius := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint ℚ := fun v => ((c v : ℚ) : OnePoint ℚ) with hnd
  have hNodeInjective : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set nodeValues : OnePoint ℚ → w.A.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with hLiftDef3
  have hNodeValuesEq : ∀ v, nodeValues (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [hLiftDef3, dif_pos hex]
    rw [hNodeInjective hex.choose_spec]
  have hEvalEq : D.supportFiltration.eval2 ((u : ℚ), 1) = vectorJet nd nodeValues maxRadius ((u : ℚ) : OnePoint ℚ) := by
    unfold vectorJet
    rw [truncatedSupportFiber_eq_filtration D (Finset.univ.image nd) nodeValues maxRadius nd (by simp) (fun v => by simp [LocalModels.Data2.ratio_scalar_descends, hg, shear6, hnd, LocalModels.point2])
      (fun v => (hNodeValuesEq v).symm) hRadiusLeMax]
    rfl
  have hDetOne : ∀ v, (shiftMatrix v).det = 1 := by
    intro v
    simp [hzSpec3, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => shiftMatrix v 0 0 * shiftMatrix v' 0 1 - shiftMatrix v 0 1 * shiftMatrix v' 0 0 ≠ 0 := by
    intro v v' hNe17
    simp only [hzSpec3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hNe17 (hc (by linarith))
  set Hn : ℕ := Finset.univ.sup (fun v => (c v).natAbs) + 1 with hOneLeHn8
  have hH : ∀ v, matrixHeight (shiftMatrix v) ≤ Hn := by
    intro v
    unfold matrixHeight
    apply Finset.sup_le
    rintro ⟨i, i'⟩ -
    have hle : (c v).natAbs ≤ Finset.univ.sup (fun v => (c v).natAbs) :=
      Finset.le_sup (f := fun v => (c v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases i' <;> simp [hzSpec3, hOneLeHn8] <;> omega
  have hoff : ∀ v, shiftMatrix v 0 0 * u + shiftMatrix v 0 1 * 1 ≠ 0 := by
    intro v
    simp only [hzSpec3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hu v (by linarith)
  have hNodeVanish : ∀ v, evalFirstRow (shiftMatrix v) (LocalModels.point2 (nd v)) = 0 := by
    intro v
    simp [evalFirstRow, hzSpec3, hnd, LocalModels.point2]
  have hNodeValuesFinite : ∀ v, w.A.isFiniteBasic (nodeValues (nd v)) := fun v => by rw [hNodeValuesEq]; exact hfin v
  have hNodeValuesIntegral : ∀ v, LocalModels.IsIntegerStep (nodeValues (nd v)) maxRadius := fun v => by rw [hNodeValuesEq]; exact (D.int v).mono (hRadiusLeMax v)
  obtain ⟨hFf, hFApplied, hFAux, reductionDefect, hDefectSpec, hDefectAux, hReductionLemma⟩ := reduction_vectorJet_dist_sq_le w.additionLawsExistIff shiftMatrix hDetOne hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd hNodeVanish nodeValues hNodeValuesFinite hNodeValuesIntegral ((u : ℚ) : OnePoint ℚ) (by simp [LocalModels.point2])
  have hMatrixEstimate := vectorJet_degree_le w.additionLawsExistIff shiftMatrix hDetOne hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd hNodeVanish nodeValues hNodeValuesFinite hNodeValuesIntegral ((u : ℚ) : OnePoint ℚ) (by simp [LocalModels.point2])
  set F := vectorJet nd nodeValues maxRadius ((u : ℚ) : OnePoint ℚ) with hFEq5
  rw [hEvalEq]
  have hMaxRadiusLeR : (maxRadius : ℝ) ≤ R := by
    obtain ⟨v, -, hWitness⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hkPos⟩, Finset.mem_univ _⟩ D.R
    have e : (maxRadius : ℝ) = D.R v := by rw [hMaxDef4, hWitness]
    rw [e]
    exact hR v
  have hLogHnLeT : Real.log Hn ≤ T := by
    obtain ⟨v, -, hWitness⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hkPos⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
    have e : (Hn : ℝ) = 1 + |(c v : ℝ)| := by
      rw [hOneLeHn8, hWitness]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact hLogBound28 v
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    rw [hOneLeHn8]
    push_cast
    linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.sup fun v => (c v).natAbs : ℕ) : ℝ))]
  set scale : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with hSAux6
  have hScalePowLeLambda : scale ^ 10 ≤ ω.Λ := hΛ
  have hMaxRadiusNonneg : (0 : ℝ) ≤ maxRadius := Nat.cast_nonneg _
  obtain ⟨hThreeHundredLeScale, hLinearSumLeScale, hBS, hkMulLeScale, hScaleAux⟩ : 300 ≤ scale ∧ (k : ℝ) + T + R + B + 1 ≤ scale ∧ (k : ℝ) * B ≤ scale ∧
      (k : ℝ) * maxRadius ≤ scale ∧ 2 * R + 1 ≤ scale := common_product_upper_bounds (by exact_mod_cast hk) hRNonneg hB0 hT hMaxRadiusLeR
  have hScalePos : 0 < scale := lt_of_lt_of_le (by norm_num) hThreeHundredLeScale
  have hSumDLeKB : ∑ v, w.d.D (nodeValues (nd v)) ≤ k * B := by
    calc ∑ v, w.d.D (nodeValues (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [hNodeValuesEq]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : Real.log (2 * Hn * k * maxRadius) ≤ scale := by
    rcases Nat.eq_zero_or_pos maxRadius with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact hScalePos.le
    · have hOneLeBase : (1 : ℝ) ≤ maxRadius := by exact_mod_cast hpos
      have hHnPos : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos hOneLeHn
      rw [Real.log_mul (mul_pos (mul_pos      two_pos hHnPos) hkRealPos).ne' (lt_of_lt_of_le one_pos hOneLeBase).ne',
        Real.log_mul (mul_pos two_pos         hHnPos).ne' hkRealPos.ne', Real.log_mul two_ne_zero hHnPos.ne']
      have hLogTwoLeOne : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos    (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have hLogLeSubOne := Real.log_le_sub_one_of_pos hkRealPos
      have hLogBaseLeSubOne := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeBase)
      linarith only [hLogTwoLeOne, hLogLeSubOne, hLogBaseLeSubOne, hLogHnLeT, hMaxRadiusLeR, hLinearSumLeScale, hB0]
  have hHeightLeT : ht ((u, 1) : ℤ × ℤ) ≤ T := by
    unfold ht
    show Real.log ((max u.natAbs (1 : ℤ).natAbs : ℕ) : ℝ) ≤ T
    rw [Int.natAbs_one]
    have hm1 : (1 : ℝ) ≤ ((max u.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have hMaxAbsLe : ((max u.natAbs 1 : ℕ) : ℝ) ≤ 1 + |(u : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
      exact max_le (by linarith only [abs_nonneg (u : ℝ)]) (by linarith only [abs_nonneg (u : ℝ)])
    exact (Real.log_le_log (lt_of_lt_of_le one_pos hm1) hMaxAbsLe).trans hLogU
  have hsq : ((k : ℝ) * maxRadius) ^ 2 ≤ scale ^ 2 := pow_le_pow_left₀ (mul_nonneg hkRealPos.le hMaxRadiusNonneg) hkMulLeScale 2
  have hDF : w.d.D F ≤ 2002 * scale ^ 3 := by
    have h1 : ((k : ℝ) * maxRadius) ^ 2 * ht ((u, 1) : ℤ × ℤ) ≤ scale ^ 2 * scale :=
      (mul_le_mul_of_nonneg_left hHeightLeT (sq_nonneg _)).trans (mul_le_mul hsq (by linarith only [hLinearSumLeScale, hKGeOne, hRNonneg, hB0]) hTNonneg (sq_nonneg _))
    have h2 : ((k : ℝ) * maxRadius) ^ 2 * Real.log (2 * Hn * k * maxRadius) ≤ scale ^ 2 * scale :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hsq hScalePos.le)
    have h3 : scale ≤ scale ^ 3 := le_self_pow₀ (by linarith only [hThreeHundredLeScale]) (by norm_num)
    have e : scale ^ 2 * scale = scale ^ 3 := by ring
    linarith only [hMatrixEstimate, hSumDLeKB, hBS, h1, h2, h3, e]
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hFirstMomentBound : |F.mean2| ≤ k * maxRadius := (hFApplied.norm_le_of_boundedBy hm).2
  have hIR := IsRat.center2 w.additionLawsExistIff hFf hFApplied
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have hKappaCast : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have hScaledCenteredRat : IsRat w.d (κ • F.center2) (2 * maxRadius) (2002 * scale ^ 3) := by
    have h : IsRat w.d (κ • F.center2) (κ * (k * maxRadius + |F.mean2|)) (κ * w.d.D F) := by
      refine ⟨hIR.fin.smul κ, by rw [Filtration2.degree_smul, hIR.mean, mul_zero], hIR.range.smul κ, ?_⟩
      have h := w.d.D_smul_translate κ 0 F.center2
      rw [Filtration2.translate_zero] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left hIR.ht κ.2
    refine h.mono ?_ ?_
    · rw [hKappaCast, inv_mul_le_iff₀ hkRealPos]
      linarith only [hFirstMomentBound]
    · rw [hKappaCast]
      have hDFNonneg : 0 ≤ w.d.D F := w.d.D_nonneg hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hKGeOne) hDFNonneg
      linarith only [this, hDF]
  have hScaledCenteredApprox : w.PathApproximation (κ • F.center2) (2 * maxRadius) (2002 * scale ^ 3) 0 := ⟨_, hScaledCenteredRat, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * scale) with hK
  have hKPos : 0 < K := by positivity
  have hMostDefectLtK : ω.ForMostGoodPrimes (1 / 8) fun P => reductionDefect P < K := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) (PrimeWeights2.forMost_lt_of_weighted_log_sum (ω := ω) reductionDefect hDefectSpec hKPos (hDefectAux ω.S)) ?_
      (fun P _ h => h)
    exact div_scaled_lambda_le_eighth hThreeHundredLeScale hScalePowLeLambda (product_bound_le_pow_four (by linarith only [hThreeHundredLeScale]) hkRealPos.le hMaxRadiusNonneg hkMulLeScale (hSumDLeKB.trans hBS) hL)
  have hMostUniv := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => hCover18 v)
  have hMostConj := PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := ω) hx hMostUniv) hMostPrimes3) hMostDefectLtK
  have hMostCombined : ω.ForMostGoodPrimes (density2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.A.restrictValue P x) (w.A.restrictValue P (κ • F.center2)) ≤ e₁ + e + 2 * scale12 * T / k + 1 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hMostConj le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, hAllNodes⟩, hGenCond⟩, hDefectLtK⟩
    have h7 := ω.primeGe P hP
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    have hNoneSomePair := bounds_rowShear hE (i := none) (j := some (.inr j)) (by simp) u
      (V' := fun α => Option.elim α V₀ fun β => V (some β)) hVZeroErrorLe
      (fun α hα => by cases α with
        | none => exact absurd rfl hα
        | some β => rfl) hτ' hτ
    have hpr := dist_fibreInterp_reduce_le w P h7 hT (hn P hP) j hcard b hb hOneLeScale9 hLowerBound17
      (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (hPrimeCondition3 P hP)⟩) hint hk hEval13
      E hE.1 c hGenCond.1 (fun v => D.z v) (fun v => hAllNodes v (Finset.mem_univ v) E hE) u x (hxP _ hNoneSomePair)
    have hCastInjective : Function.Injective fun v => (c v : algClosureZMod P) := by
      intro a a' h
      apply hGenCond.1
      apply (algebraMap (ZMod P) (algClosureZMod P)).injective
      simpa [map_intCast] using h
    set reducedNodes : Fin k → OnePoint (algClosureZMod P) := fun v => ((c v : algClosureZMod P) : OnePoint (algClosureZMod P)) with hNodup
    have hReducedNodesInjective : Function.Injective reducedNodes := fun a a' h => hCastInjective (OnePoint.coe_injective h)
    set z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, reducedNodes v = s then w.A.restrictValue P (D.z h.choose) else 0 with hzPrimeDef
    have hz' : ∀ v, z' (reducedNodes v) = w.A.restrictValue P (nodeValues (nd v)) := by
      intro v
      have hex : ∃ v', reducedNodes v' = reducedNodes v := ⟨v, rfl⟩
      simp only [hzPrimeDef, dif_pos hex]
      rw [hReducedNodesInjective hex.choose_spec, hNodeValuesEq]
    have hPairwiseMinorNotDvd : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ shiftMatrix v 0 0 * shiftMatrix v' 0 1 - shiftMatrix v 0 1 * shiftMatrix v' 0 0 := by
      intro v v' hNe17 hdvd
      have e : shiftMatrix v 0 0 * shiftMatrix v' 0 1 - shiftMatrix v 0 1 * shiftMatrix v' 0 0 = c v - c v' := by
        simp only [hzSpec3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply hNe17
      apply hGenCond.1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c v - c v') P).2 hdvd
      push_cast at h0
      exact sub_eq_zero.1 h0
    have hEvalNotDvd : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ shiftMatrix v 0 0 * ((u, 1) : ℤ × ℤ).1 + shiftMatrix v 0 1 * ((u, 1) : ℤ × ℤ).2 := by
      intro v hdvd
      have e : shiftMatrix v 0 0 * ((u, 1) : ℤ × ℤ).1 + shiftMatrix v 0 1 * ((u, 1) : ℤ × ℤ).2 = u - c v := by
        simp only [hzSpec3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply hGenCond.2 v
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - c v) P).2 hdvd
      push_cast at h0
      exact (sub_eq_zero.1 h0).symm
    have hReducedNodesVanish : ∀ v, evalFirstRow (shiftMatrix v) (LocalModels.point2 (reducedNodes v)) = 0 := by
      intro v
      simp [evalFirstRow, hzSpec3, hNodup, LocalModels.point2]
    have hReductionAtU := hReductionLemma P hPairwiseMinorNotDvd hEvalNotDvd reducedNodes hReducedNodesVanish z' hz' ((u : algClosureZMod P) : OnePoint (algClosureZMod P)) (by simp [LocalModels.point2])
    have hint' : ∀ s ∈ Finset.univ.image reducedNodes, LocalModels.IsIntegerStep (z' s) maxRadius := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hz']
      exact ArithmeticModel.bounded_by_reduce P (hNodeValuesIntegral v)
    have hfz : vectorJet reducedNodes z' maxRadius ((u : algClosureZMod P) : OnePoint (algClosureZMod P)) =
        hDataZ (P : ℕ) c (fun v => w.A.restrictValue P (D.z v)) u := by
      unfold vectorJet
      rw [← supportFiberLimit_eq_truncated (P : ℕ) _ z' _ hint']
      unfold hDataZ
      rfl
    rw [hfz] at hReductionAtU
    have hDistInterpLeOne : dist (w.A.restrictValue P F) (hDataZ (P : ℕ) c (fun v => w.A.restrictValue P (D.z v)) u) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * maxRadius * reductionDefect P ≤ 1 / 2 := by
        have h1 := mul_le_mul hkMulLeScale hDefectLtK.le (hDefectSpec P) hScalePos.le
        have e : scale * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * maxRadius * reductionDefect P = 4 * ((k : ℝ) * maxRadius * reductionDefect P) := by ring
        linarith only [h1, e, e2]
      exact le_one_of_sq_le_half hReductionAtU h4 dist_nonneg
    have hDistScaledBound : dist (w.A.restrictValue P F) (w.A.restrictValue P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * scale12 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add hDistInterpLeOne hpr)
    have hUnitMass : mass2 ((w.A.res P).M.Sub Unit) = 1 := by simpa using lattice_unitDim_pi (ρ := Unit) (w.A.res P).mass
    have hScaledCenteredEq : ((k : ℝ≥0) • x).center2 = (k : ℝ≥0) • x := by
      unfold Filtration2.center2
      rw [Filtration2.degree_smul, hx₀, mul_zero, neg_zero, Filtration2.translate_zero]
    have hc1 : dist (w.A.restrictValue P ((k : ℝ≥0) • x)) (w.A.restrictValue P F).center2 ≤ 1 + (k * e₁ + 2 * scale12 * T + k * e) := by
      rw [← hScaledCenteredEq, Lift.reduce_centered]
      exact (Filtration2.dist_truncation_le hUnitMass _ _).trans (by rw [dist_comm]; exact hDistScaledBound)
    have hxk : w.A.restrictValue P x = κ • w.A.restrictValue P ((k : ℝ≥0) • x) := by
      rw [ArithmeticModel.reduce_smul, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast hkPos.ne'), one_smul]
    rw [ArithmeticModel.reduce_smul, Lift.reduce_centered, hxk, MetricCone.dist_smul_smul, hKappaCast]
    have hkInvLeOne : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hKGeOne
    calc (k : ℝ)⁻¹ * dist (w.A.restrictValue P ((k : ℝ≥0) • x)) (w.A.restrictValue P F).center2
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * scale12 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * scale12 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * scale12 * T / k + 1 := by linarith only [hkInvLeOne]
  have hBudgetNonneg : 0 ≤ density2 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hMostPrimes3
  have hEpsSumLeHalf : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, hBudgetNonneg, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [hEpsSumLeHalf, hε0, hkRealPos]
    obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists (ω := ω) (hCover18 ⟨0, hkPos⟩) hlt
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    exact dist_nonneg.trans (hQ E hE)
  have hRatioLeEighth : (B + 2002 * scale ^ 3 + 2000 * scale * (2 * scale / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    refine div_scaled_lambda_le_eighth hThreeHundredLeScale hScalePowLeLambda ?_
    have hBLeScale : B ≤ scale := by linarith only [hLinearSumLeScale, hKGeOne, hT, hRNonneg]
    have h1 : scale ≤ scale ^ 4 := le_self_pow₀ (by linarith only [hThreeHundredLeScale]) (by norm_num)
    have h2 : scale ^ 2 ≤ scale ^ 4 := pow_le_pow_right₀ (by linarith only [hThreeHundredLeScale]) (by norm_num)
    have h3 : scale ^ 3 ≤ scale ^ 4 := pow_le_pow_right₀ (by linarith only [hThreeHundredLeScale]) (by norm_num)
    have e : 2000 * scale * (2 * scale / (1 / 4)) = 16000 * scale ^ 2 := by field_simp; ring
    have h4 : 0 ≤ scale ^ 4 := by positivity
    rw [e]
    linarith only [hBLeScale, h1, h2, h3, h4]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : density2 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (B + 2002 * scale ^ 3 + 2000 * scale * (2 * scale / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [hRatioLeEighth, hEpsSumLeHalf, hε]
  have hfin := w.dist_le_of_reductions_close (S := scale) (K := K) (δ := 1 / 4) hxA hScaledCenteredApprox (by norm_num)
    (by linarith only [hLinearSumLeScale, hKGeOne, hT, hB0]) (by linarith only [hScaleAux, hMaxRadiusLeR]) hKPos ω hMostCombined hε'
  have hSqrtScaleEqOne : Real.sqrt (8 * scale * K) = 1 := by
    have e : 8 * scale * K = 1 := by rw [hK]; field_simp
    rw [e, Real.sqrt_one]
  rw [hSqrtScaleEqOne] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end ZeroEstimates
