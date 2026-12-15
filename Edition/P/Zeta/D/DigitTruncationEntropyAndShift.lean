/- Reading edition
Bounds entries of small binomial combinations and of truncated digit maps, then produces a
constant giving a filtered shifted certificate for a scaled graded family.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FoldAndEncodingBoundedApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SquareGrid

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter


private theorem abs_binomialMatrix_le2 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (hDataZ : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |binomialMatrix a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have hChooseTermAbsLe : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (hDataZ j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : binomialMatrix a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [binomialMatrix, pascalShiftMatrix, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => hChooseTermAbsLe j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem abs_truncatedDigit_le {Φ : Type} {m : ℕ} (v : IntegralProjectivePoint) (hWitness : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) (F₀ : ℤ) (hF₀ : 0 ≤ F₀) (hx : ∀ α, |x α| ≤ F₀)
    (p : Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) :
    |prefixRows v i x p| ≤ (m + 1) * 4 ^ m * F₀ := by
  rcases hWitness with rfl | rfl | rfl
  · exact abs_binomialMatrix_le2 (-1) (by norm_num) _ F₀ (fun j => hx _) _
  · exact abs_binomialMatrix_le2 (-2) (by norm_num) _ F₀ (fun j => hx _) _
  · have h1 : F₀ ≤ (m + 1) * 4 ^ m * F₀ := by
      have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    exact (hx _).trans h1

private theorem entropy_node_projection_le {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {radius9 : ℝ} (h1 : 1 ≤ radius9)
    (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (v : IntegralProjectivePoint) (hWitness : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (X : SampleDomain → weightedSimplex 𝓔 N) (hX : Uniform2 X) :
    H (fun o => prefixRows v i (gridLiftInt 𝓔 N (X o))) ≤
      Real.log 2 + κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * radius9)) := by
  classical
  set F₀ : ℤ := ⌊radius9⌋ with hF0Def
  have hOneLeF0 : 1 ≤ F₀ := Int.le_floor.mpr (by simpa using h1)
  have hF0LeBase : (F₀ : ℝ) ≤ radius9 := Int.floor_le radius9
  have hx : ∀ x α, |gridLiftInt 𝓔 N x α| ≤ F₀ := fun x α =>
    Int.le_floor.mpr (by rw [Int.cast_abs]; exact hR x α)
  set F : ℤ := (m + 1) * 4 ^ m * F₀ with hFEq5
  have hmem : ∀ x p, prefixRows v i (gridLiftInt 𝓔 N x) p ∈ Finset.Icc (-F) F := by
    intro x p
    have h := abs_truncatedDigit_le v hWitness i (gridLiftInt 𝓔 N x) F₀ (by omega) (hx x) p
    rw [abs_le] at h
    exact Finset.mem_Icc.mpr h
  let g : weightedSimplex 𝓔 N → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) :=
    fun x p => ⟨prefixRows v i (gridLiftInt 𝓔 N x) p, hmem x p⟩
  have hLocGX : Loc (fun o => g (X o)) := Loc.comp hX.1 g
  have hEntropyLeGX : H (fun o => prefixRows v i (gridLiftInt 𝓔 N (X o))) ≤ H (fun o => g (X o)) := by
    refine entropy_le_of_measurable hLocGX fun ω ω' h => ?_
    funext p
    have := congrArg Subtype.val (congrFun h p)
    simpa [g] using this
  have hOneLeF : 1 ≤ F := by
    have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hIccCardInt : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have hIccCardReal : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by exact_mod_cast hIccCardInt
  have hdom : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) ≤ κ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) =
      (Finset.Icc (-F) F).card ^ Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have hFRealLe : (F : ℝ) ≤ (m + 1) * 4 ^ m * radius9 := by
    rw [hFEq5]; push_cast
    exact mul_le_mul_of_nonneg_left hF0LeBase (by positivity)
  have hOneLeFReal : (1 : ℝ) ≤ F := by exact_mod_cast hOneLeF
  have hle : 2 * (F : ℝ) + 1 ≤ 3 * ((m + 1) * 4 ^ m * radius9) := by linarith
  have hLogCardNonneg : 0 ≤ Real.log (2 * (F : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLogCardLe := Real.log_le_log (by linarith) hle
  have hCardLe12 : (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) ≤ κ * (m + 1) := by
    exact_mod_cast hdom
  have hlc : Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) ≤
      κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * radius9)) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, hIccCardReal]
    calc (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) * Real.log (2 * (F : ℝ) + 1)
        ≤ (κ * (m + 1)) * Real.log (2 * (F : ℝ) + 1) := mul_le_mul_of_nonneg_right hCardLe12 hLogCardNonneg
      _ ≤ κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * radius9)) :=
          mul_le_mul_of_nonneg_left hLogCardLe (by positivity)
  have hc0 : 0 ≤ Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, hIccCardReal]
    positivity
  have hZeroFunctionBound := entropy_le_fano_const hLocGX (fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hNonzeroEventLocality := Locality.prob_nonneg (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hNonzeroEventAux := Locality.prob_le_one2 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hb := Real.binEntropy_le_log_two (p := prob (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hqc := mul_le_of_le_one_left hc0 hNonzeroEventAux
  linarith

theorem exists_const_filtered_shift : ∃ C : ℕ, ∀ (w : ZeroEstimates.Setup2) {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (Θ radius9 : ℝ),
    100 ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ o : ℝ, 0 < o → o ≤ 1 → ∀ R : ℝ, Θ ^ C * (1 + Real.log o⁻¹) ≤ R →
    ∀ v : IntegralProjectivePoint, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) R o := by
  refine ⟨8, ?_⟩
  intro w κ m N _ 𝓔 Θ radius9 hΘ hKappaLe hmLeTheta hAbsBound hLogBound o ho hoLeOne R hR v hWitness
  set maxBound : ℝ := max radius9 1 with hMaxBound3
  have h1 : 1 ≤ maxBound := le_max_right _ _
  have hR' : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ maxBound := fun x α => (hAbsBound x α).trans (le_max_left _ _)
  have hLogMaxBoundLeThetaSq : Real.log maxBound ≤ Θ ^ 2 := by
    rcases le_total radius9 1 with h | h
    · rw [hMaxBound3, max_eq_right h, Real.log_one]; positivity
    · rw [hMaxBound3, max_eq_left h]; exact hLogBound
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set σ : ℝ := 3 * Θ ^ 2 with hSigmaEq6
  have hσ : 1 ≤ σ := by nlinarith
  have hL : Real.log (3 * ((m + 1) * 4 ^ m * maxBound)) ≤ 2 * Θ ^ 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have a1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log ((m : ℝ) + 1) ≤ (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have a3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hmLogFourLe : (m : ℝ) * Real.log 4 ≤ m * 3 := mul_le_mul_of_nonneg_left (by linarith) hm0
    nlinarith
  have hLogScaledBoundNonneg : 0 ≤ Real.log (3 * ((m + 1) * 4 ^ m * maxBound)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hH : ∀ X : SampleDomain → weightedSimplex 𝓔 N, Uniform2 X → ∀ i < m,
      H (fun o => prefixRows v i (gridLiftInt 𝓔 N (X o))) ≤ σ ^ 2 := by
    intro X hX i _
    refine (entropy_node_projection_le h1 hR' v hWitness i X hX).trans ?_
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hKappaLe (by linarith) (by positivity) (by linarith)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * maxBound)) ≤ Θ * (Θ + 1) * (2 * Θ ^ 2) :=
      mul_le_mul e1 hL hLogScaledBoundNonneg (by positivity)
    have hLogTwoLeSubOne : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hThetaExprLeSigmaSq : Θ * (Θ + 1) * (2 * Θ ^ 2) + 1 ≤ σ ^ 2 := by
      rw [hSigmaEq6]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    linarith
  set δ : ℝ := o / (4 * (m + 1)) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hDeltaMulEqO : δ * (4 * (m + 1)) = o := by rw [hDeltaDef]; field_simp
  have hδ₁ : δ ≤ 1 := by nlinarith
  have h := ZetaTheory.ImportedBelow.exists_const_filtered_shift (w := w) v (gridLiftInt 𝓔 N) (nodeWeight v) hσ hδ hδ₁ hH
  have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  have hFactorNonneg : (0 : ℝ) ≤ ((nodeWeight v : ℝ≥0) : ℝ) := (nodeWeight v).2
  have hFactorMulMDeltaLeO : ((nodeWeight v : ℝ≥0) : ℝ) * (m * δ) ≤ o := by
    have : (m : ℝ) * δ ≤ o / 4 := by nlinarith
    have h0 : 0 ≤ (m : ℝ) * δ := by positivity
    nlinarith
  have hLogInvNonneg : 0 ≤ Real.log o⁻¹ := Real.log_nonneg (one_le_inv₀ ho |>.mpr hoLeOne)
  have hLogSigmaDivDeltaEq : Real.log (σ / δ) = Real.log σ + Real.log (4 * (m + 1)) + Real.log o⁻¹ := by
    have : σ / δ = σ * (4 * (m + 1)) * o⁻¹ := by rw [hDeltaDef]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have hLogSigmaLeSubOne : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogFourMulSuccLe : Real.log (4 * ((m : ℝ) + 1)) ≤ 4 * (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogFourMulSuccNonneg : 0 ≤ Real.log (4 * ((m : ℝ) + 1)) := Real.log_nonneg (by linarith)
  have hOneAddLogRatioNonneg : 0 ≤ 1 + Real.log (σ / δ) := by rw [hLogSigmaDivDeltaEq]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 4 * Θ ^ 2 * (1 + Real.log o⁻¹) := by
    rw [hLogSigmaDivDeltaEq]; rw [hSigmaEq6] at hLogSigmaLeSubOne
    have : (1 : ℝ) ≤ 4 * Θ ^ 2 := by nlinarith
    nlinarith
  have hrange : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ R := by
    have hScaledLogRatioLe : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hmScaledLogRatioLe : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹))) :=
      mul_le_mul hmLeTheta hScaledLogRatioLe (by positivity) (by linarith)
    have hFactorScaledLogRatioLe : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) :=
      mul_le_mul hFactorLeFour hmScaledLogRatioLe (by positivity) (by norm_num)
    have hThetaProductEq : 4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) = 960 * Θ ^ 5 * (1 + Real.log o⁻¹) := by
      rw [hSigmaEq6]; ring
    have hScaledThetaFiveLeEight : 960 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (960 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 960 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have hThetaLogInvBound : 960 * Θ ^ 5 * (1 + Real.log o⁻¹) ≤ Θ ^ 8 * (1 + Real.log o⁻¹) :=
      mul_le_mul_of_nonneg_right hScaledThetaFiveLeEight (by positivity)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, IsBoundedBy.mono hu hrange, hd.trans hFactorMulMDeltaLeO⟩

end ZetaTheory.Filter.SquareGrid
