/- Reading edition
Combines interval approximants across grid bands to produce band approximants, then
derives vanishing weight families for decreasing band constant profiles over wide
parameter ranges.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.G.GaloisApproximantToleranceRelaxation
public import P.AuxiliaryBounds.V.VanishingWeightsFromBandApproximants
public import P.AuxiliaryBounds.G.GridAdaptedGlueDecomposition
public import P.AuxiliaryBounds.P.ParameterArithmeticInequalities
public import P.AuxiliaryBounds.G.GaloisTwistedApproximantCombinations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.ScaleParams

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_grid_band_approximant {C : ℕ} (hC : ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.supportedSet ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : PrimeWeights2) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.SupportedIn (lam ^ C) Y → w.HasVanishingLift ω Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ → Y ^ n * lam ^ C ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.RationalApproximantFamily ω β q n (glue2 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint)
    (hW : w.HasWitnessAtScale c sc g sc.T) (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q)
    (hQLeExp3 : (q : ℝ) ≤ Real.exp sc.T) (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.RationalApproximantFamily sc.ω β q sc.n (glue2 (j + 1) (g.windowBand i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨⟨hK, hKEta, hβ, hlo, hΛ, -, -, -⟩, hWCond, hDBound⟩ := hW
  obtain ⟨h7, hTBound10, hScaleBound36⟩ := scale_params_basic_bounds sc
  have hT := sc.hundred_le_T
  have hOneLeT18 : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaPos := g.beta_pos
  have hη := g.eta_pos
  have hCLe : C ≤ c := by nlinarith
  have hKCLe : k * C ≤ c := by omega
  have hBetaGeOne : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT18) hβ
  have hBetaTLower : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hOneLeCoeff2 : (1 : ℝ) ≤ w.supportedSet := le_trans (by norm_num) w.reduction8.hundred
  have hKZeroLeT2 : w.supportedSet ≤ sc.T := le_trans (le_self_pow₀ hOneLeCoeff2 (by norm_num)) hDBound
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with hLamLowerBound
  have hBetaLeLam : g.β ≤ lam := le_mul_of_one_le_right hBetaPos.le (Real.one_le_exp (by positivity))
  have hLamLe : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) hKEta) hBetaPos.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have hTwoLeTk : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ hOneLeT18 (by omega))
  have hTkPowLeLam : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeT18 hKCLe) (le_trans hβ hBetaLeLam)
  have hLamPowLe : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) hLamLe C) (pow_le_pow_right₀ hBetaTLower hCLe)
  have hExpEtaLt : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.etaLe2])
    have h2 := g.etaLe2
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [hLamLowerBound, mul_assoc, ← Real.exp_add]; ring_nf
  have hLamPos : 0 < lam := by positivity
  have hLogYLeT : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
    nlinarith [sc.depthBound2]
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT18 hKCLe)
  have J := hC w β (sc.T ^ k) hTwoLeTk (le_trans hKZeroLeT2 (le_self_pow₀ hOneLeT18 (by omega))) sc.n (j + 1) lam lam
    (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans hScaleBound36 (le_self_pow₀ hOneLeT18 (by omega))) j.2 hTkPowLeLam (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right hLamPos (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans hLamPowLe hlo) (sc.bounded2 P hP).1, (sc.bounded2 P hP).2⟩)
    (Setup2.HasVanishingLift.mono w hinv hWCond)
    (le_trans hLogYLeT (le_self_pow₀ hOneLeT18 (by omega)))
    (le_trans hLamPowLe hΛ)
    (le_trans (mul_le_mul_of_nonneg_left hLamPowLe (by positivity)) hq)
    (le_trans hQLeExp3 (Real.exp_le_exp.2 (le_self_pow₀ hOneLeT18 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := Setup2.RationalApproximantFamily.mono w J le_rfl (mul_le_mul_of_nonneg_right hLamLe (by positivity)) le_rfl le_rfl
    le_rfl
  exact ⟨J'⟩

theorem main_of_constant_bound (h : IntervalApproximantExists L) : BandApproximantExists L := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w β sc g hW a q _ ha hg hCond hq hQLeExp3
  have hExpLe : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.hundred_le_T
  have hOneLeT18 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, hTBound10, hScaleBound36⟩ := scale_params_basic_bounds sc
  have hω : w.Support2 sc.ω := hW.2.1.2.1
  have hOneLeCoeff2 : (1 : ℝ) ≤ w.supportedSet := le_trans (by norm_num) w.reduction8.hundred
  have hKZeroLeT2 : w.supportedSet ≤ sc.T := le_trans (le_self_pow₀ hOneLeCoeff2 (by norm_num)) hW.2.2
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans (w.card_index_le_scale) hKZeroLeT2
  have J : ∀ p : Fin g.K × Fin sc.n, w.RationalApproximantFamily sc.ω β q sc.n (glue2 (p.2 + 1) (g.windowBand p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (exists_grid_band_approximant hC (c₁ + 3) _ (by omega) hExpLe w β sc g hW q hq hQLeExp3 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with hXDef12
  set R₀ := X ^ C with hRZeroEq
  set tPow := sc.T ^ c₁ with hPowerDef
  have hX : tPow * sc.T ^ 3 = X := by rw [hPowerDef, hXDef12, pow_add]
  have hOneLeTPow : 1 ≤ tPow := one_le_pow₀ hOneLeT18
  have hX1 : 1 ≤ X := one_le_pow₀ hOneLeT18
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨⟨hK, -, hβ, -, hΛ, -, -, -⟩, -, -⟩ := hW
  have hBetaGeOne : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT18) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have hnNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, hSumEstimate, hFrame⟩ := parameter_chain_bounds (K₀ := w.supportedSet) hT hX hOneLeTPow hR hBetaGeOne hK0 hK hnNonneg hScaleBound36 (by linarith) hKZeroLeT2
  have hTPowExpand : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [hRZeroEq, hXDef12, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have hBetaTLower : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hBetaGeOne) _
  have hBetaTPowLe : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hBetaGeOne (by omega)) (by positivity)
  have hBetaTPowRefl : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have hKnPlusOneCast : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 hnNonneg)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have hProdLeSixTSqR : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have hXSign : 0 < X := by positivity
  have hLogRatioNonneg : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have hKZeroNonneg : (0 : ℝ) ≤ w.supportedSet := by linarith
  have hCardProdBound : (Fintype.card w.D : ℝ) * (8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + w.supportedSet * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (tPow⁻¹ / 10) ^ 3) ≤ sc.ω.Λ := by
    rw [hKnPlusOneCast]
    have hB0 : (0 : ℝ) ≤ ((g.K : ℝ) * sc.n + 1) * (g.β * sc.T * R₀) + w.supportedSet * ((g.K : ℝ) * sc.n + 1) *
        (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) * Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hKZeroNonneg (by positivity)) (by positivity)) hLogRatioNonneg)
    have hM := cubic_parameter_bound hT hX hOneLeTPow hR hBetaGeOne hN1 hN2 (by positivity) hProdLeSixTSqR hB0 s2
    refine le_trans (mul_le_mul hCardDLeT hM (by positivity) (by linarith)) ?_
    refine le_trans ?_ (le_trans hBetaTPowLe (le_trans hBetaTPowRefl hΛ))
    rw [hTPowExpand]
    have a1 : sc.T ^ 22 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT18 (by norm_num)
    have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
    have : sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
      calc sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
        _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
    calc sc.T * (g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4) = g.β * (sc.T ^ 22 * R₀ ^ 3 * X ^ 4) := by ring
      _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := Setup2.exists_weighted_sum_approximant w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => glue2 ((p.2 : ℕ) + 1) (g.windowBand p.1)) cf J hω (inv_pos.2 hXSign).le
    (fun p _ => admissible_weights_glue p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (hCond _ _)) hR
    (by positivity) (inv_pos.2 hXSign) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl ((mul_div_assoc _ _ _).trans_le hCardProdBound)
  have hSumFn : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * glue2 ((p.2 : ℕ) + 1) (g.windowBand p.1) m μ) = a := by
    funext m μ
    rw [hg.eq_sum_glue_of_grid_adapted ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := hSumFn ▸ J₁
  have hXPowFourLe : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ hBetaTLower
    rw [hTPowExpand]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have hInvTPowEq : (sc.T ^ (4 * c₁ + 4))⁻¹ = (tPow ^ 4 * sc.T ^ 4)⁻¹ := by rw [hPowerDef, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.bounded2 P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul hPPowLeYPow hXPowFourLe (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have hSevenLeP : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.bounded2 P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl hnNonneg) sc.depthBound2
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [hXDef12, ← pow_mul]; exact pow_le_pow_right₀ hOneLeT18 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ hOneLeT18 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨hFirst, -⟩ := Setup2.RationalApproximantFamily.of_radius_le w hω J₂ ha hCond hτ1 hτ2 hq' hh
  have hk := residue_error_le_tenth hT hOneLeTPow
  rw [← hInvTPowEq] at hk
  rw [hKnPlusOneCast] at hFirst
  refine Exists.elim (Setup2.RationalApproximantFamily.mono w hFirst (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun wit _ => ⟨wit⟩
  · refine le_trans s1 ?_
    rw [hTPowExpand]
    have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT18 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg hTPos4 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [hTPowExpand]
    have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.beta_pos.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT18 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have hRSqNonneg : 0 ≤ R₀ ^ 2 := by positivity
    have hXSign : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg hTPos4 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 hRSqNonneg hA) h3 hXSign hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem exists_vanishing_weights_wide (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : BandApproximantExists L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.HasWitnessAtScale c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.VanishingWeights sc β q a) :=
  vanishing_weights_of_band_approximant L h

end ZeroEstimates.Field.Quantitative2
