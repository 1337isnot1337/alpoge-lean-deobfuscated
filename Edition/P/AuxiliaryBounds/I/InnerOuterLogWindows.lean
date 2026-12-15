/- Reading edition
Defines smooth inner and outer logarithmic windows with integer cut indices and an
admissibility condition on layer indices, which feeds a single layer bound for combined
approximation at scale S³.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerWindowApproximation
public import P.AuxiliaryBounds.M.MollifiedScaleHeightBound
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.T.TentBumpAndIteratedShaving
public import P.AuxiliaryBounds.C.CombinedApproximantPathBound
public import P.AuxiliaryBounds.C.ColumnSliceProductBoundOverIntegers
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.L.LogBandRegimeParameterBounds
public import P.AuxiliaryBounds.L.LogBandWindowLeafProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates

abbrev smoothBump (L η : ℝ) : ℝ → ℝ := fun x => (iteratedShave L (tentBumpNN η) x : ℝ)

def logCutIndex (g : ExtendedGridPoint) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.scaledLevel2 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def logWindowBetween (g : ExtendedGridPoint) (L m : ℕ) (ℓ : ℝ) (j₁ j₂ : ℤ) : ℝ → ℝ :=
  logWindowWeight (smoothBump (200 * ℓ) (1 / 20)) (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.scaledLevel2 L / 2) j₁ j₂

def innerWindow (g : ExtendedGridPoint) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  logWindowBetween g L m ℓ 0 (logCutIndex g L m (m * wd))

def outerWindow (g : ExtendedGridPoint) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  logWindowBetween g L m ℓ (logCutIndex g L m (m * wd)) (logCutIndex g L m ((m : ℝ) ^ 2 * wd))

def AdmissibleLayerIndices (g : ExtendedGridPoint) (L m h : ℕ) (ℓ wd : ℝ) (iA tA : ℕ → ℕ) : Prop :=
  (∀ α < 2 ^ h, iA α ≤ tA α ∧ tA α ≤ g.K ∧
    0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
    g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
    0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tA α * g.η) ∧
    g.β * Real.exp (tA α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
      (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ) - g.bandIndicatorProfile (iA α) (tA α) 0 μ) ^ 2 / μ ≤
    2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), outerWindow g L m ℓ wd μ ≤
    ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) ∧
  ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.scaledLevel2 L),
      (clippedAffineRamp (2 ^ h) (2 ^ h - 1 - α) (innerWindow g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
    2 + 2 * ((2 ^ h : ℕ) : ℝ) * g.η ∧
  ∀ μ, μ ≤ g.scaledLevel2 L / 3 → innerWindow g L m ℓ wd μ = 0

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ZeroEstimates.LogBandWindow

theorem exists_kappa_single_layer_bound (hP : DepthOnePlateauApproximation) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : Setup2) (ω : PrimeWeights2) (g : ExtendedGridPoint) (L m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : InfiniteDepthScaling) (iA tA : ℕ → ℕ)
      {σ : Type} [Fintype σ] [DecidableEq σ] (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : σ → ℕ)
      [∀ x, NeZero (q x)],
      RegimeParams κ ω g L m h k Y ℓ S G wd → AdmissibleLayerIndices g L m h ℓ wd iA tA →
      sc.ω = ω → sc.n = 1 → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ tau2 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      (∀ x, IsAdmissibleModulus κ ω m ℓ S wd 1 (q x)) → (∀ x, Real.exp ((200 * ℓ) ^ (κ + 3)) ≤ q x) →
      (∀ x x', (indexEquiv2 x).2 = (indexEquiv2 x').2 → q x = q x') →
      ∀ J : ∀ x, w.VanishingWeights sc (q x) (g.bandIndicatorProfile (iA (indexEquiv2 x).1) (tA (indexEquiv2 x).1)),
        w.CombinedApproxBound J (S ^ 3)
          (∑ x, g.β * Real.exp (tA (indexEquiv2 x).1 * g.η) * Real.log (q x) +
            Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3))
          ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨kappa, hKappa, hBoxSum⟩ := exists_kappa_single_layer_approx hP
  refine ⟨max kappa 31, le_max_of_le_right (by norm_num), ?_⟩
  intro w ω g L m h k Y ℓ S G wd sc iA tA σ _ _ indexEquiv2 q _ hR hE hω hn hlo hY hT hτ he hEAux hq hQAux J
  subst hω
  have hκ : 31 ≤ max kappa 31 := le_max_right _ _
  have hKappaLeMax : kappa ≤ max kappa 31 := le_max_left _ _
  have hR₀ := hR.mono hKappa hKappaLeMax
  obtain ⟨hS1, hw1, hm1, hOneLeEll, hAEstimate, hEPrimeLeOne, hLower, hN, hTwoLe, hPowLe⟩ := regime_basic_bounds2 hR hκ
  obtain ⟨hj₁, hj₁₂, htop⟩ := cutIndex_bounds_of_regime hR
  have hTwoPowPos : 0 < 2 ^ h := by positivity
  have hCastTwoPow : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  let a₀ : Fin (2 ^ h) := ⟨0, hTwoPowPos⟩
  have hqa : ∀ (a α : Fin (2 ^ h)), q (indexEquiv2.symm (α, a)) = q (indexEquiv2.symm (a₀, a)) := fun a α =>
    hQAux _ _ (by simp)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ μ, outerWindow g L m ℓ wd μ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = g.scaledLevel2 L / 2 * Real.exp (((logCutIndex g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
      windowRadius (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) := ⟨_, rfl⟩
  have hHasForall : ∀ a : Fin (2 ^ h), w.Has2 sc.ω S 1
      (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) =>
        singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ)).toNNReal)
      (fun α => q (indexEquiv2.symm (α, a)))
      ((2 : ℝ) ^ h * (Real.log (q (indexEquiv2.symm (a₀, a))) * I + t * (200 * ℓ) ^ kappa))
      ((m : ℝ) ^ 30)⁻¹ := by
    intro a
    have hb : IsAdmissibleModulus kappa sc.ω m ℓ S wd 1 (q (indexEquiv2.symm (a₀, a))) :=
      admissibleModulus_mono hS1 hw1 hm1 hKappaLeMax (hEAux _)
    have := hBoxSum w sc.ω g L m h k Y (q (indexEquiv2.symm (a₀, a))) ℓ S G wd _ _ hR₀ hb hj₁ hj₁₂ htop
    rw [hI, ht]
    exact has_of_modulus_eq (funext fun α => (hqa a α).symm) this
  have hWeightNonneg : ∀ μ, 0 ≤ outerWindow g L m ℓ wd μ := logBandWindow_nonneg g L m hOneLeEll wd
  have hI0 : 0 ≤ I := by rw [hI]; exact integral_nonneg hWeightNonneg
  have hAI : ((2 ^ h : ℕ) : ℝ) * I ≤
      ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd) := by
    rw [hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero (f := outerWindow g L m ℓ wd) (s := Set.Ioi (0 : ℝ))
      (fun μ hμ => logBandWindow_of_nonpos g L m ℓ wd (not_lt.mp hμ))]
    exact hE.2.2.1
  have hBetaExpSumNonneg : 0 ≤ ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) :=
    Finset.sum_nonneg fun α _ => mul_nonneg g.beta_pos.le (Real.exp_pos _).le
  have hU : ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) ≤
      ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := by
    calc ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η)
        ≤ ∑ _α ∈ Finset.range (2 ^ h), 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η :=
          Finset.sum_le_sum fun α hα => ((hE.1 α (Finset.mem_range.mp hα)).2.2.2.2.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨hULeft, hURight⟩ := regime_growth_le_G hR hκ hKappaLeMax hBetaExpSumNonneg hU
  have hEllPowNonneg : 0 ≤ (200 * ℓ) ^ kappa := by positivity
  have hLogQSumBound : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (indexEquiv2.symm (a₀, a))) * I + t * (200 * ℓ) ^ kappa) ≤
      (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ kappa := by
    intro a
    obtain ⟨hl, hlPos2, -, -⟩ := hPowLe _ (hEAux (indexEquiv2.symm (a₀, a)))
    have h1 : Real.log (q (indexEquiv2.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        (m : ℝ) * ℓ ^ 2 * (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) :=
      mul_le_mul hl hAI (by positivity) (hlPos2.trans hl)
    have h2 : ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ kappa) ≤
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ kappa := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht ▸ htop) hEllPowNonneg) (by positivity)
    rw [← hCastTwoPow]
    nlinarith [h1, h2]
  have hLeftLeafSpec : ∀ (α : ℕ), IsDecreasingProfile 1 (singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ)).toNNReal) :=
    fun α => isDecreasing_singleLayer_leaf g L m h ℓ wd α
  have hLeftLeafLeOne : ∀ (α i : ℕ) (μ : ℝ),
      ((singleLayerProfile (fun μ => (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun α i μ => singleLayer_leaf_le_one g L m h ℓ wd α i μ
  have hQReindexSpec : SizeParams sc.ω S 1 fun x : Fin (2 ^ h) × Fin (2 ^ h) => q (indexEquiv2.symm (x.1, x.2)) := fun x =>
    ⟨(hPowLe _ (hEAux _)).2.2.1, (hPowLe _ (hEAux _)).2.2.2⟩
  have hLogQSumLeG : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (indexEquiv2.symm (a₀, a))) * I + t * (200 * ℓ) ^ kappa) ≤ G :=
    fun a => (hLogQSumBound a).trans (le_trans (le_mul_of_one_le_left hULeft (by exact_mod_cast Nat.one_le_two_pow)) hURight)
  have hBs : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (indexEquiv2.symm (a₀, a))) * I + t * (200 * ℓ) ^ kappa) ≤ G := by
    refine le_trans ?_ hURight
    calc _ ≤ ∑ _a : Fin (2 ^ h), ((m : ℝ) * ℓ ^ 2 *
            (∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) + 2 * ((m : ℝ) ^ 2 * wd)) +
          ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ kappa) := Finset.sum_le_sum fun a _ => hLogQSumBound a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hHasEstimate := Setup2.Has2.abelianProd (w := w) hR.growth_scale (n := 1) (A := 2 ^ h) hAEstimate
    (s := fun _ _ α => singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ)).toNNReal)
    (q := fun a α => q (indexEquiv2.symm (α, a)))
    (B := fun a => (2 : ℝ) ^ h * (Real.log (q (indexEquiv2.symm (a₀, a))) * I + t * (200 * ℓ) ^ kappa))
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) hLogQSumLeG hBs (fun _ => hLower) (fun _ _ _ α => hLeftLeafSpec α)
    (fun _ _ α i μ => hLeftLeafLeOne α i μ) hQReindexSpec hHasForall
  have hPairProperty : HasUniformProfileBounds sc.ω S 1 fun (_ : Nat.Primes) (p : Fin (2 ^ h) × Fin (2 ^ h)) =>
      singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) p.1 (outerWindow g L m ℓ wd μ)).toNNReal := by
    refine ⟨fun P _ => ⟨fun p => hLeftLeafSpec _, fun p i μ => (hLeftLeafLeOne _ i μ).trans hS1⟩, ?_, fun P hP => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      have : ((2 ^ h * 2 ^ h : ℕ) : ℝ) = ((2 ^ h : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [this]; exact hAEstimate
    · have h1 : 200 * ℓ ≤ (200 * ℓ) ^ (max kappa 31) := le_self_pow₀ hOneLeEll (by omega)
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ (40 * max kappa 31) := le_self_pow₀ hm1 (by omega)
      have hEllLeS : ℓ ≤ S := by linarith [hR.hEllSqBound, hR.hMPowLe3, hR.hBaseBound9]
      simp only [Nat.cast_one, one_mul]
      exact (hR.hLogPrimeLe2 P hP).trans hEllLeS
  have hσ := has_reindex_equiv indexEquiv2 hPairProperty (q := q) hHasEstimate
  intro X hX
  have : Nonempty σ := ⟨indexEquiv2.symm (a₀, a₀)⟩
  have hcard : (Fintype.card σ : ℝ) = ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by
    rw [Fintype.card_congr indexEquiv2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hGAux := g.eta_pos
  have hd : ∀ P ∈ sc.ω.S, ∑ x, Cone.logDistanceSq2 (P : ℕ) sc.n
      (singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) (indexEquiv2 x).1 (outerWindow g L m ℓ wd μ)).toNNReal)
      (g.bandIndicatorProfile (iA (indexEquiv2 x).1) (tA (indexEquiv2 x).1)) ≤
      Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η)) ^ 2 := by
    intro P _
    rw [hn, Real.sq_sqrt (by positivity)]
    calc _ = ∑ p : Fin (2 ^ h) × Fin (2 ^ h), Cone.logDistanceSq2 (P : ℕ) 1
          (singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) p.1 (outerWindow g L m ℓ wd μ)).toNNReal)
          (g.bandIndicatorProfile (iA p.1) (tA p.1)) := Fintype.sum_equiv indexEquiv2 _ _ (fun x => rfl)
      _ = ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * Cone.logDistanceSq2 (P : ℕ) 1
          (singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ)).toNNReal)
          (g.bandIndicatorProfile (iA α) (tA α)) := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ α : Fin (2 ^ h), ((2 ^ h : ℕ) : ℝ) * ∫ μ in Set.Ioi (0 : ℝ),
          (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ) - g.bandIndicatorProfile (iA α) (tA α) 0 μ) ^ 2 / μ := by
        gcongr with α
        exact subspaceDistSq_le_leaf_integral (P : ℕ) g L m h wd (by exact_mod_cast hm1) hOneLeEll α _ _
      _ = ((2 ^ h : ℕ) : ℝ) * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (0 : ℝ),
          (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ) - g.bandIndicatorProfile (iA α) (tA α) 0 μ) ^ 2 / μ := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (0 : ℝ),
          (clippedAffineRamp (2 ^ h) α (outerWindow g L m ℓ wd μ) - g.bandIndicatorProfile (iA α) (tA α) 0 μ) ^ 2 / μ) (2 ^ h)
      _ ≤ _ := mul_le_mul_of_nonneg_left hE.2.1 (by positivity)
  have hz : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ ℓ := by
    intro P hP
    rw [hn]; simp only [Nat.cast_one, one_mul]
    exact hR.hLogPrimeLe2 P hP
  have hSCubeLeG : S ^ 3 ≤ sc.G := hT.trans sc.threshold_le_half
  have key := w.combinedApproximant_pathApprox (sc := sc) (S := S)
    (s := fun _ x => singleLayerProfile fun μ => (clippedAffineRamp (2 ^ h) (indexEquiv2 x).1 (outerWindow g L m ℓ wd μ)).toNNReal)
    (r := Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η))) (z := ℓ)
    (by rw [hn]; exact hσ) J (fun P _ x => by rw [hn]; exact hLeftLeafSpec _) (fun P x i μ => hLeftLeafLeOne _ i μ)
    (Real.sqrt_nonneg _) hd hz hτ hS1 hSCubeLeG ?_ ?_ ?_ X hX
  rotate_left
  · have hj0 : 0 < g.scaledLevel2 L := mul_pos g.beta_pos (Real.exp_pos _)
    have hTNonneg : 0 ≤ t := by rw [ht]; positivity
    refine hTwoLe _ (Finset.sum_nonneg fun a _ => ?_) hBs
    have hlPos2 := (hPowLe _ (hEAux (indexEquiv2.symm (a₀, a)))).2.1
    positivity
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hEPrimeLeOne
  · rw [hcard]; exact hN.trans hT
  have hLogQNonneg : ∀ a : Fin (2 ^ h), 0 ≤ Real.log (q (indexEquiv2.symm (a₀, a))) := fun a =>
    (hPowLe _ (hEAux (indexEquiv2.symm (a₀, a)))).2.1
  have hWeightedLogSumEq : ∑ x, g.β * Real.exp (tA (indexEquiv2 x).1 * g.η) * Real.log (q x) =
      ∑ a : Fin (2 ^ h), Real.log (q (indexEquiv2.symm (a₀, a))) *
        ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) := by
    rw [← Equiv.sum_comp indexEquiv2.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun α => g.β * Real.exp (tA α * g.η)) (2 ^ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Equiv.apply_symm_apply, hqa a α]
    ring
  have hD : ∑ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (indexEquiv2.symm (a₀, a))) * I + t * (200 * ℓ) ^ kappa) +
      S ^ 31 ≤ ∑ x, g.β * Real.exp (tA (indexEquiv2 x).1 * g.η) * Real.log (q x) +
        Fintype.card σ * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (max kappa 31 + 3) := by
    have e1 : ∀ a : Fin (2 ^ h), (2 : ℝ) ^ h * (Real.log (q (indexEquiv2.symm (a₀, a))) * I + t * (200 * ℓ) ^ kappa) =
        Real.log (q (indexEquiv2.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) + ((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ kappa) :=
      fun a => by rw [hCastTwoPow]; ring
    have h2 : ∑ a : Fin (2 ^ h), Real.log (q (indexEquiv2.symm (a₀, a))) * (((2 ^ h : ℕ) : ℝ) * I) ≤
        ∑ a : Fin (2 ^ h), Real.log (q (indexEquiv2.symm (a₀, a))) *
          ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) +
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := by
      calc _ ≤ ∑ a : Fin (2 ^ h), (Real.log (q (indexEquiv2.symm (a₀, a))) *
            ∑ α ∈ Finset.range (2 ^ h), g.β * Real.exp (tA α * g.η) +
              (m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) := Finset.sum_le_sum fun a _ => by
            have hl := (hPowLe _ (hEAux (indexEquiv2.symm (a₀, a)))).1
            have hTwoMSqWdNonneg : 0 ≤ 2 * ((m : ℝ) ^ 2 * wd) := by positivity
            have hx := mul_le_mul_of_nonneg_left hAI (hLogQNonneg a)
            rw [mul_add] at hx
            nlinarith [mul_le_mul_of_nonneg_right hl hTwoMSqWdNonneg]
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := regime_sum_le_power hR hκ hKappaLeMax (ht ▸ htop)
    rw [hWeightedLogSumEq, hcard, Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [h2, h3]
  refine Setup2.PathApproximation.mono w key le_rfl hD ?_
  rw [hcard, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact regime_sqrt_error_le hR hκ he

end ZeroEstimates
