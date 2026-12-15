/- Reading edition
Under disjointness and injectivity of the index data, lower bounds a sum of pairings
against a common weighted ladder by a product of scaled pairings minus small error.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.Zeta.F.FiberProfileGeometry
public import P.Zeta.F.FiberDecompositionOfSigma
public import P.Zeta.F.FixedSiteProfileConstruction
public import P.Zeta.N.NormalizedFiberProfileMass
public import P.Zeta.S.SingletonProfileBusemannLowerBound
public import P.Zeta.S.SparseSchemeBusemannDecomposition
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem index (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (n m F : ℕ) (f : ι → DepthProfile L) (Λ : ℝ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ n → n ≤ m → F ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ a τ j, f a τ j ≤ n) → (∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.index7) →
      (∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0) →
      (∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.frobeniusNormalize x = E.frobeniusNormalize y → x = y) →
      (∀ V, E.classMass (sumDepths f) V ≤ F) → (∀ a τ j, f a τ j ≠ 0 → E.bandScale (j + 1) ≤ Λ) →
      (F : ℝ) * Λ / E.P ≤ E.A → 0 ≤ Λ →
      ∃ σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ, (∀ V j, 0 ≤ σ V j) ∧ (∀ V j, σ V j ≤ F * Λ / E.P) ∧
        GaloisWeightFamily.On2 E.g m (E.weight3 (E.fixedSiteProfile σ F)) ∧ E.liftStable m F (E.Z ^ k)⁻¹ (E.weight3 (E.fixedSiteProfile σ F)) ∧
        ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q), IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * F) q →
          (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
          (E.A : ℝ) * totalWeightSum m (E.weight3 (E.fixedSiteProfile σ F)) + E.weightedShiftCorrelation (sumDepths f) -
              (Real.sqrt E.N₁)⁻¹ * ∑ a, ∑ τ, ∑ j ∈ Finset.range E.index7,
                norm2 (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f a τ j))) q X) * norm2 (E.piSuffixProd (σ (E.frobeniusNormalize (τ, j))) F X) -
              E.g.β * (E.Z ^ k)⁻¹ ≤
            ∑ a, E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (f a)) q X) (E.S.nu2 (E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile σ F)) q X)) := by
  intro κ k
  obtain ⟨cR, hR⟩ := profile_and_approx_of_family hH k
  obtain ⟨cP, hP⟩ := singleton_busemann_lower_bound hH (k + κ + 4)
  obtain ⟨cS, hS⟩ := sum_singleton_busemann_le_of_sparse hH (k + κ + 4)
  obtain ⟨cN, hN⟩ := gathered_center_volume_and_dist (L := L)
  refine ⟨max (max cR cP) (max cS (max cN (k + 4))), ?_⟩
  intro E hE ι _ _ n m F f Λ hcard hn hnm hFLeM hMoment hmn hDepthPos hbelow hdisj hHouseLower hTRange hInd hRatio hΛ
  classical
  have h : E.IsSeparatedFamily f n m F Λ :=
    ⟨hn, hnm, hFLeM, hMoment, hmn, hDepthPos, hbelow, hdisj, hHouseLower, hTRange, hInd, hRatio, hΛ⟩
  have hR' := hR E (hE.mono (le_max_of_le_left (le_max_left _ _))) f n m F Λ h
  have hu : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hu0 : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.betaPos
  have hT : E.Z ^ (k + 4) ≤ E.sc.T :=
    (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))).2.1
  have hmem : ∀ τ j, j < E.index7 → E.frobeniusNormalize (τ, j) ∈ E.siteImage := by
    intro τ j hj
    unfold siteImage
    exact Finset.mem_image.2 ⟨(τ, j), by simp [hj], rfl⟩
  let σ' : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ := fun V => if V ∈ E.siteImage then E.chainProfile (sumDepths f) V else 0
  have hSigmaNonneg : ∀ V j, 0 ≤ σ' V j := by
    intro V j
    by_cases hV : V ∈ E.siteImage
    · simp only [σ', if_pos hV]
      exact Local2.LocalFiltration2.sigma_nonneg (fun i _ => E.fiber_weight_nonneg _ V i) j
    · simp only [σ', if_neg hV, Pi.zero_apply, le_refl]
  have hSigmaLeRatio : ∀ V j, σ' V j ≤ F * Λ / E.P := by
    intro V j
    by_cases hV : V ∈ E.siteImage
    · simp only [σ', if_pos hV]
      exact E.family_fiber_profile_le h hV j
    · simp only [σ', if_neg hV, Pi.zero_apply]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΛ) (Nat.cast_nonneg _)
  have hSigmaValueEq : E.fixedSiteProfile σ' F = E.fixedSiteProfile (E.chainProfile (sumDepths f)) F := by
    funext τ j l
    unfold fixedSiteProfile
    by_cases h1 : j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ l < F
    · have hV : (τ, j) ∈ E.siteImage := by
        have := hmem τ j h1.1
        rwa [h1.2.1] at this
      simp only [if_pos h1, σ', if_pos hV]
    · simp only [if_neg h1]
  refine ⟨σ', hSigmaNonneg, hSigmaLeRatio, hSigmaValueEq ▸ hR'.1, hSigmaValueEq ▸ hR'.2, ?_⟩
  intro q _ X hadm hLambda2 hq hX
  rw [hSigmaValueEq]
  have hDoubleSumByA : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.index7,
      norm2 (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f a τ j))) q X) * norm2 (E.piSuffixProd (σ' (E.frobeniusNormalize (τ, j))) F X) =
        ∑ τ, ∑ j ∈ Finset.range E.index7, norm2 (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f a τ j))) q X) *
          norm2 (E.piSuffixProd (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, j))) F X) := by
    intro a
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
    simp only [σ', if_pos (hmem τ j (Finset.mem_range.1 hj))]
  simp only [hDoubleSumByA]
  set Θ := E.fixedSiteProfile (E.chainProfile (sumDepths f)) F with hΘ
  set n0 := E.S.nu2 (E.A • E.ℛ.evalOrZero (E.weight3 Θ) q X) with hnNonneg
  have hSizeParams : E.SizeParams m (E.weight3 Θ) q := ⟨le_trans hn hnm, hmn, hMoment, hR'.1, hadm⟩
  obtain ⟨hvol, hdist⟩ := hN E (hE.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    m q (E.weight3 Θ) X hSizeParams hX
  have hFQCondition : E.AdmissibleModulus m F q := E.height_approx_of_strong_double hLambda2
  have hFLeZCube : (F : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F : ℝ) ≤ m := by exact_mod_cast hFLeM
    have h2 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  set x := E.g.β * (E.Z ^ (k + κ + 4))⁻¹ with hx
  have hDoubleSumByA2 : ∀ a, ∑ τ, ∑ j ∈ Finset.range E.index7,
      E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f a τ j))) q X) n0 - x ≤ E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (f a)) q X) n0 := by
    intro a
    exact hS E (hE.mono (le_max_of_le_right (le_max_left _ _))) m F q (f a) X n0 (le_trans hn hnm) hFLeZCube
      (fun τ j => le_trans (hDepthPos a τ j) hnm) (hHouseLower a)
      (fun V => le_trans (E.fiber_size_mono2 (fun τ j =>
        Finset.single_le_sum (f := fun b => f b τ j) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)) V)
        (hTRange V))
      (E.size_params_of_level_bound (f a) (fun τ j => le_trans (hDepthPos a τ j) hnm) (le_trans hn hnm) hmn hMoment hadm)
      hFQCondition hX hvol hdist
  have hScaledRangeSum : ∀ a τ j, E.bandWidth * ∑ l ∈ Finset.range (f a τ j),
        E.chainProfileStep (sumDepths f) (E.frobeniusNormalize (τ, j)) (E.shiftCount j) l -
      (Real.sqrt E.N₁)⁻¹ * (norm2 (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f a τ j))) q X) *
        norm2 (E.piSuffixProd (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, j))) F X)) - x ≤
      E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f a τ j))) q X) n0 := by
    intro a τ j
    by_cases hz : f a τ j = 0
    · rw [hz, E.gather_zero_singleton_eq_zero, E.busemann_zero_left3, E.norm_from_zero_zero2]
      have : 0 < x := by positivity
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul]
      linarith
    · have := hP E (hE.mono (le_max_of_le_left (le_max_right _ _))) f n m F Λ q X a τ j h hz hadm hLambda2 hq hX
      rw [← mul_assoc]
      exact this
  have hSumLe := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.range E.index7) => hScaledRangeSum a τ j
  have hSumOverA := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hDoubleSumByA2 a
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at hSumLe hSumOverA
  have hreg := E.family_sum_eq_fiber_sum h (fun V k l => E.chainProfileStep (sumDepths f) V k l)
  have hst := E.adjusted_profile_sum_lower_bound (sumDepths f) hTRange
  have hSigmaEstimate := E.scaled_fiber_weight_mass_eq_sum σ' hFLeM hSigmaNonneg (fun V j => le_trans (hSigmaLeRatio V j) hRatio)
  rw [hSigmaValueEq] at hSigmaEstimate
  have hWeightedSigmaSumEq : ∑ V ∈ E.siteImage, E.bandWidth * ∑ j ∈ Finset.range F, σ' V j =
      E.bandWidth * ∑ V ∈ E.siteImage, ∑ j ∈ Finset.range F, E.chainProfile (sumDepths f) V j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [σ', if_pos hV]
  rw [hWeightedSigmaSumEq] at hSigmaEstimate
  obtain ⟨hc1, hCBound, hLowerBound, hLamBound⟩ := E.family_card_and_scale_bounds (ι := ι) κ hcard
  have key : ∀ (y : ℝ) (κ' j : ℕ), 0 ≤ y → y ≤ E.Z ^ κ' → y * (E.Z ^ (j + κ'))⁻¹ ≤ (E.Z ^ j)⁻¹ := by
    intro y κ' j hy0 hy
    rw [pow_add, mul_inv]
    calc y * ((E.Z ^ j)⁻¹ * (E.Z ^ κ')⁻¹) = (E.Z ^ j)⁻¹ * (y * (E.Z ^ κ')⁻¹) := by ring
      _ ≤ (E.Z ^ j)⁻¹ * 1 := by
        gcongr
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact hy
      _ = (E.Z ^ j)⁻¹ := mul_one _
  have e1 : (Fintype.card ι : ℝ) * x ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have hc : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 2) := le_trans hcard (pow_le_pow_right₀ (by linarith) (by omega))
    have := key _ (κ + 2) (k + 2) (Nat.cast_nonneg _) hc
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)
        = E.g.β * ((Fintype.card ι : ℝ) * (E.Z ^ (k + κ + 4))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have e2 : (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.index7 : ℝ) * x)) ≤
      E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    have := key _ (κ + 2) (k + 2) (by positivity) hc1
    rw [show k + 2 + (κ + 2) = k + κ + 4 by ring] at this
    rw [hx]
    calc (Fintype.card ι : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.index7 : ℝ) * (E.g.β * (E.Z ^ (k + κ + 4))⁻¹)))
        = E.g.β * ((Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7 * (E.Z ^ (k + κ + 4))⁻¹) := by
          ring
      _ ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := mul_le_mul_of_nonneg_left this hβ.le
  have hSumLeZCube : ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ) ≤ E.Z ^ 3 := by
    calc ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ) ≤ ∑ _V ∈ E.siteImage, (F : ℝ) :=
          Finset.sum_le_sum fun V _ => by exact_mod_cast hTRange V
      _ = (E.siteImage.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ E.Z ^ 2 * E.Z := by
          have h1 : (F : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hFLeM) hMoment
          exact mul_le_mul hCBound h1 (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ 3 := by ring
  have hScaledBetaSumBound : E.bandWidth * (E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hTPos : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hT
    have hs0 : 0 ≤ ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h1 : E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
      have h2 : E.g.β / E.sc.T ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ := by
        rw [div_eq_mul_inv]
        gcongr
      have h3 := key (∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ)) 3 (k + 1) hs0 hSumLeZCube
      rw [show k + 1 + 3 = k + 4 by ring] at h3
      calc E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ)
          ≤ E.g.β * (E.Z ^ (k + 4))⁻¹ * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hs0
        _ = E.g.β * ((∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ)) * (E.Z ^ (k + 4))⁻¹) := by ring
        _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
    have h4 : 0 ≤ E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ) := by positivity
    calc E.bandWidth * (E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ))
        ≤ 1 * (E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ)) :=
          mul_le_mul_of_nonneg_right hLamBound h4
      _ = E.g.β / E.sc.T * ∑ V ∈ E.siteImage, (E.classMass (sumDepths f) V : ℝ) := one_mul _
      _ ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := h1
  have hBetaInvPowSumBound : 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 1 := by rw [pow_one]; linarith
    have h1 := key 2 1 (k + 1) (by norm_num) hZ2
    rw [show k + 1 + 1 = k + 2 by ring] at h1
    have h3 : 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
      have h5 : (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ / 2 := by
        have := key 2 1 k (by norm_num) hZ2
        linarith
      have hDoubleInvPowLePrev : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by linarith
      linarith
    calc 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) + E.g.β * (E.Z ^ (k + 1))⁻¹
        = E.g.β * (2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h3 hβ.le
  rw [hreg] at hSumLe
  linarith

end ZetaTheory.ZeroDensityData2

end
