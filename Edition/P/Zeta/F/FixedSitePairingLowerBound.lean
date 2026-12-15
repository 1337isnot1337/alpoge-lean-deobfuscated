/- Reading edition
Establishes orbit-representative properties, profile restriction formulas, and orbit-sum
depth bounds, then proves an asymptotic lower bound on the pairing between a scaled
gathered fixed-site profile and the ray of a weighted reduction sum.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.T.TowerInnerProductLowerBound
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.W.WeightedLowDigitsNormBound
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairingLowerBound

open Classical in
def scaledTop (E : ZeroDensityData2 L) (r : ℕ) : DepthProfile L := fun τ j => if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) then r else 0

open Classical in
def pointSiteDepth (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) : DepthProfile L := fun τ j => if (τ, j) = W then r else 0

theorem representative_eq_self_of_ge (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (h : E.index7 - E.m₁ ≤ j) (hj : j < E.index7) :
    E.frobeniusNormalize (τ, j) = (τ, j) := by
  have hk : (E.index7 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by have := E.hFiberBound2; omega)
  show (E.Frame2⁻¹ ^ ((E.index7 - 1 - j) / E.m₁) * τ, j + (E.index7 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
  rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem mem_orbit_reps_props (E : ZeroDensityData2 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) :
    V.2 < E.index7 ∧ E.index7 - E.m₁ ≤ V.2 ∧ E.frobeniusNormalize V = V := by
  classical
  have hm := E.hFiberBound2
  simp only [ZeroDensityData2.siteImage, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hV
  obtain ⟨⟨τ', j'⟩, hj', rfl⟩ := hV
  simp only at hj'
  have h1 := Nat.mod_add_div (E.index7 - 1 - j') E.m₁
  have h3 := Nat.mod_lt (E.index7 - 1 - j') (show 0 < E.m₁ by omega)
  rw [mul_comm] at h1
  have hlt : (E.frobeniusNormalize (τ', j')).2 < E.index7 := by
    show j' + (E.index7 - 1 - j') / E.m₁ * E.m₁ < E.index7
    omega
  have hSecondLower : E.index7 - E.m₁ ≤ (E.frobeniusNormalize (τ', j')).2 := by
    show E.index7 - E.m₁ ≤ j' + (E.index7 - 1 - j') / E.m₁ * E.m₁
    omega
  exact ⟨hlt, hSecondLower, representative_eq_self_of_ge E _ hSecondLower hlt⟩

theorem exponential_bound_mono (E : ZeroDensityData2 L) {a b : ℕ} (h : a ≤ b) : E.bandScale a ≤ E.bandScale b := by
  unfold ZeroDensityData2.bandScale
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.g.betaPos.le
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ E.N₁ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hN) E.g.etaPos.le

open Classical in
theorem restrict_apply2 (E : ZeroDensityData2 L) (σ : ℕ → ℝ) (r : ℕ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage)
    (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) V τ j k =
      if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0 := by
  obtain ⟨h1, -, h3⟩ := mem_orbit_reps_props E hV
  simp only [ZeroDensityData2.restrictToClass, ZeroDensityData2.fixedSiteProfile]
  by_cases hx : (τ, j) = V
  · subst hx
    have hJLtClosure : j < E.index7 := h1
    by_cases hk : k < r
    · rw [if_pos h3, if_pos ⟨hJLtClosure, h3, hk⟩, if_pos ⟨rfl, hk⟩]
    · rw [if_pos h3, if_neg (fun h => hk h.2.2), if_neg (fun h => hk h.2)]
  · rw [if_neg (show ¬((τ, j) = V ∧ k < r) from fun h => hx h.1)]
    split_ifs with ha hb
    · exact (hx (hb.2.1.symm.trans ha)).elim
    · rfl
    · rfl

theorem weight_le_weight_level_set (E : ZeroDensityData2 L) {v : WeightProfile L} {f : DepthProfile L} (hWitness : ∀ τ j k, v τ j k ≤ 1)
    (hf : ∀ τ j k, v τ j k ≠ 0 → k < f τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.weight3 v τ k μ ≤ E.weightLevelSet f τ k μ := by
  simp only [ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : k < f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left zero_le (hWitness τ j k)
  · have h0 : v τ j k = 0 := by
      by_contra h
      exact hk (hf τ j k h)
    rw [if_neg hk, h0, zero_mul]

theorem orbit_depth_sum_fixed_le (E : ZeroDensityData2 L) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.classMass (scaledTop E r) V ≤ r := by
  classical
  unfold ZeroDensityData2.classMass
  rw [Finset.sum_eq_single V]
  · simp only [scaledTop]
    split_ifs <;> omega
  · intro b hb hBExtra
    simp only [Finset.mem_filter] at hb
    simp only [scaledTop]
    rw [if_neg]
    rintro ⟨_, hfix⟩
    exact hBExtra (hfix.symm.trans hb.2)
  · intro hV
    simp only [scaledTop]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩, h2⟩)

theorem orbit_depth_sum_point_le (E : ZeroDensityData2 L) (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.classMass (pointSiteDepth W r) V ≤ r := by
  unfold ZeroDensityData2.classMass
  simp only [pointSiteDepth, Prod.mk.eta, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs <;> omega

theorem height_approximation_of_admissible_modulus (E : ZeroDensityData2 L) {m r q : ℕ} (h : E.IsAdmissibleModulus3 m (2 * r) q) : E.AdmissibleModulus m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hUpsilonSqLeFourth : E.Υ ^ 2 ≤ E.Υ ^ 4 := Nat.pow_le_pow_right hOneLeUpsilon (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · have hUpsilonSqLeFourthReal : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := by exact_mod_cast hUpsilonSqLeFourth
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_cases hY : 0 ≤ E.sc.Y ^ m
    · exact (mul_le_mul_of_nonneg_left hUpsilonSqLeFourthReal hY).trans h1
    · push_neg at hY
      nlinarith [mul_nonneg (neg_nonneg.mpr hY.le) (sq_nonneg (E.Υ : ℝ))]
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ (2 * r) * E.Υ ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (by omega)) hUpsilonSqLeFourth
      _ ≤ q := h2

end PairingLowerBound

open PairingLowerBound in
theorem model_integral_pos (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) →
      (∀ j, σ j - σ (j + 1) ≤ E.bandScale (E.index7 - E.m₁)) →
      IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      E.bandWidth * (E.siteImage.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 - E.g.β ^ 2 * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) (E.S.nu2 (E.piSuffixProd σ r X)) := by
  intro k
  obtain ⟨k', c₁, hC⟩ := localPairScore hH (k + 4)
  obtain ⟨c₂, hR⟩ := weight_stability_of_level_bound hH k'
  obtain ⟨c₃, hU⟩ := sum_fiber_busemann_le_total hH (k + 2)
  obtain ⟨c₄, hN⟩ := weighted_low_digits_norm_sq_le (L := L) 0
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r q _ σ X hm hrm hMoment hmn hanti hSigmaAux hSigma hStep hLow hAdm
    hFourthPower2 hUpsilonBound hX => ?_⟩
  have hEFirst : E.withinBounds c₁ := hE.mono (by omega)
  have hESecond : E.withinBounds c₂ := hE.mono (by omega)
  have hBoundsThree : E.withinBounds c₃ := hE.mono (by omega)
  have hBoundsFour : E.withinBounds c₄ := hE.mono (by omega)
  have hβ := E.g.betaPos
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) = _
    exact Real.coe_toNNReal _ (mul_pos hβ hZPos).le
  have hAPos : (0 : ℝ) < E.A := by rw [hA]; exact mul_pos hβ hZPos
  have hANeZero : (E.A : ℝ) ≠ 0 := hAPos.ne'
  have hSigmaNonneg2 : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < r
    · have := hanti hj.le
      rw [hSigma r le_rfl] at this
      exact this
    · rw [hSigma j (by omega)]
  have hRLeZ : (r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hrm) hMoment
  have hRLeZCube : (r : ℝ) ≤ E.Z ^ 3 := hRLeZ.trans (by nlinarith)
  have hMRQ : E.AdmissibleModulus m r q := height_approximation_of_admissible_modulus E hFourthPower2
  have hVertexLower : ∀ V ∈ E.siteImage, E.bandWidth * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) - E.g.β * (E.Z ^ (k + 4))⁻¹ ≤
      E.S.b (E.ℛ.evalOrZero (E.weight3 (E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) V)) q X) (E.S.nu2 (E.piSuffixProd σ r X)) := by
    intro V hV
    obtain ⟨τ, i⟩ := V
    obtain ⟨hi, hlo, -⟩ := mem_orbit_reps_props E hV
    have hi' : i < E.index7 := hi
    have hILower : E.index7 - E.m₁ ≤ i := hlo
    have hv1 : ∀ τ' j k, E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) (τ, i) τ' j k ≤ 1 := by
      intro τ' j k
      rw [restrict_apply2 E σ r hV]
      split_ifs
      · rw [← Real.toNNReal_one]
        exact Real.toNNReal_le_toNNReal ((div_le_one hAPos).mpr (hSigmaAux k))
      · exact zero_le_one
    have hModifiedDecreasing : ∀ τ' j k, E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) (τ, i) τ' j (k + 1) ≤
        E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) (τ, i) τ' j k := by
      intro τ' j k
      rw [restrict_apply2 E σ r hV, restrict_apply2 E σ r hV]
      split_ifs with h1 h2 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (hanti (Nat.le_succ k)) hAPos.le)
      · exact (h2 ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩).elim
      · exact zero_le
      · exact le_rfl
    have hvm : ∀ τ' j k, m ≤ k → E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) (τ, i) τ' j k = 0 := by
      intro τ' j k hk
      rw [restrict_apply2 E σ r hV, if_neg]
      rintro ⟨_, hk'⟩
      omega
    have hModifiedBound := ProfileQuadraticForm.bounded_profile_on_weight2 E hv1 hModifiedDecreasing hvm
    have hvf : ∀ τ' j k, E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) (τ, i) τ' j k ≠ 0 →
        k < pointSiteDepth (τ, i) r τ' j := by
      intro τ' j k h
      rw [restrict_apply2 E σ r hV] at h
      split_ifs at h with hc
      · simp only [pointSiteDepth]
        rw [if_pos hc.1]
        exact hc.2
      · exact (h rfl).elim
    have hRBound := hR E hESecond m r _ (pointSiteDepth (τ, i) r) hm hMoment hmn hRLeZCube
      (fun τ' j => by simp only [pointSiteDepth]; split_ifs <;> omega) hModifiedBound
      (fun τ' j μ => weight_le_weight_level_set E hv1 hvf τ' j μ) (fun V' => orbit_depth_sum_point_le E (τ, i) r V')
    have hst : ∀ j, σ j - σ (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ σ j - σ (j + 1) ∧ σ j - σ (j + 1) ≤ E.bandScale i) := by
      intro j
      by_cases hj : j < r
      · rcases hStep j hj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (hLow j).trans (exponential_bound_mono E hILower)⟩
      · left
        rw [hSigma j (by omega), hSigma (j + 1) (by omega), sub_zero]
    have hc := hC E hEFirst m m r q σ σ τ i _ X hm le_rfl hrm hMoment hmn hi' hanti
      (fun j => (hSigmaAux j).trans_eq hA) hSigma hSigma (fun _ => le_rfl) hst ⟨hm, hmn, hMoment, hModifiedBound, hAdm⟩ hRBound hMRQ
      hUpsilonBound hX
    have hs : ∑ j ∈ Finset.range r,
        σ j * ((E.restrictToClass (E.fixedSiteProfile (fun _ => σ) r) (τ, i) τ i j : ℝ≥0) : ℝ) =
        (∑ j ∈ Finset.range r, σ j ^ 2) / E.A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [restrict_apply2 E σ r hV, if_pos ⟨rfl, Finset.mem_range.mp hj⟩,
        Real.coe_toNNReal _ (div_nonneg (hSigmaNonneg2 j) hAPos.le)]
      ring
    rw [hs] at hc
    exact hc
  have hvol : E.S.volume3 (E.S.nu2 (E.piSuffixProd σ r X)) = 0 := (E.S.stageFactor.center_properties (E.piSuffixProd σ r X) (E.piSuffixProd σ r X)).2.1
  have hNBound := hN E hBoundsFour m r q σ X hanti hSigmaAux hSigma hAdm hFourthPower2 hX
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (show 0 < E.P from E.p.1.P.prop.pos)
    have h1 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
      Real.log_le_log (by positivity) E.pow_le
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos hZPos
    linarith
  have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ E.P from E.p.1.P.prop.one_lt.le))
  have hSumSigmaSqLe : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.Z * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ j ∈ Finset.range r, (E.A : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hSigmaNonneg2 j) (hSigmaAux j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ E.Z * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hRLeZ (by positivity)
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hNormLeAZSq : norm2 (E.piSuffixProd σ r X) ≤ E.A * E.Z ^ 2 := by
    rw [pow_zero, inv_one, mul_one] at hNBound
    have hD0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
    have h1 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤
        E.Z * (E.Z * (E.A : ℝ) ^ 2) :=
      mul_le_mul hd hSumSigmaSqLe hs0 hZPos.le
    have hBetaLeA : E.g.β ≤ E.A := by rw [hA]; nlinarith
    have hBetaSqLeASq : E.g.β ^ 2 ≤ (E.A : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le hBetaLeA 2
    have hZ2 : 2 * E.Z ^ 2 ≤ E.Z ^ 4 := by nlinarith
    have hASqDoubleZSqLe : (E.A : ℝ) ^ 2 * (2 * E.Z ^ 2) ≤ (E.A : ℝ) ^ 2 * E.Z ^ 4 :=
      mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
    have hA1 : (E.A : ℝ) ^ 2 ≤ (E.A : ℝ) ^ 2 * E.Z ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have hNormNonneg : 0 ≤ norm2 (E.piSuffixProd σ r X) := normOf_nonneg _
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hdist : dist (E.S.nu2 (E.piSuffixProd σ r X)) ImportedChain.o ≤ E.A * E.Z ^ 2 := by
    have h0 := E.S.stageFactor.dist_center_origin (E.piSuffixProd σ r X)
    calc dist (E.S.nu2 (E.piSuffixProd σ r X)) ImportedChain.o = norm2 (E.piSuffixProd σ r X).center2 := h0
      _ ≤ norm2 (E.piSuffixProd σ r X) := Filtration2.norm_truncation_le E.S.stageFactor.mass_eq_one _
      _ ≤ E.A * E.Z ^ 2 := hNormLeAZSq
  have hCoeffLeOne : ∀ τ j k, E.fixedSiteProfile (fun _ => σ) r τ j k ≤ 1 :=
    fun τ j k => ProfileQuadraticForm.fixed_site_profile_le_one E (σ := fun _ => σ) r (fun _ _ k => hSigmaAux k) τ j k
  have hWeightsDecreasing : ∀ τ j k, E.fixedSiteProfile (fun _ => σ) r τ j (k + 1) ≤ E.fixedSiteProfile (fun _ => σ) r τ j k :=
    fun τ j k => ProfileQuadraticForm.fixed_site_profile_succ_le E (σ := fun _ => σ) r (fun _ _ => hanti) τ j k
  have hCoeffZeroOfLe : ∀ τ j k, m ≤ k → E.fixedSiteProfile (fun _ => σ) r τ j k = 0 :=
    fun τ j k hk => ProfileQuadraticForm.fixed_site_profile_eq_zero_of_le E _ (by omega : r ≤ k) τ j
  have hWeightsBound := ProfileQuadraticForm.bounded_profile_on_weight2 E hCoeffLeOne hWeightsDecreasing hCoeffZeroOfLe
  have hWeightsSupport : ∀ τ j k, E.fixedSiteProfile (fun _ => σ) r τ j k ≠ 0 → k < scaledTop E r τ j := by
    intro τ j k h
    simp only [ZeroDensityData2.fixedSiteProfile] at h
    split_ifs at h with hc
    · simp only [scaledTop]
      rw [if_pos ⟨hc.1, hc.2.1⟩]
      exact hc.2.2
    · exact (h rfl).elim
  have hUBound := hU E hBoundsThree m r q (E.fixedSiteProfile (fun _ => σ) r) (scaledTop E r) X (E.S.nu2 (E.piSuffixProd σ r X)) hm hMoment hmn hRLeZCube
    (fun τ j => by simp only [scaledTop]; split_ifs <;> omega) hWeightsBound
    (fun τ j μ => weight_le_weight_level_set E hCoeffLeOne hWeightsSupport τ j μ) (fun V => orbit_depth_sum_fixed_le E r V) hAdm hMRQ hX hvol hdist
  have hSumVertexLower := Finset.sum_le_sum hVertexLower
  rw [Finset.sum_const, nsmul_eq_mul] at hSumVertexLower
  have hsum : (E.siteImage.card : ℝ) * (E.bandWidth * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤
      E.S.b (E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) (E.S.nu2 (E.piSuffixProd σ r X)) := by
    linarith
  clear hC hR hU hN hVertexLower
  have hPairingEq : E.S.b (E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) (E.S.nu2 (E.piSuffixProd σ r X)) =
      (E.A : ℝ) * E.S.b (E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) (E.S.nu2 (E.piSuffixProd σ r X)) := by
    have h := E.S.stageFactor.busemann_smul_shift E.A 0 (E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X) (E.S.nu2 (E.piSuffixProd σ r X))
    rw [Filtration2.translate_zero] at h
    exact h
  have ht : (E.siteImage.card : ℝ) ≤ E.Z ^ 2 := SliceDecomposition.reps_card_le_Z_sq E
  have key : E.Z * ((E.siteImage.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have hZMulInvSumEq : E.Z * ((E.siteImage.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) =
        (E.Z ^ k)⁻¹ * (((E.siteImage.card : ℝ) + E.Z ^ 2) / E.Z ^ 3) := by
      have hZPowNeZero : E.Z ^ k ≠ 0 := pow_ne_zero _ hZPos.ne'
      rw [pow_add, pow_add]
      field_simp
    rw [hZMulInvSumEq]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h2 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have hAMulBetaEq : (E.A : ℝ) * E.g.β = E.g.β ^ 2 * E.Z := by rw [hA]; ring
  have hABetaErrorLe : (E.A : ℝ) * E.g.β * ((E.siteImage.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤
      E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
    rw [hAMulBetaEq, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)
  have hAs : (E.A : ℝ) * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) = ∑ j ∈ Finset.range r, σ j ^ 2 := by
    field_simp
  have hScaledVertexBound : (E.A : ℝ) * ((E.siteImage.card : ℝ) * (E.bandWidth * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹) =
      E.bandWidth * (E.siteImage.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 -
        (E.A : ℝ) * E.g.β * ((E.siteImage.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) := by
    linear_combination (E.bandWidth * (E.siteImage.card : ℝ)) * hAs
  have hfin := mul_le_mul_of_nonneg_left hsum hAPos.le
  rw [hPairingEq]
  linarith

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

end
