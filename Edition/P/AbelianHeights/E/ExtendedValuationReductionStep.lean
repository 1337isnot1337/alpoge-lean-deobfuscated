/- Reading edition
Relates an extended valuation on a fraction field to base valuations via Gauss norms of
evaluated polynomials, defines degree truncations of power series, and derives an
approximation step for elements of valuation at most one.
-/

module
public import P.AbelianHeights.S.ShiftedScaledGeneratorsInjectivity

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
open NumberField IsDedekindDomain
open scoped WithZero nonZeroDivisors

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} (w : HeightOneSpectrum (𝓞 L))
  (R : Subring K) (τ : R →+* MvPowerSeries (Fin g) L) (extVal : Valuation K ℤᵐ⁰)
  (hExtVal : ∀ r : R, extVal (r : K) = gaussValue3 (w.valuation L) (τ r))

include hExtVal in
theorem ext_val_algebra_map (hR : ∀ c : L, w.valuation L c ≤ 1 → algebraMap L K c ∈ R)
    (hTauLe2 : ∀ (c : L) (h : algebraMap L K c ∈ R), w.valuation L c ≤ 1 → τ ⟨_, h⟩ = MvPowerSeries.C c) (c : L) :
    extVal (algebraMap L K c) = w.valuation L c := by
  have hint : ∀ c, w.valuation L c ≤ 1 → extVal (algebraMap L K c) = w.valuation L c := by
    intro c hc
    have h1 : hasGaussNorm (w.valuation L) (MvPowerSeries.C c : MvPowerSeries (Fin g) L) (w.valuation L c) := by
      simpa using hasGaussNorm_C_mul (hasGaussNorm_one (v := w.valuation L) (g := g)) c
    have := hExtVal ⟨_, hR c hc⟩
    rw [hTauLe2 c _ hc, h1.gaussNorm_eq] at this
    exact this
  by_cases hc : w.valuation L c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hinv : w.valuation L c⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hc0).1 (lt_of_not_ge hc)).le
    have := hint c⁻¹ hinv
    rw [map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

variable {q : ℤᵐ⁰} (hq : q < 1) (hTauBound8 : ∀ r, HasGeometricCoeffBound (w.valuation L) q (τ r))

include hExtVal hq hTauBound8 in
theorem exists_val_eq [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (hValEq14 : ∀ c : L, extVal (algebraMap L K c) = w.valuation L c) (x : K) :
    ∃ c : L, extVal x = extVal (algebraMap L K c) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨α, hα⟩ := (hasGaussNorm_gaussNorm hq (hTauBound8 r)).2
  have hG := hasGaussNorm_gaussNorm hq (hTauBound8 s)
  obtain ⟨β, hβ⟩ := hG.2
  refine ⟨MvPowerSeries.coeff α (τ r) / MvPowerSeries.coeff β (τ s), ?_⟩
  rw [map_div₀ (algebraMap L K), map_div₀ extVal, map_div₀ extVal, hValEq14, hValEq14, hα, hβ]
  exact congrArg₂ (· / ·) (hExtVal r) (hExtVal s)

def truncateBelow (N : ℕ) (H : MvPowerSeries (Fin g) L) : MvPolynomial (Fin g) L :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)).filter (fun α => α.degree < N),
    MvPolynomial.monomial α (MvPowerSeries.coeff α H)

omit [NumberField L] in
theorem truncateBelow_coeff (N : ℕ) (H : MvPowerSeries (Fin g) L) (α : Fin g →₀ ℕ) :
    (truncateBelow N H).coeff α = if α.degree < N then MvPowerSeries.coeff α H else 0 := by
  classical
  simp only [truncateBelow, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hd : α.degree < N
  · have hmem : α ∈ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) := by
      rw [Finset.mem_Iic, Finsupp.le_def]
      intro j
      have : α j ≤ α.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa using (this.trans hd.le)
    simp [hd, hmem]
  · simp [hd]

include hExtVal in
theorem hasGaussNorm_aeval_extVal (T : Fin g → K) {π : L} (hπ : π ≠ 0)
    (hValEq14 : ∀ c : L, extVal (algebraMap L K c) = w.valuation L c)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    (P : MvPolynomial (Fin g) L) :
    hasGaussNorm (w.valuation L) (P : MvPowerSeries (Fin g) L) (extVal (MvPolynomial.aeval T P)) := by
  obtain ⟨k₀, hk⟩ := hS P
  obtain ⟨z, hzMem, hzProp⟩ := hk k₀ le_rfl
  obtain ⟨a, ha⟩ := exists_hasGaussNorm_polynomial (w.valuation L) P
  have h := hExtVal z
  rw [hzMem, hzProp, (hasGaussNorm_C_mul ha _).gaussNorm_eq, map_mul, hValEq14] at h
  have hPiPowNe : w.valuation L (π ^ k₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  rwa [mul_left_cancel₀ hPiPowNe h]

include hExtVal hq hTauBound8 in
theorem exists_polynomial_fraction_approximation [IsFractionRing R K] (hinj : ∀ r : R, r ≠ 0 → τ r ≠ 0)
    (hValEq14 : ∀ c : L, extVal (algebraMap L K c) = w.valuation L c) (T : Fin g → K)
    (hValuationCompat : ∀ P : MvPolynomial (Fin g) L,
      hasGaussNorm (w.valuation L) (P : MvPowerSeries (Fin g) L) (extVal (MvPolynomial.aeval T P)))
    {π : L} (hπ : π ≠ 0)
    (hS : ∀ P : MvPolynomial (Fin g) L, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ z : R, (z : K) = algebraMap L K (π ^ k) *
      MvPolynomial.aeval T P ∧ τ z = MvPowerSeries.C (π ^ k) * (P : MvPowerSeries (Fin g) L))
    {x : K} (hx : extVal x ≤ 1) :
    ∃ (B A : MvPolynomial (Fin g) L) (b : L), b ≠ 0 ∧ extVal (MvPolynomial.aeval T B) = w.valuation L b ∧
      extVal (MvPolynomial.aeval T A) ≤ w.valuation L b ∧
      extVal (MvPolynomial.aeval T B * x - MvPolynomial.aeval T A) < w.valuation L b := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [show algebraMap R K r = (r : K) from rfl, show algebraMap R K s = (s : K) from rfl] at hx ⊢
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsK : (s : K) ≠ 0 := by simpa using hs0
  have hF := hasGaussNorm_gaussNorm hq (hTauBound8 r)
  have hG := hasGaussNorm_gaussNorm hq (hTauBound8 s)
  have hbv : gaussValue3 (w.valuation L) (τ s) ≠ 0 := fun h => hinj s hs0 (hG.eq_zero_iff_series_eq_zero.1 h)
  obtain ⟨α₀, hα₀⟩ := hG.2
  have hCoeffNe : MvPowerSeries.coeff α₀ (τ s) ≠ 0 := by
    intro h
    apply hbv
    rw [← hα₀, h, map_zero]
  have hrs : gaussValue3 (w.valuation L) (τ r) ≤ gaussValue3 (w.valuation L) (τ s) := by
    rw [map_div₀, hExtVal r, hExtVal s] at hx
    exact (div_le_one₀ (zero_lt_iff.2 hbv)).1 hx
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hbv)
  simp only [Units.val_mk0] at hN
  set bv := gaussValue3 (w.valuation L) (τ s)
  have hValBound : ∀ H : MvPowerSeries (Fin g) L, HasGeometricCoeffBound (w.valuation L) q H → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (H - (truncateBelow N H : MvPowerSeries (Fin g) L))) < bv := by
    intro H hH α
    rw [map_sub, MvPolynomial.coeff_coe, truncateBelow_coeff]
    split_ifs with hd
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 hbv
    · rw [sub_zero]
      exact (hH α).trans_lt ((pow_le_pow_right_of_le_one' hq.le (not_lt.1 hd)).trans_lt hN)
  have hle : ∀ (H : MvPowerSeries (Fin g) L) (a : ℤᵐ⁰), hasGaussNorm (w.valuation L) H a → a ≤ bv → ∀ α,
      w.valuation L (MvPowerSeries.coeff α (truncateBelow N H : MvPowerSeries (Fin g) L)) ≤ bv := by
    intro H a ha hab α
    rw [MvPolynomial.coeff_coe, truncateBelow_coeff]
    split_ifs
    · exact (ha.1 α).trans hab
    · rw [map_zero]
      exact zero_le'
  have hLeS := hle (τ s) bv hG le_rfl
  have hLeR := hle (τ r) _ hF hrs
  have hAlphaDegreeLt : α₀.degree < N := by
    by_contra h
    have := (hTauBound8 s α₀).trans (pow_le_pow_right_of_le_one' hq.le (not_lt.1 h))
    rw [hα₀] at this
    exact absurd hN (not_lt.2 this)
  have hBmax : hasGaussNorm (w.valuation L) (truncateBelow N (τ s) : MvPowerSeries (Fin g) L) bv :=
    ⟨hLeS, α₀, by rw [MvPolynomial.coeff_coe, truncateBelow_coeff, if_pos hAlphaDegreeLt, hα₀]⟩
  have hValS : extVal (MvPolynomial.aeval T (truncateBelow N (τ s))) = bv := (hValuationCompat _).unique2 hBmax
  have hValR : extVal (MvPolynomial.aeval T (truncateBelow N (τ r))) ≤ bv := by
    obtain ⟨α, hα⟩ := (hValuationCompat (truncateBelow N (τ r))).2
    rw [← hα]
    exact hLeR α
  refine ⟨truncateBelow N (τ s), truncateBelow N (τ r), _, hCoeffNe, hValS.trans hα₀.symm, hα₀.symm ▸ hValR, ?_⟩
  rw [hα₀]
  obtain ⟨sDegree, hCancels⟩ := hS (truncateBelow N (τ s))
  obtain ⟨rDegree, hRDegSpec⟩ := hS (truncateBelow N (τ r))
  obtain ⟨liftS, hLiftSumBound, hLiftSumSpec⟩ := hCancels (max sDegree rDegree) (le_max_left _ _)
  obtain ⟨liftR, hTripleBound, hTripleSpec2⟩ := hRDegSpec (max sDegree rDegree) (le_max_right _ _)
  have hm0 : w.valuation L (π ^ max sDegree rDegree) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hπ)
  have hMulDiv : (s : K) * ((r : K) / s) = r := by field_simp
  have hDiffEq : ((liftS * r - liftR * s : R) : K) = algebraMap L K (π ^ max sDegree rDegree) * (s : K) *
      (MvPolynomial.aeval T (truncateBelow N (τ s)) * ((r : K) / s) - MvPolynomial.aeval T (truncateBelow N (τ r))) := by
    push_cast
    rw [hLiftSumBound, hTripleBound]
    simp only [map_pow]
    linear_combination (-(algebraMap L K π ^ max sDegree rDegree * MvPolynomial.aeval T (truncateBelow N (τ s)))) * hMulDiv
  have hTauDiff : τ (liftS * r - liftR * s) = MvPowerSeries.C (π ^ max sDegree rDegree) *
      ((truncateBelow N (τ s) : MvPowerSeries (Fin g) L) * τ r - (truncateBelow N (τ r) : MvPowerSeries (Fin g) L) * τ s) := by
    rw [map_sub, map_mul, map_mul, hLiftSumSpec, hTripleSpec2]
    ring
  have hBvSqNe : bv * bv ≠ 0 := mul_ne_zero hbv hbv
  have hDiffValLt : extVal ((liftS * r - liftR * s : R) : K) < w.valuation L (π ^ max sDegree rDegree) * (bv * bv) := by
    obtain ⟨γ, hγ⟩ := (hasGaussNorm_gaussNorm hq (hTauBound8 (liftS * r - liftR * s))).2
    rw [hExtVal, ← hγ, hTauDiff, MvPowerSeries.coeff_C_mul, map_mul]
    refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.2 hm0)
    have hTruncDiff : (truncateBelow N (τ s) : MvPowerSeries (Fin g) L) * τ r -
        (truncateBelow N (τ r) : MvPowerSeries (Fin g) L) * τ s =
        (truncateBelow N (τ s) : MvPowerSeries (Fin g) L) * (τ r - truncateBelow N (τ r)) -
          (truncateBelow N (τ r) : MvPowerSeries (Fin g) L) * (τ s - truncateBelow N (τ s)) := by ring
    rw [hTruncDiff, map_sub]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ hBvSqNe fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (hLeS p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (hValBound _ (hTauBound8 r) p.2) (zero_lt_iff.2 hbv))
    · rw [MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_lt _ hBvSqNe fun p _ => ?_
      rw [map_mul]
      exact (mul_le_mul' (hLeR p.1) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left (hValBound _ (hTauBound8 s) p.2) (zero_lt_iff.2 hbv))
  rw [hDiffEq, map_mul, map_mul, hValEq14, hExtVal s] at hDiffValLt
  by_contra hNegOne2
  push_neg at hNegOne2
  have := mul_le_mul' (le_refl (w.valuation L (π ^ max sDegree rDegree) * bv)) hNegOne2
  exact absurd hDiffValLt (not_lt.2 (by rw [← mul_assoc]; exact this))

end ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
