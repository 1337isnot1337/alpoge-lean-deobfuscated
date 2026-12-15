/- Reading edition
Assume Dedekind zeta has no zeros to the right of the critical line, together
with the continuation, realization, functional equation and character inputs
below. Multiply the completed factors for one full cycle of powers of ψ.
Only the zeroth power contributes a trivial-character correction. The two
gamma exponents sum separately to the total and complex place counts.
After the discriminant factor is inserted, analytic continuation identifies
the product with a completed Dedekind zeta function. Off the critical line
the product is nonzero, so every factor is nonzero. The index 1 mod ord(ψ)
selects ψ even when its order is one.
-/

module

public import P.Zeta.T.TrivialCharacterPositivity
public import P.Zeta.C.CompletedInducedFunction
public import P.Zeta.I.InducedEulerContinuation
public import P.Zeta.G.GammaFactorsAndCompletedZeta
public import P.Zeta.D.DedekindRealizationOfInduced
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem completed_induced_ne_zero_off_line (hH : heckeAnalyticContinuation) (hR : galoisCharacterRealization) (hDataZ : dedekindZetaFunctionalEquation)
    (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) (hInducedPowerSum : inducedPowerSum) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hFEq : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ trivialIndicator ψ * Complex.exp (artinLogSeries (inducedCharacter H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) (a b : ℕ)
    (ha : (a : ℂ) = (inducedCharacter H ψ 1 + inducedCharacter H ψ τ) / 2)
    (hb : (b : ℂ) = (inducedCharacter H ψ 1 - inducedCharacter H ψ τ) / 2) (Ξ : ℂ → ℂ) (hXiEntire : Differentiable ℂ Ξ)
    (hXiEq2 : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ trivialIndicator ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ s ≠ 0 := by
  intro s hs
  classical
  have hfin : ψ ^ Nat.card H = 1 := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  have hn : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hfin⟩)
  have hcont := fun j : ℕ => exists_entire_induced_euler hH hR H (ψ ^ j)
  choose entireEulerFactor hEulerFactorEntire hPsiPow _ using hcont
  have hxi := fun j : ℕ => exists_completed_induced_function hH hR H (ψ ^ j) (entireEulerFactor j) (hEulerFactorEntire j) (hPsiPow j) φ τ hτ
  choose gammaExponent shiftedGammaExponent haj hbj xiFactor hXiFactorAnalytic hFactorEq4 using hxi
  obtain ⟨M', hMNew, iN, hDedekindEulerFormula, hA', hB'⟩ :=
    GammaFactors.exists_field_dedekind_realization hR (ψ.ker.map H.subtype) φ τ hτ
  obtain ⟨combined, hXi, hLocalEstimate, hCompletedZetaFormula⟩ := hDataZ M'
  have hnz := GammaFactors.completed_zeta_ne_zero_off_line M' (hERHInput M') combined hXi hLocalEstimate hCompletedZetaFormula
  have hP1 : ∀ g, ∑ j ∈ Finset.range (orderOf ψ), inducedCharacter H (ψ ^ j) g =
      inducedCharacter (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ) g :=
    fun g => hInducedPowerSum _ H ψ g
  have hTrivialIndicatorSum : ∑ j ∈ Finset.range (orderOf ψ), trivialIndicator (ψ ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [trivialIndicator]
    · intro j hj hj0
      simp only [trivialIndicator, if_neg (pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj))]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have hSumPlaces : ∑ j ∈ Finset.range (orderOf ψ), gammaExponent j = InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), gammaExponent j : ℕ) : ℂ) =
        ((InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hA', Nat.cast_sum]
      simp only [haj, ← Finset.sum_div, Finset.sum_add_distrib, hP1]
    exact_mod_cast h
  have hSumComplexPlaces : ∑ j ∈ Finset.range (orderOf ψ), shiftedGammaExponent j = InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), shiftedGammaExponent j : ℕ) : ℂ) = ((InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hB', Nat.cast_sum]
      simp only [hbj, ← Finset.sum_div, Finset.sum_sub_distrib, hP1]
    exact_mod_cast h
  have hXiProductEq : ∀ z : ℂ, 1 < z.re → ∏ j ∈ Finset.range (orderOf ψ), xiFactor j z =
      z * (z - 1) * Gammaℝ z ^ InfinitePlace.nrRealPlaces M' * Gammaℂ z ^ InfinitePlace.nrComplexPlaces M' *
        dedekindZeta M' z := by
    intro z hz
    have hRePos : 0 < z.re := by linarith
    rw [Finset.prod_congr rfl (fun j _ => hFactorEq4 j z hRePos)]
    simp only [hPsiPow _ z hz, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Complex.exp_sum]
    have hSumPsiTerms : ∑ j ∈ Finset.range (orderOf ψ), artinLogSeries (inducedCharacter H (ψ ^ j)) z =
        artinLogSeries (inducedCharacter (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ)) z := by
      have := LocalFactors.artinLogSeries_linear_sum (Finset.range (orderOf ψ)) (fun _ => (1 : ℂ))
        (fun j => inducedCharacter H (ψ ^ j)) hz
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext g
      exact hP1 g
    rw [hTrivialIndicatorSum, hSumPlaces, hSumComplexPlaces, hSumPsiTerms, hDedekindEulerFormula z hz, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow,
      pow_add]
    ring
  have hDiscrCastNeZero : ((|(discr M' : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M')))
  have hXiProductDiff : Differentiable ℂ (fun z => ∏ j ∈ Finset.range (orderOf ψ), xiFactor j z) :=
    by
      have h := Differentiable.finset_prod (u := Finset.range (orderOf ψ)) (fun j _ => hXiFactorAnalytic j)
      convert h using 1
      funext z
      exact (Finset.prod_apply z _ _).symm
  have hXiProductMulDiff : Differentiable ℂ (fun z => (∏ j ∈ Finset.range (orderOf ψ), xiFactor j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) :=
    hXiProductDiff.mul ((differentiable_const _).mul (differentiable_id.div_const 2)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have hProductWithDiscriminant : (fun z => (∏ j ∈ Finset.range (orderOf ψ), xiFactor j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) = combined := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hXiProductMulDiff.analyticAt z)
      (fun z _ => hXi.analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    beta_reduce
    rw [hCompletedZetaFormula z hz', hXiProductEq z hz', Complex.cpow_def_of_ne_zero hDiscrCastNeZero]
    ring
  have hPs : ∏ j ∈ Finset.range (orderOf ψ), xiFactor j s ≠ 0 := by
    intro h0
    apply hnz s hs
    rw [← congrFun hProductWithDiscriminant s]
    simp only [h0, zero_mul]
  obtain ⟨psiIndex, hj0⟩ : ∃ psiIndex, psiIndex = 1 % orderOf ψ := ⟨_, rfl⟩
  have hPsiIndexMem : psiIndex ∈ Finset.range (orderOf ψ) := by
    rw [hj0]; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have hPsiPowEq : ψ ^ psiIndex = ψ := by rw [hj0, pow_mod_orderOf, pow_one]
  have hXiFactorNeZero : xiFactor psiIndex s ≠ 0 := Finset.prod_ne_zero_iff.mp hPs psiIndex hPsiIndexMem
  have hIndexCoeffEqA : gammaExponent psiIndex = a := by
    have h := haj psiIndex
    rw [hPsiPowEq, ← ha] at h
    exact_mod_cast h
  have hIndexCoeffEqB : shiftedGammaExponent psiIndex = b := by
    have h := hbj psiIndex
    rw [hPsiPowEq, ← hb] at h
    exact_mod_cast h
  have hXiEqFactor : Ξ = xiFactor psiIndex := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hXiEntire.analyticAt z)
      (fun z _ => (hXiFactorAnalytic psiIndex).analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    rw [hXiEq2 z (by linarith), hFactorEq4 psiIndex z (by linarith), hFEq z hz', hPsiPow psiIndex z hz', hPsiPowEq, hIndexCoeffEqA, hIndexCoeffEqB]
  rw [hXiEqFactor]
  exact hXiFactorNeZero

end ZetaTheory.AuxiliaryInterpolation
