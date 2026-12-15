import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.GoodPrimes
import MordellPlaneCurves.Arith.IntegralClearing
import MordellPlaneCurves.Arith.ModelNormalization
import MordellPlaneCurves.Arith.NumberFieldBasis
import MordellPlaneCurves.Arith.NumberFieldHeights
import MordellPlaneCurves.Arith.PolynomialHeights
import MordellPlaneCurves.Arith.WittModelSpecs

/-!
# Integral Model Clearing, Five-Variable Witness, and `NumberFieldModelReductionProp`

Reading edition of project 11 `P.M10611` number-field reduction bridge modules:
- `P.M35372` (lines 1–93): avoiding infinite-place half-balls via natural shifts
  (`exists_nat_shift_infinitePlace_ge_half` / `w083346`) and height bounds from vanishing of
  the discriminant resultant at `(1, t)` (`absoluteLogHeight_le_of_resultant_vanishing` /
  `w924048`).
- `P.M53745` (lines 1–383): clearing denominators and shifting coordinates to produce either a
  direct height bound on `t` or an integral `IsCommRingBivariateForm` model with `w t' ≤ 2`
  and nonvanishing discriminant resultants at `(0, 1)` and `(1, t')`
  (`shiftDiscrDegBound` / `w943011`, `integralModelHeightConst` / `w639024`,
  `shiftScaleHeightConst` / `w998672`, `absoluteLogHeight_le_or_exists_integral_model` /
  `w706114`).
- `P.M21353` (lines 1–286): combining integral model clearing, five-variable witness
  construction (`P.M22479`), and good-prime selection (`P.M17409`, `P.M38393`) to establish
  `NumberFieldModelReductionProp (nfBridgeParam integralClearingConst)`
  (`combinedIntegralHeightConst` / `w528330`,
  `exists_fiveVar_integral_witness_or_height_bound` / `w297383`,
  `nfBridgeScaleFactor` / `w316249`, `nfBridgeScaleFactor_inequalities` / `w807799`,
  `nfBridgeRealInequalities` / `w280588`, `nfBridgeParam` / `w562881`,
  `number_field_model_reduction` / `w772490`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules (`P.M81657`, `P.M87940`) can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField Polynomial Module
open RationalAbcReading
open RationalAbcReading.Certificates (PrimeFieldClosure)

/-! ### Infinite-Place Shift Avoidance and Vanishing-Resultant Height Bound (`P.M35372`) -/

section InfinitePlaceShift

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M35372 · lines 13–52
-- w464105
private theorem card_infinitePlace_le_finrank :
    Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

-- w203461
private theorem card_filter_infinitePlace_lt_half_le_one (w : InfinitePlace F) (u : F)
    (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have hlt1 : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have hlt2 : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

/-- There exists a small natural shift `j ≤ finrank ℚ F + q.natDegree` such that `-j` is not a
root of `q` and `1 / 2 ≤ w (u + j)` at every infinite place `w`. (`w083346`) -/
theorem exists_nat_shift_infinitePlace_ge_half (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ =>
      card_filter_infinitePlace_lt_half_le_one w u S).trans <| by
      simpa using card_infinitePlace_le_finrank (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_)
      fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, hjS, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at hjB
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hjS),
    fun h0 => hjB.2 (Finset.mem_filter.2 ⟨hjS, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact hjB.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hjS, hlt⟩⟩)

-- Project 11 · P.M35372 · lines 54–91
/-- Height bound on `t : F` when the discriminant resultant of an integral model `G₀` vanishes at
`(1, t)` and not at `(0, 1)`, and `w t ≤ 2` at every infinite place `w`. (`w924048`) -/
theorem absoluteLogHeight_le_of_resultant_vanishing {a N d : ℕ} (hd : finrank ℚ F = d)
    {G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsCommRingBivariateForm a N G₀)
    {L : ℝ} (hL : 0 ≤ L)
    (hGL : ∀ i e, Real.log (max 1 (house (((G₀.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative G₀).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (h01 : MvPolynomial.eval ![0, 1]
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t]
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) :
    absoluteLogHeight t ≤ resultantLogHouseConst a N d * (1 + L) + Real.log 2 := by
  have hRmap : MvPolynomial.map (algebraMap (𝓞 F) F)
      (commRingResultantNorm G₀ (derivative G₀)) =
      resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀)) := by
    rw [derivative_map]
    exact map_commRingResultantNorm (𝓞 F) F (algebraMap (𝓞 F) F) G₀ (derivative G₀) hG.monic
  have hRhF := resultantNorm_derivative_isHomogeneous (isBivariateForm_integralFormToField hG)
  have hh : (commRingResultantNorm G₀ (derivative G₀)).IsHomogeneous (N * (a * (N - 1))) :=
    is_homogeneous_of_map_injective RingOfIntegers.coe_injective (by rw [hRmap]; exact hRhF)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X])
    (commRingResultantNorm G₀ (derivative G₀))
  have hP0 : Polynomial.aeval t P = 0 := by rw [aeval_aeval_one_X, hRmap]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply h01
    rw [eval_zero_one_eq_coeff_dehomogenize hRhF, ← hRmap, ← map_dehomogenize, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t hP0)
  rw [Algebra.smul_def] at hy
  have hlc : logHouseInt P.leadingCoeff ≤ resultantLogHouseConst a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := coeff_aeval_one_X_eq_zero_or_coeff hh P.natDegree
    · exact absurd h hc0
    · unfold logHouseInt
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact logHouse_commRingResultantNorm_le a N d F hd G₀ (derivative G₀) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (coeff_derivative_isHomogeneous hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) hGL hDL e
  linarith [absoluteLogHeight_le_of_infinitePlaces_le_two hc0 hy hw]

end InfinitePlaceShift

/-! ### Integral Model Clearing and Shift-Scale Normalization (`P.M53745`) -/

section IntegralModelShift

-- Project 11 · P.M53745 · lines 13–105
/-- Degree bound `d + N * (a * (N - 1))` for the shift parameter `j`. (`w943011`) -/
def shiftDiscrDegBound (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

/-- Height factor `(a * N + 2) * (shiftDiscrDegBound a N d + d + 2)` for the cleared integral
model coefficients. (`w639024`) -/
def integralModelHeightConst (a N d : ℕ) : ℕ :=
  (a * N + 2) * (shiftDiscrDegBound a N d + d + 2)

/-- Combined shift-and-scale height constant `cr * (1 + N + K₀) + 1 + J + K₀`. (`w998672`) -/
def shiftScaleHeightConst (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + integralModelHeightConst a N d) + 1 + shiftDiscrDegBound a N d +
    integralModelHeightConst a N d

section Helpers

variable {F : Type} [Field F] [NumberField F]

-- w044480
private theorem shiftScaleHeightBound_step {a N d n c j : ℕ} (hn : n ≤ a * N)
    (hc : 1 + n + c ≤ a * N + 2) (hj : j ≤ shiftDiscrDegBound a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ integralModelHeightConst a N d * X := by
  have key : n + (1 + n + c) * d + n * shiftDiscrDegBound a N d ≤ integralModelHeightConst a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (shiftDiscrDegBound a N d) hn
    unfold integralModelHeightConst
    nlinarith
  have hcast : (n : ℝ) + (1 + n + c) * d + n * shiftDiscrDegBound a N d ≤
      integralModelHeightConst a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ shiftDiscrDegBound a N d := by exact_mod_cast hj
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right hn0 hX
  have e2 : (n : ℝ) * j ≤ n * shiftDiscrDegBound a N d * X :=
    (mul_le_mul_of_nonneg_left hj' hn0).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * shiftDiscrDegBound a N d) * X := by nlinarith
    _ ≤ integralModelHeightConst a N d * X := mul_le_mul_of_nonneg_right hcast (by linarith)

-- w891454
private theorem logHouse_coeff_derivative_add_le {a N : ℕ}
    {G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsCommRingBivariateForm a N G₀)
    {L : ℝ} (_hL : 0 ≤ L)
    (hGL : ∀ i e, Real.log (max 1 (house (((G₀.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative G₀).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [coeff_derivative_bivariate, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine logHouse_le_of_le_exp (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (G₀.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((G₀.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (le_exp_of_log_max_le (hGL (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [house_natCast]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (logHouse_eq_zero_of_le_one ?_).trans_le (by positivity)
    simp [house_zero]

-- w440555
private theorem exists_common_nat_denom_clearing_model (G : (BivariatePoly F)[X]) (α β : F)
    (lam : BivariatePoly F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F *
        (bivariatePolyHeight G + mvPolyHeight lam + absoluteLogHeight α + absoluteLogHeight β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧
      (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := exists_common_nat_denom_clearing
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := exists_common_nat_denom_clearing lam.support lam.coeff
  obtain ⟨m₃, hm₃, hy₃, hl₃⟩ := exists_common_nat_denom_clearing Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ hm₃) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * absoluteLogHeight ((G.coeff p.1).coeff p.2) =
        finrank ℚ F * bivariatePolyHeight G := by
      rw [Finset.sum_sigma, bivariatePolyHeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mvPolyHeight, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * absoluteLogHeight (lam.coeff e) =
        finrank ℚ F * mvPolyHeight lam := by
      rw [mvPolyHeight, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * absoluteLogHeight (![α, β] i) =
        finrank ℚ F * (absoluteLogHeight α + absoluteLogHeight β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ hl₃]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (hy₃ 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (hy₃ 1 (Finset.mem_univ _))

end Helpers

-- Project 11 · P.M53745 · lines 107–383
/-- Given a solution `(s, t)` of `ModelData a N G α β lam`, either `absoluteLogHeight t` is
already bounded by `shiftScaleHeightConst resultantLogHouseConst a N d * modelHeightParam G α β lam`,
or there is an integral shift-scaled model `(G₀, α₁, β₁, lam₀)` and shifted solution `(s', t')`
satisfying `∀ w, w t' ≤ 2` and nonvanishing discriminant resultants at `(0, 1)` and `(1, t')`.
(`w706114`) -/
theorem absoluteLogHeight_le_or_exists_integral_model :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      absoluteLogHeight t ≤
          (shiftScaleHeightConst resultantLogHouseConst) a N d * modelHeightParam G α β lam ∨
      ∃ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₀ : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        IsCommRingBivariateForm a N G₀ ∧
        ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
          (lam₀.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤
          (shiftScaleHeightConst resultantLogHouseConst) a N d * modelHeightParam G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤
          (shiftScaleHeightConst resultantLogHouseConst) a N d * modelHeightParam G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤
          (shiftScaleHeightConst resultantLogHouseConst) a N d * modelHeightParam G α β lam ∧
        (∀ m, Real.log (max 1 (house ((lam₀.coeff m : 𝓞 F) : F))) ≤
          (shiftScaleHeightConst resultantLogHouseConst) a N d * modelHeightParam G α β lam) ∧
        MvPolynomial.eval ![0, 1]
          (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 ∧
        MvPolynomial.eval ![1, t']
          (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 ∧
        (integralFormToField G₀).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        absoluteLogHeight t ≤
          absoluteLogHeight t' +
            (shiftScaleHeightConst resultantLogHouseConst) a N d * modelHeightParam G α β lam ∧
        absoluteLogHeight t' ≤
          absoluteLogHeight t +
            (shiftScaleHeightConst resultantLogHouseConst) a N d * modelHeightParam G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := modelHeightParam G α β lam with hXdef
  set J := shiftDiscrDegBound a N d with hJdef
  set K0 := integralModelHeightConst a N d with hK0def
  set cm := (shiftScaleHeightConst resultantLogHouseConst a N d : ℝ) with hcmdef
  set cr := (resultantLogHouseConst a N d : ℝ) with hcrdef
  have hN := hD.N2
  have ha := hD.a1
  have hsum : bivariatePolyHeight G + mvPolyHeight lam + absoluteLogHeight α + absoluteLogHeight β ≤
      X := by
    simp only [hXdef, modelHeightParam]
    linarith [log_abs_discr_nonneg' F]
  have hX1 : 1 ≤ X := by
    simp only [hXdef, modelHeightParam]
    linarith [bivariatePolyHeight_nonneg G, mvPolyHeight_nonneg lam, absoluteLogHeight_nonneg' α,
      absoluteLogHeight_nonneg' β, log_abs_discr_nonneg' F]
  have hX0 : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hcm_eq : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [hcmdef, hcrdef, shiftScaleHeightConst, hJdef, hK0def]
    push_cast
    ring
  have hcr0 : 0 ≤ cr := Nat.cast_nonneg _
  have hK0_0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hcrpos : 0 ≤ cr * (1 + N + K0) := by positivity
  have hK0X : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ hX0
    linarith
  have hJX : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ hX0
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog2_0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases ht0 : t = 0
  · left
    rw [ht0, absoluteLogHeight_zero]
    exact mul_nonneg (by positivity) hX0
  have hresHom := resultantNorm_derivative_isHomogeneous hD.form
  obtain ⟨j, hjle, hjeval, hwj⟩ := exists_nat_shift_infinitePlace_ge_half t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (resultantNorm G (derivative G)))
    (aeval_X_one_ne_zero hresHom (resultantNorm_derivative_ne_zero hD))
  have hjJ : j ≤ J := hjle.trans (by
    rw [hd, hJdef, shiftDiscrDegBound]
    exact Nat.add_le_add_left (nat_degree_aeval_X_one_le hresHom) _)
  have heval_j : MvPolynomial.eval ![-(j : F), 1] (resultantNorm G (derivative G)) ≠ 0 := by
    rwa [eval_aeval_X_one] at hjeval
  have hjR : (j : ℝ) ≤ J := by exact_mod_cast hjJ
  have hjlog2 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul hjR (hlog2.trans hX1) hlog2_0 hJ0
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hwj (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have h1jt : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ ht0]; ring
    rw [e]
    exact mul_ne_zero ht0 hu0
  have ht'_inv : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [ht'_inv, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (hwj w)
      _ = 2 := by norm_num
  have hinv1 := (absoluteLogHeight_arith_identities F (t⁻¹ + (j : F))).2.2.1
  have hinv2 := (absoluteLogHeight_arith_identities F t).2.2.1
  have hle_t : absoluteLogHeight (t / (1 + (j : F) * t)) ≤ absoluteLogHeight t + j * Real.log 2 := by
    rw [ht'_inv, hinv1, ← hinv2]
    exact absoluteLogHeight_add_nat_le t⁻¹ j
  have hge_t : absoluteLogHeight t ≤ absoluteLogHeight (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [ht'_inv, hinv1, ← hinv2]
    simpa using absoluteLogHeight_sub_nat_le (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, hm_log, hmG, hmlam, hmα, hmβ⟩ := exists_common_nat_denom_clearing_model G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have hnatR (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace hm_log : Real.log m ≤ d * X :=
    hdR ▸ hm_log.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hht_house (x : F) (hx : absoluteLogHeight x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := exists_pos_nat_denom_clearing x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx hd0)
  have hG_house (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine hht_house _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, absoluteLogHeight_zero]
      exact hX0
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc absoluteLogHeight ((G.coeff i).coeff e) ≤ mvPolyHeight (G.coeff i) :=
          Finset.single_le_sum (f := fun e => absoluteLogHeight ((G.coeff i).coeff e))
            (fun _ _ => absoluteLogHeight_nonneg' _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ bivariatePolyHeight G :=
          Finset.single_le_sum (f := fun i => mvPolyHeight (G.coeff i))
            (fun _ _ => mvPolyHeight_nonneg _) hi
      _ ≤ X := by linarith [mvPolyHeight_nonneg lam, absoluteLogHeight_nonneg' α,
          absoluteLogHeight_nonneg' β]
  have hlam_house (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine hht_house _ ?_
    by_cases he : e ∈ lam.support
    · calc absoluteLogHeight (lam.coeff e) ≤ mvPolyHeight lam :=
            Finset.single_le_sum (f := fun e => absoluteLogHeight (lam.coeff e))
              (fun _ _ => absoluteLogHeight_nonneg' _) he
        _ ≤ X := by linarith [bivariatePolyHeight_nonneg G, absoluteLogHeight_nonneg' α,
            absoluteLogHeight_nonneg' β]
    · rw [MvPolynomial.notMem_support_iff.1 he, absoluteLogHeight_zero]
      exact hX0
  have hα_house : Real.log (max 1 (house α)) ≤ d * X :=
    hht_house α (by linarith [bivariatePolyHeight_nonneg G, mvPolyHeight_nonneg lam,
      absoluteLogHeight_nonneg' β])
  have hβ_house : Real.log (max 1 (house β)) ≤ d * X :=
    hht_house β (by linarith [bivariatePolyHeight_nonneg G, mvPolyHeight_nonneg lam,
      absoluteLogHeight_nonneg' α])
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmexp : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 hm_log
  have hGcomm : IsCommRingBivariateForm a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have hGN : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have hlifts (i) : (G.map (shiftScaleBivariate (m : F) (j : F) :
      BivariatePoly F →+* BivariatePoly F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := C_pow_mul_shiftScaleBivariate_mem_range_map_int (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (mem_support_coeff_of_isCommRingBivariateForm hGcomm he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (hnatR m) (e 0 + e 1 - 1)) (hmG i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hGN, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨G₀, hG₀map⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hlifts i))
  have hG₀eq : integralFormToField G₀ =
      G.map (shiftScaleBivariate (m : F) (j : F) : BivariatePoly F →+* BivariatePoly F) :=
    hG₀map
  obtain ⟨lam₀, hlam₀⟩ := RingHom.mem_range.1
    (C_pow_mul_shiftScaleBivariate_mem_range_map_int lam m j 2 fun e _ => by
      obtain ⟨y, hy⟩ := RingHom.mem_range.1
        (R.mul_mem (R.pow_mem (hnatR m) (e 0 + e 1 + 1)) (hmlam e))
      refine ⟨y, ?_⟩
      rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
      ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem hmα (R.mul_mem (hnatR j) hmβ))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 hmβ
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have hβ₁' : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have hD₀ : ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
      (lam₀.map (algebraMap (𝓞 F) F)) := by
    rw [hG₀eq, hlam₀, hα₁', hβ₁']
    exact modelData_shiftScaleBivariate hD hmF (j : F)
  have hG₀form : IsCommRingBivariateForm a N G₀ := isCommRingBivariateForm_of_map_injective
    RingOfIntegers.coe_injective ⟨hD₀.form.monic, hD₀.form.deg, hD₀.form.hom⟩
  have hres_eq : resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀)) =
      shiftScaleBivariate (m : F) (j : F) (resultantNorm G (derivative G)) := by
    rw [hG₀eq]
    exact resultantNorm_map_shiftScaleBivariate hD.form.monic _ _
  have h01 : MvPolynomial.eval ![0, 1]
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 := by
    rw [hres_eq, eval_shiftScaleBivariate,
      show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_scaled_of_is_homogeneous hresHom]
    exact mul_ne_zero (pow_ne_zero _ hmF) heval_j
  set t' := t / (1 + (j : F) * t) with ht'
  have h1t'_eq : MvPolynomial.eval ![1, t']
      (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (resultantNorm G (derivative G)) := by
    rw [hres_eq, eval_shiftScaleBivariate, ← eval_scaled_of_is_homogeneous hresHom]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have hst' : (integralFormToField G₀).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hG₀eq, eval₂_map_shiftScaleBivariate hD.form (m : F) (j : F) s t h1jt, hst, mul_zero]
  have hG₀Λ (i e) : Real.log (max 1 (house (((G₀.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((G₀.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (shiftScaleBivariate (m : F) (j : F) :
          BivariatePoly F →+* BivariatePoly F)).coeff i).coeff e := by
      rw [← hG₀eq, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := logHouse_coeff_C_pow_mul_shiftScaleBivariate_le (hD.form.hom i hi.le) m j 0 hm1
        (by positivity) (hG_house i) hm_log e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (shiftScaleHeightBound_step hn (by omega) hjJ hX1)
    · refine (logHouse_eq_zero_of_le_one ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact house_zero.trans_le zero_le_one
      · rw [hGN, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact house_one.le
        · exact house_zero.trans_le zero_le_one
  have hlam₀Λ (e) : Real.log (max 1 (house ((lam₀.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((lam₀.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * shiftScaleBivariate (m : F) (j : F) lam).coeff e := by
      rw [← hlam₀, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (logHouse_coeff_C_pow_mul_shiftScaleBivariate_le hD.lamHom m j 2 hm1 (by positivity)
      hlam_house hm_log e).trans (shiftScaleHeightBound_step (by omega) (by omega) hjJ hX1)
  have hmul_house (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [house_natCast]
          exact mul_le_mul hmexp (le_exp_of_log_max_le hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have hstep1 := shiftScaleHeightBound_step (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) hjJ hX1
  push_cast at hstep1
  have hα₁Λ : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [house_natCast, add_mul, one_mul]
            gcongr
            exacts [hmul_house α hα_house, hmul_house β hβ_house]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (logHouse_le_of_le_exp (by positivity) h).trans ?_
    linarith only [hstep1]
  have hβ₁Λ : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [hβ₁']
    refine (logHouse_le_of_le_exp (by positivity) (hmul_house β hβ_house)).trans ?_
    linarith only [hstep1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (resultantNorm G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t']
        (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) = 0 := by
      rw [h1t'_eq, hz, mul_zero]
    have hK0X0 : (0 : ℝ) ≤ K0 * X := by positivity
    have hres_ht := absoluteLogHeight_le_of_resultant_vanishing hd hG₀form (L := N + K0 * X)
      (by positivity) (fun i e => (hG₀Λ i e).trans (by linarith only [hN0]))
      (logHouse_coeff_derivative_add_le hG₀form hK0X0 hG₀Λ) h01 hz' hw'
    have hcrX : cr ≤ cr * X := le_mul_of_one_le_right hcr0 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [hcm_eq]
      ring
    have hcrNX : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [hge_t, hres_ht, hjlog2, hcrX, hlog2, hX1, e1, e2, hK0X0, hcrNX]
  · right
    refine ⟨G₀, α₁, β₁, lam₀, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', hG₀form, hD₀,
      fun i m => (hG₀Λ i m).trans hK0X, hα₁Λ.trans hK0X, hβ₁Λ.trans hK0X,
      fun e => (hlam₀Λ e).trans hK0X, h01, ?_, hst', by linarith only [hge_t, hjlog2, hJX],
      by linarith only [hle_t, hjlog2, hJX], hw'⟩
    rw [h1t'_eq]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hmF h1jt)) hz

end IntegralModelShift

/-! ### Complete Number-Field Model Reduction (`P.M21353`) -/

section NumberFieldReduction

-- Project 11 · P.M21353 · lines 13–100
/-- Combined integral height constant `cm a N d + cClearing a N d * (cm a N d + 1)`.
(`w528330`) -/
def combinedIntegralHeightConst (cm cClearing : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + cClearing a N d * (cm a N d + 1)

-- w420542
private theorem one_add_log_abs_discr_le_modelHeightParam {F : Type} [Field F] [NumberField F]
    (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F) :
    1 + Real.log |(discr F : ℝ)| ≤ modelHeightParam G α β lam := by
  unfold modelHeightParam
  linarith [bivariatePolyHeight_nonneg G, absoluteLogHeight_nonneg' α,
    absoluteLogHeight_nonneg' β, mvPolyHeight_nonneg lam]

/-- Gives `1 ≤ d`, `1 ≤ X` and `1 + log |disc F| ≤ X` for `X = modelHeightParam G α β lam`, and either
`absoluteLogHeight t ≤ combinedIntegralHeightConst ... * X` or an integral model `(G₀, α₁, β₁, lam₀)`
with a common zero `z` of the `fiveVarRelation G₀ m0 i` and explicit log-house and norm bounds. (`w297383`) -/
theorem exists_fiveVar_integral_witness_or_height_bound :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ modelHeightParam G α β lam ∧
      1 + Real.log |(discr F : ℝ)| ≤ modelHeightParam G α β lam ∧
      (absoluteLogHeight t ≤
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam ∨
       ∃ (G₀ : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₀ : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
        IsCommRingBivariateForm a N G₀ ∧
        ModelData a N (integralFormToField G₀) (α₁ : F) (β₁ : F)
          (lam₀.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((G₀.coeff i).coeff m : 𝓞 F) : F))) ≤
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam ∧
        (∀ m, Real.log (max 1 (house ((lam₀.coeff m : 𝓞 F) : F))) ≤
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam ∧
        (∀ i, (fiveVarRelation G₀ m0 i).totalDegree ≤ wittPrimeCutoff a N d ∧
          (∀ m, Real.log (max 1 (house (((fiveVarRelation G₀ m0 i).coeff m : 𝓞 F) : F))) ≤
            (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
              integralClearingConst) a N d * modelHeightParam G α β lam) ∧
          MvPolynomial.eval z (fiveVarRelation G₀ m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ fiveVarWeight a l *
          (absoluteLogHeight t +
            (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
              integralClearingConst) a N d * modelHeightParam G α β lam)) ∧
        (d : ℝ) * (absoluteLogHeight t -
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam) ≤
          integerLogHeight (Algebra.norm ℤ (z 0)) ∧
        integerLogHeight (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (absoluteLogHeight t +
          (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
            integralClearingConst) a N d * modelHeightParam G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1]
          (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)]
          (resultantNorm (integralFormToField G₀) (derivative (integralFormToField G₀))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := one_add_log_abs_discr_le_modelHeightParam G α β lam
  have hL := log_abs_discr_nonneg' F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have hcm0 : (0 : ℝ) ≤ shiftScaleHeightConst resultantLogHouseConst a N d := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ integralClearingConst a N d := Nat.cast_nonneg _
  have hc : (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
      integralClearingConst a N d : ℝ) =
      shiftScaleHeightConst resultantLogHouseConst a N d +
        integralClearingConst a N d * (shiftScaleHeightConst resultantLogHouseConst a N d + 1) := by
    push_cast [combinedIntegralHeightConst]
    ring
  rw [hc]
  rcases absoluteLogHeight_le_or_exists_integral_model a N d F hd G α β lam hD s t hst with
    ht_le | ⟨G₀, α₁, β₁, lam₀, s', t', hG₀, hD₀, hG₀Λ, hα₁Λ, hβ₁Λ, hlam₀Λ, h01, h1t', hst', hlo,
      hhi, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ shiftScaleHeightConst resultantLogHouseConst a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hc0 h1)
      (by linarith : (0 : ℝ) ≤ modelHeightParam G α β lam)]
  right
  obtain ⟨m0, z, hzrel, hm0Λ, hzΛ, hnorm_lo, hnorm_hi, hm0ne, hz0ne, hxz⟩ :=
    exists_integral_fiveVar_witness_of_infinitePlaces_le_two a N d F hd G₀ s' t' _
      (mul_nonneg hcm0 (by linarith)) hD.a1 hD.N2 hG₀ hG₀Λ h01 h1t' hst' hw
  generalize modelHeightParam G α β lam = X at *
  generalize (shiftScaleHeightConst resultantLogHouseConst a N d : ℝ) = cm at *
  generalize (integralClearingConst a N d : ℝ) = cClearing at *
  have hX0 : 0 ≤ X := by linarith
  have hcmX : cm * X ≤ (cm + cClearing * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg hc0 (by linarith : 0 ≤ cm + 1)) hX0]
  have hdiscr : cClearing * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤
      (cm + cClearing * (cm + 1)) * X := by
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 hX), mul_nonneg hcm0 hX0]
  have hqm : cClearing * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤
      (cm + cClearing * (cm + 1)) * X := by
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 hX)]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨G₀, α₁, β₁, lam₀, m0, z, hG₀, hD₀, fun i m => (hG₀Λ i m).trans hcmX,
    hα₁Λ.trans hcmX, hβ₁Λ.trans hcmX, fun m => (hlam₀Λ m).trans hcmX, hm0Λ.trans hdiscr,
    fun i => ⟨(hzrel i).1, fun m => ((hzrel i).2.1 m).trans hdiscr, (hzrel i).2.2⟩,
    fun l => ?_, ?_, ?_, hm0ne, hz0ne, h01, hxz⟩
  · have hwt : 0 ≤ fiveVarWeight a l := by fin_cases l <;> simp [fiveVarWeight]
    exact (hzΛ l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) hd0).trans hnorm_lo
  · exact hnorm_hi.trans (mul_le_mul_of_nonneg_left (by linarith) hd0)

-- Project 11 · P.M21353 · lines 101–286
/-- Combined denominator scale factor for `NumberFieldModelReductionProp`. (`w316249`) -/
def nfBridgeScaleFactor (c1 c2 c3 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (c2 a N d + c3 a N d + 1) * (4 * wittWeightedThreshold a N + 4)

/-- Elementary natural-number inequalities comparing `c1`, `c2`, `c3`, `J₀`, and `Q` against
`nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1)`. (`w807799`) -/
theorem nfBridgeScaleFactor_inequalities (c1 c2 c3 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    Q ≤ nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    (c2 a N d + c3 a N d) * (c1 a N d + 1) ≤ nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) ∧
    2 * (2 * wittWeightedThreshold a N + 1) * c1 a N d ≤
      nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) := by
  unfold nfBridgeScaleFactor
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (c2 a N d + c3 a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (c2 a N d + c3 a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * wittWeightedThreshold a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * wittWeightedThreshold a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

-- w218425
private theorem nfBridgeCutoff_dominance {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * wittPrimeCutoff a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * wittPrimeCutoff a N d := by
  unfold wittPrimeCutoff wittTotalWeightBound
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have hmax1 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (wittWeightedThreshold a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

/-- Real-valued height, weight-ratio, and prime-cutoff inequalities derived from `1 ≤ a`, `2 ≤ N`,
`1 ≤ d`, `1 ≤ X`, `nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) * X < h` and the bounds on `lx`, `lE`. (`w280588`) -/
theorem nfBridgeRealInequalities (c1 c2 c3 : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (c2 a N d : ℝ) * (1 + c1 a N d * X) + c3 a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧
      (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧
      (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * wittWeightedThreshold a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / wittPrimeCutoff a N d ≤
        (wittWeightedThreshold a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ wittPrimeCutoff a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX hh hlo hhi hlE
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := nfBridgeScaleFactor_inequalities c1 c2 c3 a N d J₀ Q
  obtain ⟨s1, s2⟩ := nfBridgeCutoff_dominance ha hN hd
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ nfBridgeScaleFactor c1 c2 c3 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hX0) hh
  have e1 := below _ u1
  have e2 := below _ u2
  have e3 := below _ u3
  have e4 := below _ u4
  have e5 := below _ u5
  have e6 := below _ u6
  push_cast at e1 e2 e3 e4 e5 e6
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * wittPrimeCutoff a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * wittPrimeCutoff a N d := by
    exact_mod_cast s2
  have ha10 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have hd10 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkpos : (0 : ℝ) < wittPrimeCutoff a N d := by
    have : 0 < wittPrimeCutoff a N d := by
      unfold wittPrimeCutoff wittTotalWeightBound; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (wittPrimeCutoff a N d : ℝ)
  set n : ℝ := (wittWeightedThreshold a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hcX0 : 0 ≤ c * X := mul_nonneg hc0 hX0
  have hhpos : 0 < h := by linarith
  have hmh : 0 < m * h := mul_pos (by linarith) hhpos
  have h10h : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) hhpos.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨hmh, ?_, by linarith, by linarith, div_nonneg (by linarith) hmh.le,
    div_mul_cancel₀ _ hmh.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ hmh]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hmh]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right ha10 hhpos.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right hd10 hhpos.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left e6.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have hinvk : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ hkpos hmh]
      linarith [mul_le_mul_of_nonneg_right key hkpos.le, mul_le_mul_of_nonneg_right r1 hhpos.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((c2 a N d : ℝ) + c3 a N d) * (1 + c * X) ≤
        ((c2 a N d : ℝ) + c3 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 hhpos.le]

/-- Explicit parameter family `(a, N, d) ↦ cBound a N d` for `NumberFieldModelReductionProp`
as a function of the integral-clearing constant family `cClearing`. (`w562881`) -/
def nfBridgeParam (cClearing : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  nfBridgeScaleFactor
    (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst) cClearing)
    (fieldModelGoodPrimeConst (gcdDegGoodPrimeConst resultantLogHouseConst) irredGoodPrimeConst)
    (modelGoodPrimeHeightConst resultantLogHouseConst)

/-- Proof of `NumberFieldModelReductionProp (nfBridgeParam integralClearingConst)`, reducing
large-height solutions of `ModelData` over a degree-`d` number field `F` to bounded five-variable
integral witnesses with good-prime preservation above `wittPrimeCutoff a N d`. (`w772490`) -/
theorem number_field_model_reduction :
    NumberFieldModelReductionProp (nfBridgeParam integralClearingConst) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  obtain ⟨hd1, hX1, hXD, hcases⟩ :=
    exists_fiveVar_integral_witness_or_height_bound a N d F hd G α β lam hD s t hst
  have hc1 := (nfBridgeScaleFactor_inequalities
    (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
      integralClearingConst)
    (fieldModelGoodPrimeConst (gcdDegGoodPrimeConst resultantLogHouseConst) irredGoodPrimeConst)
    (modelGoodPrimeHeightConst resultantLogHouseConst) a N d J₀ Q).2.2.2.1
  have hcR : (combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
      integralClearingConst a N d : ℝ) * modelHeightParam G α β lam <
      absoluteLogHeight t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans hlt
  rcases hcases with ht_le |
    ⟨G₀, α₁, β₁, lam₀, m0, z, hG₀, hD₀, hG₀Λ, hα₁Λ, hβ₁Λ, hlam₀Λ, hm0Λ, hzrel, hzΛ, hnorm_lo,
      hnorm_hi, hm0ne, hz0ne, h01, hxz⟩
  · linarith
  obtain ⟨E₃, hE3ne, hE3le, hE3p⟩ := exists_good_prime_fieldModelData a N d F hd G₀ α₁ β₁ lam₀ _
    (by positivity) hG₀ hD₀ h01 hG₀Λ hα₁Λ hβ₁Λ hlam₀Λ
  set c1 := combinedIntegralHeightConst (shiftScaleHeightConst resultantLogHouseConst)
    integralClearingConst
  have hΛ : 0 ≤ (c1 a N d : ℝ) * modelHeightParam G α β lam := by positivity
  have hz0L : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      absoluteLogHeight t + c1 a N d * modelHeightParam G α β lam := by
    simpa [fiveVarWeight] using hzΛ 0
  have hz2L : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      absoluteLogHeight t + c1 a N d * modelHeightParam G α β lam := by
    simpa [fiveVarWeight] using hzΛ 2
  obtain ⟨E, hEne, hEdvd, hEle, hEp⟩ := exists_good_prime_model_reduction a N d F hd G₀ m0 z E₃ _ _
    hΛ (by linarith) hE3ne hG₀ hG₀Λ hm0Λ hz0L hz2L hm0ne hz0ne h01 hxz
    fun q => (hzrel q).2.2
  obtain ⟨hJpos, hJ0, hQX, hQcX, hτ0, hτJ, hτ5, hτa5, hnorm5, hγ, hEJ⟩ :=
    nfBridgeRealInequalities c1
      (fieldModelGoodPrimeConst (gcdDegGoodPrimeConst resultantLogHouseConst) irredGoodPrimeConst)
      (modelGoodPrimeHeightConst resultantLogHouseConst) a N d J₀ Q hD.a1 hD.N2 hd1 _ _ _
      (integerLogHeight E) hX1 hlt hnorm_lo hnorm_hi (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * absoluteLogHeight t = J at *
  generalize (absoluteLogHeight t + c1 a N d * modelHeightParam G α β lam) / J = τ at *
  refine ⟨J, G₀, m0, z, τ, E, hJ0,
    (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans hQX, hτ0,
    fun l => ⟨?_, ?_⟩, fun i => ⟨(hzrel i).1, fun m => ?_, (hzrel i).2.2⟩,
    hnorm5, hγ, hEne, hEJ, fun p _ σ hpE hkp => ?_⟩
  · exact (hzΛ l).trans_eq (by linear_combination (-(fiveVarWeight a l)) * hτJ)
  · fin_cases l <;> simp [fiveVarWeight] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hzrel i).2.1 m) (Nat.cast_nonneg Q)).trans hQcX
  · obtain ⟨hform, h01p, hxzp, hz0p, hm0p, hrelp⟩ := hEp p σ hpE
    exact ⟨_, _, _, hform, hE3p p σ (fun h => hpE (h.trans hEdvd)) hkp, h01p, hxzp, hz0p, hm0p,
      hrelp⟩

end NumberFieldReduction

end MordellPlaneCurvesReading.Arith
