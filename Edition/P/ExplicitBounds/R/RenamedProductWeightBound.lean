/- Reading edition
Bounds renamed factors embedBase (P a) in weightAtMost for stageSlotWeight using
tupleCoordWeight and tupleGamma discretization, then relaxes an auxiliary factor R
from indicatorWeight2 to bound their product strictly below stageWeightThreshold.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable [DiscreteGridParameters]

section arith

private theorem two_le_size (k : ℕ) : 2 ≤ DiscreteGridParameters.sz k := by have := DiscreteGridParameters.cubic_le_sz k; omega

private theorem thirty_six_mul_cube_le_size (k : ℕ) : 36 * k ^ 3 ≤ DiscreteGridParameters.sz k := by have := DiscreteGridParameters.cubic_le_sz k; omega

private theorem size_cast_pos (k : ℕ) : (0 : ℝ) < DiscreteGridParameters.sz k := by
  have := two_le_size k
  exact_mod_cast (show 0 < DiscreteGridParameters.sz k by omega)

private theorem three_mul_div_size_le_errorScale {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / DiscreteGridParameters.sz k ≤ PrimeDefectBounds.errorScale
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ DiscreteGridParameters.sz k := by exact_mod_cast thirty_six_mul_cube_le_size k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hSizeCastPos := size_cast_pos k
  have hTwelveKSqPos : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [PrimeDefectBounds.errorScale, div_le_div_iff₀ hSizeCastPos hTwelveKSqPos]
  nlinarith

private theorem baseMargin_pos_of_k_pos {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < PrimeDefectBounds.baseMargin k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < PrimeDefectBounds.degreeFactor k := by unfold PrimeDefectBounds.degreeFactor; positivity
  have he : 0 < PrimeDefectBounds.errorScale k := by unfold PrimeDefectBounds.errorScale; positivity
  have hc : 0 < PrimeDefectBounds.stageScale k s 1 := by
    unfold PrimeDefectBounds.stageScale
    rw [if_neg one_ne_zero]
    positivity
  unfold PrimeDefectBounds.baseMargin
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem tupleCoordWeight_le_one (x : ParameterTuple ι φ s k) (l : ι) : (tupleCoordWeight x l : ℝ) ≤ 1 :=
    by
  have h2 := two_le_size k
  have hx : (x.1 l : ℕ) < DiscreteGridParameters.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ DiscreteGridParameters.sz k := max_le h2 hx.le
  simp only [tupleCoordWeight, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (size_cast_pos k)]
  exact_mod_cast hle

private theorem prime_defect_weight_le_one (x : ParameterTuple ι φ s k) (l : PrimeDefectBounds.DefectCoordSlot ι κ φ s) :
    (primeDefectWeight x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact tupleCoordWeight_le_one x l
  · simp [primeDefectWeight]
  · simp [primeDefectWeight]
  · exact tupleCoordWeight_le_one x l
  · simp [primeDefectWeight]

private theorem stageSlotWeight_inl (x : ParameterTuple ι φ s k) (i : Fin s) (l : ι) : (stageSlotWeight κ x i
    (.inl l) : ℝ) = tupleCoordWeight x l := by
  have hT : (Sum.inl l : PrimeDefectBounds.DefectCoordSlot ι κ φ s) ∈ PrimeDefectBounds.stageSlots κ i :=
      by simp [PrimeDefectBounds.stageSlots]
  simp only [stageSlotWeight, hT, ↓reduceIte]
  rfl

private theorem stageSlotWeight_le_indicator (x : ParameterTuple ι φ s k) (i : Fin s) (l : PrimeDefectBounds.DefectCoordSlot ι κ φ s) :
    (stageSlotWeight κ x i l : ℝ) ≤ indicatorWeight2 (PrimeDefectBounds.stageSlots κ i) l := by
  by_cases h : l ∈ PrimeDefectBounds.stageSlots κ i
  · simp only [stageSlotWeight, indicatorWeight2, h, ↓reduceIte]
    exact prime_defect_weight_le_one x l
  · simp [stageSlotWeight, indicatorWeight2, h]

private theorem index_weight_add_const {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : WittMultiIndex dep) :
    indexWeight p (fun l => τ l + c) b = indexWeight p τ b + c * indexWeight p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    rw [multiIndexWeight_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]; ring
  | single v e =>
    simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem coordinateInclusion_injective : Function.Injective (PrimeDefectBounds.baseCoord (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : CoordIndex (PrimeDefectBounds.defectDepth ι κ φ n s) => u.1) h
  simp only [PrimeDefectBounds.baseCoord, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem indexWeight_mapDomain_inclusion (ω : PrimeDefectBounds.DefectCoordSlot ι κ φ s → ℝ) (b : WittMultiIndex (fun _ : ι => n)) :
    indexWeight p ω (Finsupp.mapDomain (PrimeDefectBounds.baseCoord (κ := κ) (φ := φ) (s := s) n) b) = indexWeight p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [Finsupp.mapDomain_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [indexWeight, Finsupp.weight_single]
    rfl

private theorem rename_mem_weightAtMost {ω : PrimeDefectBounds.DefectCoordSlot ι κ φ s → ℝ} {γ : ℝ} {P :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (fun _ : ι => n)}
    (h : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun l => ω (.inl l)) γ) :
    PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n P ∈ weightAtMost p (PrimeDefectBounds.defectDepth ι κ φ n s)
        (PrimeCoordinates.PrimeFieldClosure p) ω γ := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  change a ∈ (rename (PrimeDefectBounds.baseCoord (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective coordinateInclusion_injective] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [indexWeight_mapDomain_inclusion]
  exact mem_weightAtMost_iff.1 h b hb

private theorem prod_mem_weight_at_most {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → CoordPolynomial K dep), (∀ a, Q a ∈ weightAtMost p dep K ω γ) → ∏ a, Q a ∈ weightAtMost p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_weightAtMost (h 0) (prod_mem_weight_at_most m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem renamed_product_weight_bound : stageProductWeightBound := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N hTupleApprox hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hGammaApprox⟩ := hTupleApprox
  have hTupleGammaNonneg : 0 ≤ tupleGamma x i := by unfold tupleGamma; positivity
  have hThreeKDivSizeLe := three_mul_div_size_le_errorScale hk
  have he : 0 ≤ PrimeDefectBounds.errorScale k := by unfold PrimeDefectBounds.errorScale; positivity
  have hfac : ∀ a, PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weightAtMost p (PrimeDefectBounds.defectDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (fun l =>
          (stageSlotWeight κ x i l : ℝ))
              (tupleGamma x i) := by
    intro a
    apply rename_mem_weightAtMost
    refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h1 : indexWeight p 1 b ≤ k := mem_weightAtMost_iff.1 (hP a).1 b hb
    have h2 : indexWeight p τ b ≤ γ i := mem_weightAtMost_iff.1 (hP a).2 b hb
    have hc : 0 ≤ PrimeDefectBounds.errorScale k / k + 3 / DiscreteGridParameters.sz k :=
        by unfold PrimeDefectBounds.errorScale; positivity
    have h3 : (PrimeDefectBounds.errorScale k / k + 3 / DiscreteGridParameters.sz k) * indexWeight p 1 b ≤ (PrimeDefectBounds.errorScale k / k +
        3 / DiscreteGridParameters.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have hErrorScaleDivMul : PrimeDefectBounds.errorScale k / k * k = PrimeDefectBounds.errorScale k := by field_simp
    have hDivSizeMulEq : 3 / (DiscreteGridParameters.sz k : ℝ) * k = 3 * k / DiscreteGridParameters.sz k := by ring
    have h4 : (PrimeDefectBounds.errorScale k / k + 3 / DiscreteGridParameters.sz k) * k = PrimeDefectBounds.errorScale k + 3 * k /
        DiscreteGridParameters.sz k := by rw [add_mul, hErrorScaleDivMul, hDivSizeMulEq]
    have h5 := hGammaApprox i
    have key : indexWeight p
        (fun l => τ l + (PrimeDefectBounds.errorScale k / k + 3 / DiscreteGridParameters.sz k)) b ≤ tupleGamma x i := by
      rw [index_weight_add_const]
      linarith
    refine (indexWeight_mono (fun l => ?_) b).trans key
    show (stageSlotWeight κ x i (.inl l) : ℝ) ≤ _
    rw [stageSlotWeight_inl]
    linarith [(hfτ l).2]
  have hProdRenamedMem := prod_mem_weight_at_most m
      (fun a => PrimeDefectBounds.embedBase (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := WeightBounds.relax_weight_bound (stageSlotWeight_le_indicator (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_weightAtMost hProdRenamedMem hR'
  have hθ := baseMargin_pos_of_k_pos s hk
  have hNPos : 0 < N := lt_of_lt_of_le (size_cast_pos k) hN
  have hMulGammaLe := mul_le_mul_of_nonneg_right hm hTupleGammaNonneg
  have hBaseMarginMulNPos := mul_pos hθ hNPos
  refine mem_weight_lt_iff.2 fun a ha => ?_
  have hd := mem_weightAtMost_iff.1 hmul a ha
  unfold PrimeDefectBounds.stageWeightThreshold
  nlinarith

end ArithBounds.DiscreteRules
