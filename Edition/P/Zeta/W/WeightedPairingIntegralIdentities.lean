/- Reading edition
Shows that cut-out signed tables over a measurable window are bounded and integrable, and
rewrites table pairings and linear terms as integrals against the logarithmic measure,
including a reversal identity and vanishing centered sums.
-/

module

public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.ZeroEstimates.L.LogMeasureLinearityAndCauchySchwarz
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts
public import P.ZeroEstimates.S.SplitProfileNormCalculations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedPairingDeterminantBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.IsSaturated2

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem mem_window_of_pos (hf : AdmissibleBandProfile p n ϖ f) {μ : ℝ} (h : 0 < f μ) :
    μ ∈ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
  by_contra hμ
  have := hf.hSupport28 μ hμ
  omega

theorem truncated_table_bounded_step (hf : AdmissibleBandProfile p n ϖ f) (g : Fin (m + 1) → ℝ → ℝ≥0) (hg : ∀ i, Measurable (g i))
    (B : ℝ≥0) (hB : ∀ i μ, 0 < f μ → g i μ ≤ B) :
    IsDecreasingTable n (fun i j μ => if j < f μ then g i μ else 0) := by
  intro i
  refine ⟨fun j => ?_, ⟨B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact Measurable.ite (hf.measurable MeasurableSet.of_discrete) (hg i) measurable_const
  · dsimp only
    split_ifs with h
    · exact hB i μ (by omega)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    dsimp only
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem decreasingTable_levelTable (hf : AdmissibleBandProfile p n ϖ f) : IsDecreasingTable n (totalDegreeCutoffMonomialTable r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold totalDegreeCutoffMonomialTable
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold totalDegreeCutoffMonomialTable
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold totalDegreeCutoffMonomialTable
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem triangular_profile_interlacing : isInterlaced p (totalDegreeCutoffMonomialTable r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold totalDegreeCutoffMonomialTable
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold totalDegreeCutoffMonomialTable
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem zero_is_admissible : IsDecreasingTable n (0 : ProfileFamily m) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

def reflectIndexPair (m : ℕ) (F : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 + x.2 < F then (m - (m - (x.1 + x.2)) - x.1, x.2 + x.1 - (m - (m - (x.1 + x.2)) - x.1)) else x

theorem centered_diagonal_sum_eq_zero (m n F : ℕ) (hF : F ≤ n) (c : ℕ → ℝ) :
    ∑ i : Fin (m + 1), ∑ j ∈ Finset.range n,
      (if (i : ℕ) + j < F then c ((i : ℕ) + j) * (((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) - 2 * ((i : ℕ) : ℝ)) else 0) = 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n,
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0)) (m + 1)]
  rw [← Finset.sum_product' (Finset.range (m + 1)) (Finset.range n) (fun i j =>
      (if i + j < F then c (i + j) * (((m - (m - (i + j)) : ℕ) : ℝ) - 2 * (i : ℝ)) else 0))]
  refine Finset.sum_involution (fun x _ => reflectIndexPair m F x) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [reflectIndexPair, if_pos h, e1]
      rw [Nat.cast_sub (by omega : i ≤ m - (m - (i + j)))]
      ring
    · simp only [reflectIndexPair, if_neg h, add_zero]
  · rintro ⟨i, j⟩ hx hjMem
    simp only [Finset.mem_product, Finset.mem_range] at hx
    by_cases h : i + j < F
    · simp only [reflectIndexPair, if_pos h]
      intro heq
      apply hjMem
      have hi : m - (m - (i + j)) - i = i := (Prod.mk.injEq _ _ _ _ ▸ heq).1
      simp only [if_pos h]
      have : ((m - (m - (i + j)) : ℕ) : ℝ) = 2 * (i : ℝ) := by
        have : m - (m - (i + j)) = 2 * i := by omega
        rw [this]; push_cast; ring
      rw [this, sub_self, mul_zero]
    · simp only [if_neg h] at hjMem
      exact absurd rfl hjMem
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    unfold reflectIndexPair
    split_ifs with h
    · simp only
      constructor <;> omega
    · exact hx
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold reflectIndexPair
    by_cases h : i + j < F
    · have e1 : m - (m - (i + j)) - i + (j + i - (m - (m - (i + j)) - i)) = i + j := by omega
      simp only [if_pos h, e1]
      ext <;> simp only <;> omega
    · simp only [if_neg h]

theorem measurableSet_admissibleWindow : MeasurableSet (admissibleWindow p) := ZeroEstimates.Cone.measurableSet_admissibleWindow

theorem integrable_cutOut_mul {a b : ℝ → ℝ≥0} (ha : Measurable a) (hb : Measurable b)
    (hA : ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p a μ ≤ B) (hB : ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p b μ ≤ B) :
    Integrable (fun μ => (ZeroEstimates.cut2 p a μ : ℝ) * (ZeroEstimates.cut2 p b μ : ℝ)) (logMeasure p) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hm : Measurable fun μ => ZeroEstimates.cut2 p a μ * ZeroEstimates.cut2 p b μ :=
    (show Measurable (ZeroEstimates.cut2 p a) from ha.indicator measurableSet_admissibleWindow).mul
      (show Measurable (ZeroEstimates.cut2 p b) from hb.indicator measurableSet_admissibleWindow)
  have := ZeroEstimates.Cone.ProjectiveApproximation.GeneralPosition2.integrable_of_bounded (p := p) hm ⟨A * B, fun μ => mul_le_mul' (hA μ) (hB μ)⟩
  simpa using this

theorem bounded_cut_out_in_weight {g : ℝ → ℝ≥0} (h : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p g μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, fun μ => ?_⟩
  unfold ZeroEstimates.cut2 Set.indicator
  split_ifs
  · exact hB μ
  · exact zero_le

theorem cutOut_toNNReal_bounded (hW : ZeroEstimates.StandardWindowConventions) : ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ ≤ B := by
  refine ⟨p, fun μ => ?_⟩
  unfold ZeroEstimates.cut2 Set.indicator
  split_ifs with h
  · have h' := ZeroEstimates.Cone.mem_window_bounds hW h
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [h'.1])]
    push_cast; exact h'.2.le
  · exact zero_le

theorem cutOut_entry_bounded {a : ProfileFamily m} (ha : IsDecreasingTable n a) (i : Fin (m + 1)) (j : ℕ) :
    ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p (a i j) μ ≤ B := by
  obtain ⟨B, hB⟩ := (ha i).2.1
  exact bounded_cut_out_in_weight ⟨B, fun μ => hB j μ⟩

theorem integrable_pairing_sum {a b : ProfileFamily m} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) :
    Integrable (fun μ => ∑ i, ∑ j ∈ Finset.range n, (ZeroEstimates.cut2 p (a i j) μ : ℝ) * (ZeroEstimates.cut2 p (b i j) μ : ℝ))
      (logMeasure p) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_cutOut_mul ((ha i).1 j) ((hb i).1 j) (cutOut_entry_bounded ha i j) (cutOut_entry_bounded hb i j)

theorem pairing_eq_integral {a b : ProfileFamily m} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) :
    tableGram p n a b =
      ∫ μ, ∑ i, ∑ j ∈ Finset.range n, (ZeroEstimates.cut2 p (a i j) μ : ℝ) * (ZeroEstimates.cut2 p (b i j) μ : ℝ) ∂logMeasure p := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_cutOut_mul ((ha i).1 j) ((hb i).1 j) (cutOut_entry_bounded ha i j) (cutOut_entry_bounded hb i j)]
  unfold tableGram ZeroEstimates.Cone.blockMinGram
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrable_cutOut_mul ((ha i).1 j) ((hb i).1 j) (cutOut_entry_bounded ha i j) (cutOut_entry_bounded hb i j)]
  rfl

theorem linear_term_eq_integral (hW : ZeroEstimates.StandardWindowConventions) {a : ProfileFamily m} (ha : IsDecreasingTable n a) :
    rhoWeightedEnergy p n a = ∫ μ, 2 * ∑ i, ZetaTheory.ProjectiveLineShells.rho2 m i * ∑ j ∈ Finset.range n,
      (ZeroEstimates.cut2 p (a i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ) ∂logMeasure p := by
  have hI : ∀ i j, Integrable (fun μ => (ZeroEstimates.cut2 p (a i j) μ : ℝ) *
      (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) := fun i j =>
    integrable_cutOut_mul ((ha i).1 j) measurable_id.real_toNNReal (cutOut_entry_bounded ha i j) (cutOut_toNNReal_bounded hW)
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => hI i j).const_mul _]
  unfold rhoWeightedEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hI i j]
  rfl

theorem reversed_pairing_eq_rev (a b : ProfileFamily m) : tableGramRev p n a b = tableGram p n (a ∘ Fin.rev) b := by
  unfold tableGramRev tableGram
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Function.comp, Fin.rev_rev]

theorem integral_linear_combination_eq {A B C D E : ℝ → ℝ} (hA : Integrable A (logMeasure p)) (hB : Integrable B (logMeasure p))
    (hC : Integrable C (logMeasure p)) (hD : Integrable D (logMeasure p)) (hE : Integrable E (logMeasure p)) (c : ℝ)
    (h : ∀ x, A x + A x + B x + C x - D x - c * E x = 0) :
    (∫ x, A x ∂logMeasure p) + (∫ x, A x ∂logMeasure p) + (∫ x, B x ∂logMeasure p) + (∫ x, C x ∂logMeasure p)
      - (∫ x, D x ∂logMeasure p) = c * ∫ x, E x ∂logMeasure p := by
  have h0 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂logMeasure p = 0 := by
    simp only [h, integral_zero]
  have e1 : ∫ x, (A x + A x + B x + C x - D x - c * E x) ∂logMeasure p =
      (∫ x, (A x + A x + B x + C x - D x) ∂logMeasure p) - ∫ x, c * E x ∂logMeasure p :=
    integral_sub (((hA.add hA).add hB).add hC |>.sub hD) (hE.const_mul c)
  have e2 : ∫ x, (A x + A x + B x + C x - D x) ∂logMeasure p =
      (∫ x, (A x + A x + B x + C x) ∂logMeasure p) - ∫ x, D x ∂logMeasure p :=
    integral_sub (((hA.add hA).add hB).add hC) hD
  have hIntegralSplitC : ∫ x, (A x + A x + B x + C x) ∂logMeasure p = (∫ x, (A x + A x + B x) ∂logMeasure p) + ∫ x, C x ∂logMeasure p :=
    integral_add ((hA.add hA).add hB) hC
  have hIntegralSplitB : ∫ x, (A x + A x + B x) ∂logMeasure p = (∫ x, (A x + A x) ∂logMeasure p) + ∫ x, B x ∂logMeasure p :=
    integral_add (hA.add hA) hB
  have hIntegralSplitA : ∫ x, (A x + A x) ∂logMeasure p = (∫ x, A x ∂logMeasure p) + ∫ x, A x ∂logMeasure p := integral_add hA hA
  have hIntegralConstMul : ∫ x, c * E x ∂logMeasure p = c * ∫ x, E x ∂logMeasure p := integral_const_mul c _
  linarith

theorem weighted_pairing_zero_left (b : ProfileFamily m) : tableGramRev p n (0 : ProfileFamily m) b = 0 := by
  simp [tableGramRev, tableGram, ZeroEstimates.Cone.blockMinGram, logInner, ZeroEstimates.cut2]

theorem integrable_linear_term (hW : ZeroEstimates.StandardWindowConventions) {a : ProfileFamily m} (ha : IsDecreasingTable n a) :
    Integrable (fun μ => 2 * ∑ i, ZetaTheory.ProjectiveLineShells.rho2 m i * ∑ j ∈ Finset.range n,
      (ZeroEstimates.cut2 p (a i j) μ : ℝ) * (ZeroEstimates.cut2 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (logMeasure p) :=
  (integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    integrable_cutOut_mul ((ha i).1 j) measurable_id.real_toNNReal (cutOut_entry_bounded ha i j) (cutOut_toNNReal_bounded hW)).const_mul _).const_mul 2

end ZetaTheory.WeightedPairingDeterminantBound
