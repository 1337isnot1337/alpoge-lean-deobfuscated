/- Reading edition
Bounds the expected reduction defect under independent sampling by resampling each
coordinate and controlling the probability that its class is fixed by the remaining slope
map.
-/

module
public import P.ZeroEstimates.I.IdentityScoreAndLimitSlopeFixedPoints

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.WeightSum
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

def imageSupport (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def reductionDefect (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (limitDensity (imageSupport x) (push w x) : ℝ) ^ 2 - (max (identityScore (imageSupport x) (push w x)) 0) ^ 2

def slopeMapWithoutIndex (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  limitSlopeMap Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def IsStableUnder2 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => slopeMapWithoutIndex w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    slopeMapWithoutIndex w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem reductionDefect_nonneg (x : ι → OnePoint (ZMod p)) : 0 ≤ reductionDefect w x := by
  unfold reductionDefect
  have h1 := identityScore_posPart_le_limitDensity (imageSupport x) (push w x)
  have h0 : (0 : ℝ) ≤ max (identityScore (imageSupport x) (push w x)) 0 := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 h0)]

theorem slopeMapWithoutIndex_update (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    slopeMapWithoutIndex w (Function.update x i v) i = slopeMapWithoutIndex w x i := by
  unfold slopeMapWithoutIndex
  congr 1
  funext u
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj]

theorem sum_push_filter_eq (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ imageSupport x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by
  simp only [push, NNReal.coe_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : x i ∈ imageSupport x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  by_cases hP : P (x i)
  · rw [Finset.sum_eq_single (x i)]
    · simp [hP]
    · intro v _ hWitness
      simp [Ne.symm hWitness]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hx, hP⟩) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun v hWitness => ?_
    have hv' := (Finset.mem_filter.1 hWitness).2
    have : x i ≠ v := fun h => hP (h ▸ hv')
    simp [this]

theorem sum_push_eq_sum_weight (x : ι → OnePoint (ZMod p)) : ∑ v ∈ imageSupport x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by
  have h := sum_push_filter_eq w x fun _ => True
  simpa using h

theorem push_indicator_image_eq (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ imageSupport x then push w x v else 0) = push w x := by
  funext v
  by_cases hWitness : v ∈ imageSupport x
  · simp [hWitness]
  · rw [if_neg hWitness]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i ≠ v := fun h => hWitness (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp [this]

theorem sum_abs_push_sub_erase_eq (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := by
  have hd : ∀ v, (push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ) =
      if x i = v then (w i : ℝ) else 0 := by
    intro v
    simp only [push, NNReal.coe_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · by_cases h : x i = v <;> simp [h]
    · intro j _ hj
      by_cases h : x j = v <;> simp [h, hj]
    · simp
  simp_rw [hd]
  have ha : ∀ v, |(if x i = v then (w i : ℝ) else 0)| = if x i = v then (w i : ℝ) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [ha]
  simp

theorem reductionDefect_le_fixed_event_sum {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (hPos22 : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    reductionDefect w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if IsStableUnder2 w x i then 1 else 0) := by
  have hLimitDensityNonneg : (0 : ℝ) ≤ limitDensity (imageSupport x) (push w x) := NNReal.coe_nonneg _
  have hCardDivPNonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / p := by positivity
  have hmax := identityScore_posPart_le_limitDensity (imageSupport x) (push w x)
  have hWeightSumNonneg3 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) * (if IsStableUnder2 w x i then 1 else 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have hWeightedIndicatorNonneg : 0 ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if IsStableUnder2 w x i then 1 else 0) := by positivity
  have hLeLimitDensitySq : reductionDefect w x ≤ (limitDensity (imageSupport x) (push w x) : ℝ) ^ 2 := by
    unfold reductionDefect
    nlinarith [sq_nonneg (max (identityScore (imageSupport x) (push w x)) 0)]
  by_cases hA : (limitDensity (imageSupport x) (push w x) : ℝ) ≤ max a ((Fintype.card ι : ℝ) / p) ∨
      (limitDensity (imageSupport x) (push w x) : ℝ) ≤ identityScore (imageSupport x) (push w x)
  · rcases hA with hA | hA
    · have hsq : (limitDensity (imageSupport x) (push w x) : ℝ) ^ 2 ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 := by
        rcases le_total a ((Fintype.card ι : ℝ) / p) with h | h
        · rw [max_eq_right h] at hA
          nlinarith [mul_le_mul hA hA hLimitDensityNonneg hCardDivPNonneg, sq_nonneg a]
        · rw [max_eq_left h] at hA
          nlinarith [mul_le_mul hA hA hLimitDensityNonneg (le_trans hLimitDensityNonneg hA), sq_nonneg ((Fintype.card ι : ℝ) / p)]
      linarith
    · have h0 : reductionDefect w x = 0 := by
        unfold reductionDefect
        have : max (identityScore (imageSupport x) (push w x)) 0 = limitDensity (imageSupport x) (push w x) :=
          le_antisymm hmax (le_max_of_le_left hA)
        rw [this]
        ring
      rw [h0]
      nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]
  push_neg at hA
  obtain ⟨hA1, hA2⟩ := hA
  set N := imageSupport x with hN
  set ω := push w x with hω
  have hSumPushEqSumWeights : ∑ v ∈ N, (ω v : ℝ) = ∑ i, (w i : ℝ) := sum_push_eq_sum_weight w x
  have hCardNLeCardIota : (N.card : ℝ) ≤ Fintype.card ι := by
    have : N.card ≤ Fintype.card ι := (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
  have hLimitDensityLeSumWeights : (limitDensity N ω : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := limitDensity_le_sum N ω
    rw [← hSumPushEqSumWeights]
    exact_mod_cast h
  have hAPos : 0 < a := by
    by_contra h
    push_neg at h
    have hw0 : ∑ i, (w i : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (ha i).trans h
    have : (Fintype.card ι : ℝ) / p < limitDensity N ω := lt_of_le_of_lt (le_max_right _ _) hA1
    linarith
  have hfix := card_fixedPoints_le_of_density_gt N ω (by rw [hSumPushEqSumWeights]; exact hPos22) hAPos (by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hA1) (max_lt ?_ hA2)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hA1)
    exact div_le_div_of_nonneg_right hCardNLeCardIota (Nat.cast_nonneg _))
  have hSumWeightsLe : ∑ i, (w i : ℝ) ≤ Fintype.card ι * a := by
    calc ∑ i, (w i : ℝ) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => ha i
      _ = Fintype.card ι * a := by simp [Finset.sum_const, Finset.card_univ]
  have hFixedPointCardLe : ((Finset.univ.filter fun v => limitSlopeMap N ω v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 := by
    refine hfix.trans ?_
    have : (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * a) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), hSumPushEqSumWeights]
      calc (∑ i, (w i : ℝ)) * N.card ≤ (Fintype.card ι * a) * Fintype.card ι :=
            mul_le_mul hSumWeightsLe hCardNLeCardIota (Nat.cast_nonneg _) (by positivity)
        _ = (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * a) := by ring
    linarith
  have hWeightMaxPos : (0 : ℝ) < limitDensity N ω := lt_of_lt_of_le hAPos (le_max_left _ _) |>.trans hA1
  have hLimitDensityPos : 0 < limitDensity N ω := by exact_mod_cast hWeightMaxPos
  have hU := density_slope_extend_by_zero N ω
  rw [hN, hω, push_indicator_image_eq w x, ← hN, ← hω] at hU
  obtain ⟨upperWitness, hUp⟩ := hU
  have hUpperDelta := hUp hLimitDensityPos
  have hoff : ∀ i, slopeMapWithoutIndex w x i = limitSlopeMap N ω := by
    intro i
    have hsum := sum_abs_push_sub_erase_eq w x i
    have hlip := limitDensity_lipschitz Finset.univ ω (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)
    rw [hsum, upperWitness] at hlip
    have hwa : (w i : ℝ) < limitDensity N ω := lt_of_le_of_lt (ha i) (lt_of_le_of_lt (le_max_left _ _) hA1)
    have hOmittedDensityPos : (0 : ℝ) < limitDensity Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      have := (abs_le.1 hlip).2
      linarith
    by_contra hNonzero
    have hne' : limitSlopeMap Finset.univ ω ≠ limitSlopeMap Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      rw [hUpperDelta]
      exact fun h => hNonzero h.symm
    rcases limitDensity_of_slope_ne Finset.univ ω _ hne' with h | h
    · rw [upperWitness] at h
      have h2 : (0 : ℝ≥0) < min (limitDensity N ω)
          (limitDensity Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)) :=
        lt_min hLimitDensityPos (by exact_mod_cast hOmittedDensityPos)
      rw [h] at h2
      exact lt_irrefl _ h2
    · rw [hsum, upperWitness] at h
      linarith
  have hSlopeEstimate := total_weight_le_twice_fixed_weight N ω hLimitDensityPos
  rw [hSumPushEqSumWeights, hN, hω, sum_push_filter_eq w x (fun v => limitSlopeMap (imageSupport x) (push w x) v = v), ← hN, ← hω] at hSlopeEstimate
  have hSumLe33 : ∑ i, (if limitSlopeMap N ω (x i) = x i then (w i : ℝ) else 0) ≤
      ∑ i, (w i : ℝ) * (if IsStableUnder2 w x i then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : limitSlopeMap N ω (x i) = x i
    · have hb : IsStableUnder2 w x i := ⟨by rw [hoff i]; exact hFixedPointCardLe, by rw [hoff i]; exact h⟩
      simp [h, hb]
    · rw [if_neg h]
      exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h2 : ∑ i, (w i : ℝ) ≤ 2 * ∑ i, (w i : ℝ) * (if IsStableUnder2 w x i then 1 else 0) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hWeightSumNonneg3
  calc reductionDefect w x ≤ (limitDensity N ω : ℝ) ^ 2 := hLeLimitDensitySq
    _ ≤ (∑ i, (w i : ℝ)) ^ 2 := pow_le_pow_left₀ hLimitDensityNonneg hLimitDensityLeSumWeights 2
    _ ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if IsStableUnder2 w x i then 1 else 0) := by nlinarith [h3]
    _ ≤ _ := by nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem prod_update_eq_mul_prod_erase4 (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fact p.Prime] in
theorem weighted_sum_update_eq (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
  let e : (∀ j, T j) × T i ≃ (∀ j, T j) × T i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hP : ∀ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = (π i (t i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
    intro t
    have h := prod_update_eq_mul_prod_erase4 π i t (t i)
    rwa [Function.update_eq_self] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨t, s⟩ := q
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [prod_update_eq_mul_prod_erase4 π i t s, hP t]
  ring

omit [Fact p.Prime] in
theorem sum_product_weights_eq_one (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun j (s : T j) => (π j s : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast hπ i

theorem fixed_event_probability_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if IsStableUnder2 w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
  have hRhoNonneg : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun t _ => by split_ifs <;> simp) (hρ i OnePoint.infty)
  have hπi : ∑ s, (π i s : ℝ) = 1 := by exact_mod_cast hπ i
  set G : (∀ j, T j) → ℝ := fun t => if IsStableUnder2 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hinner : ∀ t : ∀ j, T j, ∑ s, (π i s : ℝ) * G (Function.update t i s) ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
    intro t
    set x : ι → OnePoint (ZMod p) := fun j => cls j (t j) with hx
    have hClsUpdateEq : ∀ s, (fun j => cls j (Function.update t i s j)) = Function.update x i (cls i s) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hx]
    have hGUpdateEq : ∀ s, G (Function.update t i s) =
        if ((Finset.univ.filter fun v => slopeMapWithoutIndex w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
          slopeMapWithoutIndex w x i (cls i s) = cls i s then 1 else 0 := by
      intro s
      simp only [hG, hClsUpdateEq s, IsStableUnder2, slopeMapWithoutIndex_update, Function.update_self]
    simp_rw [hGUpdateEq]
    by_cases hC : ((Finset.univ.filter fun v => slopeMapWithoutIndex w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1
    · have h1 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => slopeMapWithoutIndex w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ slopeMapWithoutIndex w x i (cls i s) = cls i s then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v => slopeMapWithoutIndex w x i v = v), if cls i s = v then (π i s : ℝ) else 0 := by
        intro s
        rw [Finset.sum_ite_eq]
        simp [hC]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ v ∈ Finset.univ.filter (fun v => slopeMapWithoutIndex w x i v = v), ∑ s, (if cls i s = v then (π i s : ℝ) else 0)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => slopeMapWithoutIndex w x i v = v), ρ := Finset.sum_le_sum fun v _ => hρ i v
        _ = ((Finset.univ.filter fun v => slopeMapWithoutIndex w x i v = v).card : ℝ) * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) * ρ := mul_le_mul_of_nonneg_right hC hRhoNonneg
        _ = _ := by ring
    · have h0 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => slopeMapWithoutIndex w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ slopeMapWithoutIndex w x i (cls i s) = cls i s then 1 else 0) = 0 := by
        intro s
        simp [hC]
      simp_rw [h0]
      simp only [Finset.sum_const_zero]
      positivity
  calc ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * G t
      = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hπi]
        ring
    _ = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) :=
        (weighted_sum_update_eq π i G).symm
    _ = ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * ∑ s, (π i s : ℝ) * G (Function.update t i s) := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hinner t) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ = ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
        rw [← Finset.sum_mul, sum_product_weights_eq_one π hπ, one_mul]

theorem expected_reductionDefect_le (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (hPos22 : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * reductionDefect w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := by
  set A : ℝ := a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 with hA
  set Ω : ℝ := ∑ i, (w i : ℝ) with hOmegaDef
  set P : (∀ j, T j) → ℝ := fun t => ∏ j, (π j (t j) : ℝ) with hP
  set G : ι → (∀ j, T j) → ℝ := fun i t => if IsStableUnder2 w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _
  have hWeightSumNonneg3 : 0 ≤ Ω := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hSumPEqOne : ∑ t, P t = 1 := sum_product_weights_eq_one π hπ
  have hSumLe33 : ∀ i, ∑ t, P t * G i t ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := fun i => fixed_event_probability_le w cls π hπ hρ i
  have hPointwiseWeightedBound : ∀ t, reductionDefect w (fun j => cls j (t j)) ≤ A + 2 * Ω * ∑ i, (w i : ℝ) * G i t :=
    fun t => reductionDefect_le_fixed_event_sum w ha hPos22 _
  have e1 : ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) = 2 * Ω * ∑ i, (w i : ℝ) * ∑ t, P t * G i t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have e2 : ∑ i, (w i : ℝ) * ∑ t, P t * G i t ≤ ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hSumLe33 i) (NNReal.coe_nonneg _)
  have hWeightedSumEq : ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) =
      Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) := by
    rw [← Finset.sum_mul]
  calc ∑ t, P t * reductionDefect w (fun j => cls j (t j))
      ≤ ∑ t, P t * (A + 2 * Ω * ∑ i, (w i : ℝ) * G i t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hPointwiseWeightedBound t) (hP0 t)
    _ = ∑ t, (A * P t + P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = A * ∑ t, P t + ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A * 1 + 2 * Ω * (Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1))) := by
        rw [hSumPEqOne, e1, ← hWeightedSumEq]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * Ω)
        linarith
    _ = A + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * Ω ^ 2 := by ring

end ZeroEstimates.WeightSum
