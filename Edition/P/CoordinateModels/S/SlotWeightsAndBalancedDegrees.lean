/- Reading edition
Studies real-valued slot weights on multi-indices, defining balanced and degree-two weight
predicates and same-weight height orderings, proving additivity, positivity bounds and
closure properties used for graded estimates.
-/

module
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditionsPart2
public import P.CoordinateModels.G.GradedFamiliesAndWeightedBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem prime_cast_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem one_lt_prime_cast2 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem weight_eq_sum_fintype (w : CoordIndex dep → ℝ) (s : WittMultiIndex dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • w i) fun _ => zero_smul ℕ _]
  exact Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem scaledWeight_add (ω : ι → ℝ) (s s' : WittMultiIndex dep) : dualIndexWeight p ω (s + s') = dualIndexWeight p ω s + dualIndexWeight p ω s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem affineHeight_add (s s' : WittMultiIndex dep) : affineHeight2 p (s + s') = affineHeight2 p s + affineHeight2 p s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem scaledWeight_single (ω : ι → ℝ) (β : CoordIndex dep) (e : ℕ) :
    dualIndexWeight p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  rw [dualIndexWeight, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] [Fintype ι] in
theorem indicatorWeight_singleton (l l' : ι) : indicatorWeight2 {l} l' = if l' = l then 1 else 0 := by
  unfold indicatorWeight2; by_cases h : l' = l <;> simp [h]

omit [Fact p.Prime] [Fintype ι] in
theorem indicatorWeight_nonneg (l l' : ι) : 0 ≤ indicatorWeight2 {l} l' := by
  unfold indicatorWeight2; split_ifs <;> norm_num

theorem inv_pow_le_scaledWeight_of_ne {s : WittMultiIndex dep} {β : CoordIndex dep} (h : s β ≠ 0) :
    1 / (p : ℝ) ^ β.1.2 ≤ dualIndexWeight p (indicatorWeight2 {β.1.1}) s := by
  have hp := prime_cast_pos (p := p)
  have hs : (1 : ℝ) ≤ s β := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  calc 1 / (p : ℝ) ^ β.1.2 ≤ s β * (indicatorWeight2 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) := by
        rw [indicatorWeight_singleton, if_pos rfl]; exact le_mul_of_one_le_left (by positivity) hs
    _ ≤ dualIndexWeight p (indicatorWeight2 {β.1.1}) s := by
        rw [dualIndexWeight, weight_eq_sum_fintype]
        exact Finset.single_le_sum
          (f := fun γ : CoordIndex dep => (s γ : ℝ) * (indicatorWeight2 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (indicatorWeight_nonneg _ _) (by positivity)))
          (Finset.mem_univ β)

variable (p) in
def HasUniformWeights (u : ι → ℕ) (s : WittMultiIndex dep) : Prop :=
  ∀ l, dualIndexWeight p (indicatorWeight2 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def BalancedDegTwo (u : ι → ℕ) (s : WittMultiIndex dep) : Prop := HasUniformWeights p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem balanced_additive : IsAdditiveRelation (HasUniformWeights p (dep := dep)) :=
  ⟨fun l => by rw [dualIndexWeight, map_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_div],
    fun u u' s s' h h' l => by
      rw [scaledWeight_add, h l, h' l, Pi.add_apply, Nat.cast_add, add_mul, add_div]⟩

omit [Fintype ι] in
theorem HasUniformWeights.one_le_degree {u : ι → ℕ} {s : WittMultiIndex dep} (h : HasUniformWeights p u s) (hu : u ≠ 0) :
    1 ≤ s.degree := by
  have hp := prime_cast_pos (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := h l
  rw [show s = 0 by simpa [Finsupp.degree_eq_zero_iff] using h0, dualIndexWeight, map_zero] at h1
  have hul : (0 : ℝ) < u l := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith [show (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l by positivity]

omit [Fintype ι] in
theorem balanced_add_degTwo (u u' : ι → ℕ) (s s' : WittMultiIndex dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : HasUniformWeights p u s)
    (h' : HasUniformWeights p u' s') : BalancedDegTwo p (u + u') (s + s') := by
  have h1 := h.one_le_degree hu
  have h2 := h'.one_le_degree hu'
  exact ⟨balanced_additive.add _ _ _ _ h h', by rw [map_add]; omega⟩

omit [Fintype ι] in
theorem balanced_single_pow (β : CoordIndex dep) {k : ℕ} (hk : k ≤ β.1.2) :
    HasUniformWeights p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := prime_cast_pos (p := p)
  intro l
  rw [scaledWeight_single, indicatorWeight_singleton]
  by_cases hl : β.1.1 = l
  · subst hl
    rw [if_pos rfl, Pi.single_eq_same]
    push_cast
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_succ, ← pow_add,
      ← pow_add]
    have := β.2
    congr 1; omega
  · simp [hl, Pi.single_apply, Ne.symm hl]

variable (p) in
def SameWeightHeightLe (a s : WittMultiIndex dep) : Prop :=
  (∀ l, dualIndexWeight p (indicatorWeight2 {l}) s = dualIndexWeight p (indicatorWeight2 {l}) a) ∧ affineHeight2 p a ≤ affineHeight2 p s

variable (p) in
def SameWeightHeightLt (a s : WittMultiIndex dep) : Prop :=
  (∀ l, dualIndexWeight p (indicatorWeight2 {l}) s = dualIndexWeight p (indicatorWeight2 {l}) a) ∧ affineHeight2 p a < affineHeight2 p s

omit [Fact p.Prime] [Fintype ι] in
theorem sameWeightHeightLe_additive : IsAdditiveRelation (SameWeightHeightLe p (dep := dep)) :=
  ⟨⟨fun _ => rfl, le_rfl⟩, fun a b s s' h h' =>
    ⟨fun l => by simp only [scaledWeight_add, h.1 l, h'.1 l],
      by simpa only [affineHeight_add] using add_le_add h.2 h'.2⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem heightLt_add_heightLe (a b s s' : WittMultiIndex dep) (h : SameWeightHeightLt p a s) (h' : SameWeightHeightLe p b s') : SameWeightHeightLt p (a + b) (s + s') :=
  ⟨fun l => by simp only [scaledWeight_add, h.1 l, h'.1 l],
    by simpa only [affineHeight_add] using add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem BalancedDegTwo.to_heightLt_single {β : CoordIndex dep} {s : WittMultiIndex dep}
    (h : BalancedDegTwo p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    SameWeightHeightLt p (Finsupp.single β 1) s := by
  have hp := prime_cast_pos (p := p)
  have hSingletonWeightEq : ∀ l, dualIndexWeight p (indicatorWeight2 {l}) s = dualIndexWeight p (indicatorWeight2 {l}) (Finsupp.single β 1) := fun l => by
    have h1 := balanced_single_pow (p := p) β (le_refl β.1.2) l
    rw [Nat.sub_self, pow_zero, ← h.1 l] at h1; exact h1.symm
  have hβ : dualIndexWeight p (indicatorWeight2 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [hSingletonWeightEq, scaledWeight_single, indicatorWeight_singleton, if_pos rfl, Nat.cast_one, one_mul]
  have hsupp : ∀ γ : CoordIndex dep, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := inv_pow_le_scaledWeight_of_ne (p := p) hγ
    have hFstEq : γ.1.1 = β.1.1 := by
      by_contra hNonzero
      rw [hSingletonWeightEq, scaledWeight_single, indicatorWeight_singleton, if_neg (Ne.symm hNonzero), zero_div, mul_zero] at h1
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ γ.1.2 by positivity]
    refine ⟨hFstEq, not_lt.1 fun hlt => ?_⟩
    rw [hFstEq, hβ] at h1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (p : ℝ) ^ γ.1.2)
      (pow_lt_pow_right₀ one_lt_prime_cast2 hlt)]
  have hWeightedLe : ∀ γ : CoordIndex dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (indicatorWeight2 {β.1.1} γ.1.1 /
      (p : ℝ) ^ γ.1.2)) = s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [indicatorWeight_singleton, if_pos (hsupp γ hγ).1]
    ring
  obtain ⟨γ₀, hSNe, hLtSnd⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra! hno
    have hsum : dualIndexWeight p (indicatorWeight2 {β.1.1}) s = (s.degree : ℝ) * (1 / (p : ℝ) ^ β.1.2) := by
      rw [dualIndexWeight, weight_eq_sum_fintype, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (s γ) 0 with h0 | h0
      · simp [h0]
      rw [indicatorWeight_singleton, if_pos (hsupp γ h0).1, le_antisymm (hno γ h0) (hsupp γ h0).2]
    have h2 : (2 : ℝ) ≤ s.degree := by exact_mod_cast h.2
    have hx : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    rw [hβ] at hsum
    nlinarith
  refine ⟨hSingletonWeightEq, ?_⟩
  have hEvalSingle : affineHeight2 p (Finsupp.single β 1) = β.1.2 * dualIndexWeight p (indicatorWeight2 {β.1.1}) s := by
    rw [hβ, affineHeight2, Finsupp.weight_single, one_smul, mul_one_div]
  rw [hEvalSingle, dualIndexWeight, affineHeight2, weight_eq_sum_fintype, weight_eq_sum_fintype, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne (s γ) 0 with h0 | h0
    · simp [h0]
    have : (β.1.2 : ℝ) ≤ γ.1.2 := by exact_mod_cast (hsupp γ h0).2
    rw [hWeightedLe γ h0]; gcongr
  · have : (0 : ℝ) < s γ₀ := by exact_mod_cast Nat.pos_of_ne_zero hSNe
    have : (β.1.2 : ℝ) < γ₀.1.2 := by exact_mod_cast hLtSnd
    rw [hWeightedLe γ₀ hSNe]; gcongr

theorem HasUniformWeights.prime_le_sum_shift_of_large {l : ι} {n : ℕ} {s : WittMultiIndex dep} (h : HasUniformWeights p (Pi.single l n) s) (hn : p ^ dep l ≤ n)
    (D : ℕ) : (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := prime_cast_pos (p := p)
  have hn' : (p : ℝ) ^ dep l ≤ n := by exact_mod_cast hn
  have h1 : (p : ℝ) ≤ dualIndexWeight p (indicatorWeight2 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hn' hp.le
  refine h1.trans ?_
  rw [dualIndexWeight, weight_eq_sum_fintype]
  refine Finset.sum_le_sum fun β _ => ?_
  have hle : indicatorWeight2 {l} β.1.1 ≤ 1 := by rw [indicatorWeight_singleton]; split_ifs <;> norm_num
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [← mul_one_div (s β : ℝ)]; gcongr

theorem geom_sum_le_two_mul (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, show p ^ (j + 1) * p ^ D = p ^ (D + j) * p by ring,
      show p ^ (D + 1 + j) = p ^ (D + j) * p by ring]
    have h3 : p ^ (D + j) * 2 ≤ p ^ (D + j) * p := Nat.mul_le_mul_left _ hp2
    omega

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies
