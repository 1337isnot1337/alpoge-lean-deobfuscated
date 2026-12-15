/- Reading edition
Evaluates scaled tower profiles on disjoint exponential bands, proves their interlacing,
reindexes box sums and good combined points along equivalences, and bounds the error of
lifting a combined residue family.
-/

module
public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ScaledTowerProfiles
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.TowerProfiles
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem beta_exp_mono (g : ExtendedGridPoint) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.eta_pos.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.beta_pos.le

theorem disjoint_band (g : ExtendedGridPoint) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (g.windowBand i) (g.windowBand i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := beta_exp_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := beta_exp_mono g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem scaledTowerProfile_of_mem (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) (betaScale2 : ℝ) (k : ℕ) {i : ℕ}
    (hILtK2 : i < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i) (m : ℕ) :
    scaledTowerProfile g S hi s P betaScale2 k m μ =
      (((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal := by
  unfold scaledTowerProfile
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ hIndexNe
    have hn : μ ∉ g.windowBand i' := fun h' => Set.disjoint_left.1 (disjoint_band g hIndexNe) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 hILtK2) h

theorem scaledTowerProfile_of_not_mem (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) (betaScale2 : ℝ) (k : ℕ)
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.windowBand i) (m : ℕ) : scaledTowerProfile g S hi s P betaScale2 k m μ = 0 := by
  unfold scaledTowerProfile
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem section_lower_bound_nonneg (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi : ℝ) {s : ℝ} (P i : ℕ) (hs : 0 ≤ s) :
    0 ≤ truncatedCellScale g S hi s P i := by
  unfold truncatedCellScale
  split_ifs
  · exact le_min (mul_nonneg g.beta_pos.le (Real.exp_pos _).le) (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem scaledTowerProfile_interlace (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) {betaScale2 : ℝ} (hs : 0 ≤ s)
    (hScaleLower14 : 0 < betaScale2) (m : ℕ) (μ : ℝ) :
    scaledTowerProfile g S hi s P betaScale2 1 m μ ≤ scaledTowerProfile g S hi s P betaScale2 0 m μ ∧
      scaledTowerProfile g S hi s P betaScale2 0 (m + 1) μ ≤ scaledTowerProfile g S hi s P betaScale2 1 m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hILtK2, hMemIndexSet⟩ := hμ
    rw [scaledTowerProfile_of_mem g S hi s P betaScale2 1 hILtK2 hMemIndexSet m, scaledTowerProfile_of_mem g S hi s P betaScale2 0 hILtK2 hMemIndexSet m,
      scaledTowerProfile_of_mem g S hi s P betaScale2 0 hILtK2 hMemIndexSet (m + 1)]
    have hq : 0 ≤ truncatedCellScale g S hi s P i / betaScale2 := div_nonneg (section_lower_bound_nonneg g S hi P i hs) hScaleLower14.le
    refine ⟨?_, ?_⟩
    · apply Real.toNNReal_le_toNNReal
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.f i - (m + 1) ≤ S.f i - (m + 0) by omega)) hq
    · simp only [add_zero, le_refl]
  · push Not at hμ
    simp only [scaledTowerProfile_of_not_mem g S hi s P betaScale2 _ hμ, le_refl, and_self]

theorem shiftIncrement_finsetBoxSum {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {ι : Type}
    (s : Finset ι) (u : ι → c.W'.M.F) : c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp [c.shift_increment_zero2]
  | cons x l ih => simp [c.shift_increment_box, ih]

theorem finsetBoxSum_eq_zero2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) {u : ι → X} (h : ∀ i, u i = 0) : coneSum s u = 0 := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

theorem boxSum_reindex (w : Setup2) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, IsDecreasingProfile n (a k)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun ω k => E k ω) :
    (coneSum Finset.univ fun t => w.cone2 P n (a (e t)) (E (e t))) =
      coneSum Finset.univ fun k => w.cone2 P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · have hc : ∀ k, w.cone2 P n (a k) (E k) = (w.core P).shiftIncrement (layeredDigitSum (w.sys P hP) n (a k) (E k)) := by
      intro k
      simp [Setup2.cone2, hP]
    simp only [hc]
    rw [← shiftIncrement_finsetBoxSum, ← shiftIncrement_finsetBoxSum]
    congr 1
    obtain ⟨ℒ, hFamilySpec, hmem, -, -⟩ := (w.sys P hP).exists_flat_subcone_orthogonal_cones hE
    have hu : ∀ k, layeredDigitSum (w.sys P hP) n (a k) (E k) ∈ ℒ := fun k => hmem k _ (Cone.layered_digit_sum_mem_cone _ (ha k))
    rw [← Finset.map_univ_equiv e, DigitPartitionGeometry.cone_sum_map hFamilySpec e.toEmbedding (fun i _ => hu _)]
    rfl
  · have hc : ∀ k, w.cone2 P n (a k) (E k) = 0 := by
      intro k
      simp [Setup2.cone2, hP]
    rw [finsetBoxSum_eq_zero2 _ (fun t => hc (e t)), finsetBoxSum_eq_zero2 _ hc]

theorem isGoodCombinedPoint_reindex (w : Setup2) (sc : InfiniteDepthScaling) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, IsDecreasingProfile sc.n (a k))
    {V : σ → SampleDomain → ℤ} {x : w.A.M.F} (h : w.IsGoodCombinedPoint sc a V x) :
    w.IsGoodCombinedPoint sc (fun t => a (e t)) (fun t => V (e t)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, PrimeWeights2.ForMostGoodPrimes.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hENondeg hESpec
  have hEPrimeNondeg : Uniform2 fun ω k => E (e.symm k) ω := Uniform2.reindex3 hENondeg e.symm.injective
  have hp' : ∀ k, prob (fun ω => E (e.symm k) ω ≠ project2 _ (V k) ω) ≤ sc.τ := by
    intro k
    have := hESpec (e.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e.symm k)) hEPrimeNondeg hp'
  have hb := boxSum_reindex w P sc.n e ha hEPrimeNondeg
  simp only [Equiv.symm_apply_apply] at hb
  rw [hb]
  exact hd

theorem lift_sub_mul_error_le {hU2 secondModulus : ℕ} [NeZero hU2] [NeZero secondModulus] {X : SampleDomain → ZMod hU2} {Y : SampleDomain → ZMod secondModulus}
    (h : Uniform2 (pair2 X Y)) (P : ℕ) {τ : ℝ} (h4 : 4 * (P : ℝ) * secondModulus ≤ τ * hU2) :
    prob (fun ω => lift2 (fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod hU2)) ω ≠ lift2 X ω + (-(P : ℤ)) * lift2 Y ω) ≤
      τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.1 h
  have hi : Indep X (fun ω => -(P : ℤ) * lift2 Y ω) :=
    hXY.mono (Locality.factors_through_self X) (Locality.determined_comp Y (fun y => -(P : ℤ) * ((y.val : ℕ) : ℤ)))
  have hm : ∀ ω, |(((fun ω => -(P : ℤ) * lift2 Y ω) ω : ℤ) : ℝ)| ≤ (P : ℝ) * secondModulus := by
    intro ω
    have hYValLt : ((Y ω).val : ℝ) < secondModulus := by exact_mod_cast ZMod.val_lt (Y ω)
    simp only [lift2]
    push_cast
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hYValLt.le (Nat.cast_nonneg _)
  have hw := AuxiliaryTheory.PrimeCoordinates.shift_wraparound_prob_le hX hi hm
  have hShiftSubEq : shift2 X (fun ω => -(P : ℤ) * lift2 Y ω) = fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod hU2) := by
    funext ω
    simp only [shift2, lift2]
    push_cast
    ring
  rw [hShiftSubEq] at hw
  refine hw.trans ?_
  have hq : (0 : ℝ) < hU2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hU2)
  rw [div_le_iff₀ hq]
  linarith

def sumModuli {σ : Type} (hU2 secondModulus : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim hU2 secondModulus

def combinedFamily2 {σ : Type} [DecidableEq σ] {hU2 secondModulus : σ → ℕ} (P : ℕ) (A : Finset σ) (U : ∀ α, SampleDomain → ZMod (hU2 α))
    (values4 : ∀ α, SampleDomain → ZMod (secondModulus α)) : ∀ k : σ ⊕ σ, SampleDomain → ZMod (sumModuli hU2 secondModulus k)
  | .inl β => if β ∈ A then (fun ω => U β ω - ((P * (values4 β ω).val : ℕ) : ZMod (hU2 β))) else U β
  | .inr β => values4 β

def optionSumEquiv3 {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end ZeroEstimates.TowerProfiles
