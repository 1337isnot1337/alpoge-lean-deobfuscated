/- Reading edition
Proves telescoping and overlap identities expressing minima of truncated profiles as
double sums, establishes additivity and window-weight closure for the inner product, and
decomposes block Gram quantities into exchange and infimum terms.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.D.DecreasingProfileOverlapOrder
public import P.AuxiliaryBounds.W.WindowWeightsAndSlopeSumGram

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.OverlapDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZeroEstimates.Cone ZeroEstimates.Cone.Order

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0}


theorem sum_range_telescope_tail {f : ℕ → ℝ} {k N : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range N, (if k ≤ j then f j - f (j + 1) else 0) = f k - f N := by
  have h : ∀ j, (if k ≤ j then f j - f (j + 1) else 0) = f (max k j) - f (max k (j + 1)) := by
    intro j
    split_ifs with hj
    · rw [max_eq_right hj, max_eq_right (by omega)]
    · rw [max_eq_left (by omega), max_eq_left (by omega)]
      ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_range_sub' (fun j => f (max k j)) N]
  simp [max_eq_right hk]

theorem sum_overlap_eq_min {u v : ℕ → ℝ≥0} (hu : Antitone u) (hWitness : Antitone v) {N : ℕ}
    (huZero3 : u N = 0) (hVZero5 : v N = 0) {k k' : ℕ} (hk : k ≤ N) (hk' : k' ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.overlap2 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) =
      min (u k) (v k') := by
  have inner : ∀ j, ((∑ j' ∈ Finset.range N,
      (if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.overlap2 (u (j + 1)) (u j) (v (j' + 1)) (v j') else 0) : ℝ≥0) : ℝ) =
      if k ≤ j then ((min (u j) (v k') : ℝ≥0) : ℝ) - ((min (u (j + 1)) (v k') : ℝ≥0) : ℝ) else 0 := by
    intro j
    rw [NNReal.coe_sum]
    split_ifs with hj
    · have hRowTerms : ∀ j', (((if k ≤ j ∧ k' ≤ j' then Order.IntervalOverlap.overlap2 (u (j + 1)) (u j) (v (j' + 1)) (v j')
            else 0 : ℝ≥0)) : ℝ) =
          if k' ≤ j' then ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ) -
            ((min (u j) (v (j' + 1)) - u (j + 1) : ℝ≥0) : ℝ) else 0 := by
        intro j'
        by_cases hj' : k' ≤ j'
        · simp only [hj, hj', and_self, ↓reduceIte]
          exact Order.IntervalOverlap.coe_overlap_eq_sub_of_le (hWitness (Nat.le_succ j'))
        · simp [hj']
      rw [Finset.sum_congr rfl fun j' _ => hRowTerms j',
        sum_range_telescope_tail (f := fun j' => ((min (u j) (v j') - u (j + 1) : ℝ≥0) : ℝ)) hk', hVZero5]
      have h1 : (u (j + 1) : ℝ) ≤ u j := NNReal.coe_le_coe.2 (hu (Nat.le_succ j))
      have h2 := (v k').2
      have h3 := (u (j + 1)).2
      simp only [NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_zero]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · exact Finset.sum_eq_zero fun j' _ => by simp [hj]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j _ => inner j,
    sum_range_telescope_tail (f := fun j => ((min (u j) (v k') : ℝ≥0) : ℝ)) hk, huZero3]
  simp

theorem sum_overlap_eq_min_extended (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {k k' : ℕ} (hk : k ≤ n + 1)
    (hk' : k' ≤ n + 1) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if k ≤ j ∧ k' ≤ j' then profileOverlap p a c j j' μ else 0) =
      min (extendedProfile p a c k μ) (extendedProfile p c a k' μ) :=
  sum_overlap_eq_min (extendedProfile_antitone ha μ) (extendedProfile_antitone hc μ) (extendedProfile_succ_eq_zero ha μ) (extendedProfile_succ_eq_zero hc μ) hk hk'

theorem sum_overlap_eq_min_cut (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then profileOverlap p a c j j' μ else 0) = min (ZeroEstimates.cut2 p (a i) μ) (ZeroEstimates.cut2 p (c i) μ) := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_overlap_eq_min_extended (p := p) ha hc (k := i + 1) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff] at h
    rw [h]
    simp [extendedProfile]
  · rw [ha.2.2.2 i hi.le, hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [cut_out_weight_apply])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ (i < j ∧ i < j') from fun h => by omega, ↓reduceIte]

theorem sum_overlap_eq_cut_left (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then profileOverlap p a c j j' μ else 0) = ZeroEstimates.cut2 p (a i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_overlap_eq_min_extended (p := p) ha hc (k := i + 1) (k' := 0) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, and_true] at h
    rw [h, min_eq_left ((extendedProfile_antitone ha μ (Nat.zero_le _)).trans (extendedProfile_zero_comm (a := a) (c := c) μ).le)]
    simp [extendedProfile]
  · rw [ha.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun j' _ => ?_).trans (by simp [cut_out_weight_apply])
    simp only [Finset.mem_range] at hj
    simp only [show ¬ i < j from fun h => by omega, ↓reduceIte]

theorem sum_overlap_eq_cut_right (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (i : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then profileOverlap p a c j j' μ else 0) = ZeroEstimates.cut2 p (c i) μ := by
  rcases le_or_gt i n with hi | hi
  · have h := sum_overlap_eq_min_extended (p := p) ha hc (k := 0) (k' := i + 1) (by omega) (by omega) μ
    simp only [Nat.add_one_le_iff, Nat.zero_le, true_and] at h
    rw [h, min_eq_right ((extendedProfile_antitone hc μ (Nat.zero_le _)).trans (extendedProfile_zero_comm (a := a) (c := c) μ).ge)]
    simp [extendedProfile]
  · rw [hc.2.2.2 i hi.le]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' hj' => ?_).trans (by simp [cut_out_weight_apply])
    simp only [Finset.mem_range] at hj'
    simp only [show ¬ i < j' from fun h => by omega, ↓reduceIte]




theorem logInner_nonneg (γ γ' : ℝ → ℝ≥0) : 0 ≤ weightInner p γ γ' := by
  unfold weightInner
  exact integral_nonneg fun μ => by positivity

theorem logInner_zero_left (γ : ℝ → ℝ≥0) : weightInner p 0 γ = 0 := by
  rw [TensorConstruction.log_inner_comm, TensorConstruction.log_inner_zero_right]

theorem cutOut_eq_self_of_vanishing {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ admissibleInterval p, γ μ = 0) : ZeroEstimates.cut2 p γ = γ := by
  funext μ
  rw [cut_out_weight_apply]
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

theorem isWindowWeight_cutOut {f : ℝ → ℝ≥0} (hf : Measurable f) (B : ℝ≥0) (hB : ∀ μ, f μ ≤ B) :
    SupportedWeight p (ZeroEstimates.cut2 p f) := by
  refine ⟨⟨measurable_cut_out_weight hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [cut_out_weight_apply, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (cut_out_weight_le f μ).trans (hB μ)

theorem isWindowWeight_cutOut_profile (ha : IsDecreasingProfile n a) (i : ℕ) : SupportedWeight p (ZeroEstimates.cut2 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  exact isWindowWeight_cutOut (ha.1 i) B (hB i)

theorem isWindowWeight_cutOut_sub (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e) (i : ℕ) :
    SupportedWeight p (ZeroEstimates.cut2 p (b i - e i)) := by
  obtain ⟨B, hB⟩ := hb.2.1
  exact isWindowWeight_cutOut ((hb.1 i).sub (he.1 i)) B fun μ => tsub_le_self.trans (hB i μ)

theorem cutOut_add (f g : ℝ → ℝ≥0) : ZeroEstimates.cut2 p (f + g) = ZeroEstimates.cut2 p f + ZeroEstimates.cut2 p g := by
  funext μ
  simp only [Pi.add_apply, cut_out_weight_apply]
  split_ifs <;> simp

theorem cutOut_eq_add_cutOut_sub {f g : ℝ → ℝ≥0} (h : ∀ μ ∈ admissibleInterval p, g μ ≤ f μ) :
    ZeroEstimates.cut2 p f = ZeroEstimates.cut2 p g + ZeroEstimates.cut2 p (f - g) := by
  funext μ
  simp only [Pi.add_apply, Pi.sub_apply, cut_out_weight_apply]
  split_ifs with hμ
  · exact (add_tsub_cancel_of_le (h μ hμ)).symm
  · simp

theorem logInner_add_right2 {δ γ γ' : ℝ → ℝ≥0} (hδ : SupportedWeight p δ) (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') :
    weightInner p δ (γ + γ') = weightInner p δ γ + weightInner p δ γ' :=
  weightInner_add_right hγ.1 hγ'.1 hδ.1

theorem blockMinGram_prefixProfile {γ : ℝ → ℝ≥0} (hγ : SupportedWeight p γ) (k : ℕ) (f : ℕ → ℝ → ℝ≥0) :
    blockMinGram p n (prefixProfile k γ) f = ∑ i ∈ Finset.range n, if i < k then weightInner p γ (ZeroEstimates.cut2 p (f i)) else 0 := by
  unfold blockMinGram
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [prefixProfile]
  split_ifs
  · rw [cutOut_eq_self_of_vanishing hγ.2]
  · rw [show ZeroEstimates.cut2 p (0 : ℝ → ℝ≥0) = 0 from cutOut_eq_self_of_vanishing fun _ _ => rfl, logInner_zero_left]

theorem logInner_add_left {δ γ γ' : ℝ → ℝ≥0} (hδ : SupportedWeight p δ) (hγ : SupportedWeight p γ) (hγ' : SupportedWeight p γ') :
    weightInner p (γ + γ') δ = weightInner p γ δ + weightInner p γ' δ := by
  rw [TensorConstruction.log_inner_comm, logInner_add_right2 hδ hγ hγ', TensorConstruction.log_inner_comm, TensorConstruction.log_inner_comm δ]

theorem blockGram_exchange_le {x y : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) (hy : IsDecreasingProfile n y) (hb : IsDecreasingProfile n b)
    (he : IsDecreasingProfile n e) (hyx : ∀ i, ∀ μ ∈ admissibleInterval p, y i μ ≤ x i μ) (hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ) :
    blockMinGram p n x e + blockMinGram p n y b ≤ blockMinGram p n x b + blockMinGram p n y e := by
  unfold blockMinGram
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hYi := isWindowWeight_cutOut_profile (p := p) hy i
  have pE := isWindowWeight_cutOut_profile (p := p) he i
  have hCut5 := isWindowWeight_cutOut_sub (p := p) hb he i
  have hXYi := isWindowWeight_cutOut_sub (p := p) hx hy i
  have hXi := isWindowWeight_cutOut_profile (p := p) hx i
  have hxe : weightInner p (ZeroEstimates.cut2 p (x i)) (ZeroEstimates.cut2 p (e i)) =
      weightInner p (ZeroEstimates.cut2 p (y i)) (ZeroEstimates.cut2 p (e i)) + weightInner p (ZeroEstimates.cut2 p (x i - y i)) (ZeroEstimates.cut2 p (e i)) := by
    rw [cutOut_eq_add_cutOut_sub (hyx i), logInner_add_left pE hYi hXYi]
  have hxd : weightInner p (ZeroEstimates.cut2 p (x i)) (ZeroEstimates.cut2 p (b i - e i)) =
      weightInner p (ZeroEstimates.cut2 p (y i)) (ZeroEstimates.cut2 p (b i - e i)) + weightInner p (ZeroEstimates.cut2 p (x i - y i)) (ZeroEstimates.cut2 p (b i - e i)) := by
    rw [cutOut_eq_add_cutOut_sub (hyx i), logInner_add_left hCut5 hYi hXYi]
  have hxb : weightInner p (ZeroEstimates.cut2 p (x i)) (ZeroEstimates.cut2 p (b i)) =
      weightInner p (ZeroEstimates.cut2 p (x i)) (ZeroEstimates.cut2 p (e i)) + weightInner p (ZeroEstimates.cut2 p (x i)) (ZeroEstimates.cut2 p (b i - e i)) := by
    rw [cutOut_eq_add_cutOut_sub (hLowerLeUpper i), logInner_add_right2 hXi pE hCut5]
  have hyb : weightInner p (ZeroEstimates.cut2 p (y i)) (ZeroEstimates.cut2 p (b i)) =
      weightInner p (ZeroEstimates.cut2 p (y i)) (ZeroEstimates.cut2 p (e i)) + weightInner p (ZeroEstimates.cut2 p (y i)) (ZeroEstimates.cut2 p (b i - e i)) := by
    rw [cutOut_eq_add_cutOut_sub (hLowerLeUpper i), logInner_add_right2 hYi pE hCut5]
  have := logInner_nonneg (p := p) (ZeroEstimates.cut2 p (x i - y i)) (ZeroEstimates.cut2 p (b i - e i))
  linarith

theorem blockGram_add_eq_inf_term (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hca : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ) (hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ) :
    blockMinGram p n a e + blockMinGram p n c b =
      blockMinGram p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (b m - e m)) := by
  unfold blockMinGram
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hAi := isWindowWeight_cutOut_profile (p := p) ha i
  have hCi := isWindowWeight_cutOut_profile (p := p) hc i
  have pE := isWindowWeight_cutOut_profile (p := p) he i
  have hCut5 := isWindowWeight_cutOut_sub (p := p) hb he i
  have hCutInfEqCutC : ZeroEstimates.cut2 p (a i ⊓ c i) = ZeroEstimates.cut2 p (c i) := by
    funext μ
    simp only [cut_out_weight_apply, Pi.inf_apply]
    split_ifs with hμ
    · exact inf_eq_right.2 (hca i μ hμ)
    · rfl
  have hac : weightInner p (ZeroEstimates.cut2 p ((a + c) i)) (ZeroEstimates.cut2 p (e i)) =
      weightInner p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (e i)) + weightInner p (ZeroEstimates.cut2 p (c i)) (ZeroEstimates.cut2 p (e i)) := by
    rw [Pi.add_apply, cutOut_add, logInner_add_left pE hAi hCi]
  have hcb : weightInner p (ZeroEstimates.cut2 p (c i)) (ZeroEstimates.cut2 p (b i)) =
      weightInner p (ZeroEstimates.cut2 p (c i)) (ZeroEstimates.cut2 p (e i)) + weightInner p (ZeroEstimates.cut2 p (c i)) (ZeroEstimates.cut2 p (b i - e i)) := by
    rw [cutOut_eq_add_cutOut_sub (hLowerLeUpper i), logInner_add_right2 hCi pE hCut5]
  rw [hCutInfEqCutC, hac, hcb]
  ring

theorem isWindowWeight_ite {γ : ℝ → ℝ≥0} (hγ : SupportedWeight p γ) (P : Prop) [Decidable P] :
    SupportedWeight p (fun μ => if P then γ μ else 0) := by
  by_cases h : P
  · simpa [h] using hγ
  · simp only [h, ite_false]
    exact SupportedWeight.topPath (p := p)

theorem logInner_ite_right (δ γ : ℝ → ℝ≥0) (P : Prop) [Decidable P] :
    weightInner p δ (fun μ => if P then γ μ else 0) = if P then weightInner p δ γ else 0 := by
  by_cases h : P
  · simp [h]
  · simp only [h, ite_false]
    exact TensorConstruction.log_inner_zero_right δ

theorem sum_logInner_eq_logInner_sum {δ : ℝ → ℝ≥0} (hδ : SupportedWeight p δ) (s t : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0)
    (hg : ∀ j j', SupportedWeight p (g j j')) :
    ∑ j ∈ s, ∑ j' ∈ t, weightInner p δ (g j j') = weightInner p δ (fun μ => ∑ j ∈ s, ∑ j' ∈ t, g j j' μ) := by
  rw [← Finset.sum_product' (f := fun j j' => weightInner p δ (g j j')),
    ← TensorConstruction.log_inner_sum_right hδ (fun x _ => hg x.1 x.2)]
  congr 1
  funext μ
  rw [Finset.sum_apply, ← Finset.sum_product' (f := fun j j' => g j j' μ)]

theorem blockGram_overlap_decomposition (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ)
    (hI1 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then profileOverlap p a c j j' μ else 0) = ZeroEstimates.cut2 p (a i) μ)
    (hI2 : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then profileOverlap p a c j j' μ else 0) = ZeroEstimates.cut2 p (c i) μ)
    (hSumMin : ∀ i μ, ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then profileOverlap p a c j j' μ else 0) = min (ZeroEstimates.cut2 p (a i) μ) (ZeroEstimates.cut2 p (c i) μ)) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (blockMinGram p n (prefixProfile (max j j') (profileOverlap p a c j j')) e + blockMinGram p n (prefixProfile (min j j') (profileOverlap p a c j j')) b) =
      blockMinGram p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (b m - e m)) := by
  have hγ : ∀ j j', SupportedWeight p (profileOverlap p a c j j') := profileOverlap_isWindowWeight ha hc
  have key : ∀ j j', blockMinGram p n (prefixProfile (max j j') (profileOverlap p a c j j')) e +
      blockMinGram p n (prefixProfile (min j j') (profileOverlap p a c j j')) b =
      ∑ i ∈ Finset.range n, (weightInner p (ZeroEstimates.cut2 p (e i)) (fun μ => if i < j then profileOverlap p a c j j' μ else 0) +
        weightInner p (ZeroEstimates.cut2 p (e i)) (fun μ => if i < j' then profileOverlap p a c j j' μ else 0) +
        weightInner p (ZeroEstimates.cut2 p (b i - e i)) (fun μ => if i < j ∧ i < j' then profileOverlap p a c j j' μ else 0)) := by
    intro j j'
    rw [blockMinGram_prefixProfile (hγ j j'), blockMinGram_prefixProfile (hγ j j'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [logInner_ite_right, logInner_ite_right, logInner_ite_right]
    have hB : weightInner p (profileOverlap p a c j j') (ZeroEstimates.cut2 p (b i)) = weightInner p (profileOverlap p a c j j') (ZeroEstimates.cut2 p (e i)) +
        weightInner p (profileOverlap p a c j j') (ZeroEstimates.cut2 p (b i - e i)) := by
      rw [cutOut_eq_add_cutOut_sub (hLowerLeUpper i), logInner_add_right2 (hγ j j') (isWindowWeight_cutOut_profile he i) (isWindowWeight_cutOut_sub hb he i)]
    rw [hB, TensorConstruction.log_inner_comm (ZeroEstimates.cut2 p (e i)), TensorConstruction.log_inner_comm (ZeroEstimates.cut2 p (b i - e i))]
    simp only [lt_max_iff, lt_min_iff]
    by_cases h1 : i < j <;> by_cases h2 : i < j' <;> (simp [h1, h2]; try ring)
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => key j j']
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  unfold blockMinGram
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib]
  have pE := isWindowWeight_cutOut_profile (p := p) he i
  have hCut5 := isWindowWeight_cutOut_sub (p := p) hb he i
  have s1 := sum_logInner_eq_logInner_sum pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j then profileOverlap p a c j j' μ else 0) (fun j j' => isWindowWeight_ite (hγ j j') _)
  have s2 := sum_logInner_eq_logInner_sum pE (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j' then profileOverlap p a c j j' μ else 0) (fun j j' => isWindowWeight_ite (hγ j j') _)
  have hRangePair := sum_logInner_eq_logInner_sum hCut5 (Finset.range (n + 1)) (Finset.range (n + 1))
    (fun j j' μ => if i < j ∧ i < j' then profileOverlap p a c j j' μ else 0) (fun j j' => isWindowWeight_ite (hγ j j') _)
  beta_reduce at s1 s2 hRangePair
  rw [s1, s2, hRangePair, show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j then profileOverlap p a c j j' μ else 0)) = ZeroEstimates.cut2 p (a i) from funext (hI1 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j' then profileOverlap p a c j j' μ else 0)) = ZeroEstimates.cut2 p (c i) from funext (hI2 i),
    show (fun μ => ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (if i < j ∧ i < j' then profileOverlap p a c j j' μ else 0)) = ZeroEstimates.cut2 p (a i ⊓ c i) from ?_]
  · rw [Pi.add_apply, cutOut_add, logInner_add_left pE (isWindowWeight_cutOut_profile ha i) (isWindowWeight_cutOut_profile hc i), TensorConstruction.log_inner_comm (ZeroEstimates.cut2 p (e i)),
      TensorConstruction.log_inner_comm (ZeroEstimates.cut2 p (e i)), TensorConstruction.log_inner_comm (ZeroEstimates.cut2 p (b i - e i))]
  · funext μ
    rw [hSumMin i μ]
    simp only [cut_out_weight_apply, Pi.inf_apply]
    split_ifs <;> simp


end ZeroEstimates.OverlapDecomposition
