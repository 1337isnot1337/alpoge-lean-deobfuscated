/- Reading edition
Bounds entropy by the logarithm of the range size, and controls mixed row distances and
norms through mismatch probabilities and square roots of logarithmic range bounds.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.EntropyMixing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_finset_box_sum_le_sum_dist4 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (s : Finset σ)
    (u v : σ → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ k ∈ s, dist (u k) (v k) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem norm_from_zero_finset_box_sum_le_sum {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (s : Finset σ)
    (u : σ → X) : norm2 (coneSum s u) ≤ ∑ k ∈ s, norm2 (u k) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hb := dist_box_eq_of_compatible (u i) (List.foldr (· ⊞₂ ·) 0 (List.map u l)) (0 : X) 0
    rw [show (0 : X) ⊞₂ 0 = 0 from MetricCone.box_zero 0] at hb
    exact hb.trans (add_le_add le_rfl ih)

theorem entropy_le_log_card_range {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := hDataZ.finite_range2.fintype
  obtain ⟨I, hI⟩ := hDataZ
  let Z₁ : SampleDomain → Set.range Z := fun o => ⟨Z o, o, rfl⟩
  have hI₁ : DependsOn Z₁ (I : Set CoordSlot) := fun x y hxy => Subtype.ext (hI hxy)
  have hmono : H Z ≤ H Z₁ := entropy_le_of_measurable ⟨I, hI₁⟩ fun ω ω' h => congrArg Subtype.val h
  have hcard : H Z₁ ≤ Real.log (Fintype.card (Set.range Z)) := by
    rw [Locality.entropy_eq_local_entropy hI₁]
    exact FiniteEntropy.entropy_le_log_card _
  have hc : Fintype.card (Set.range Z) = (Set.range Z).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc] at hcard
  refine hmono.trans (hcard.trans ?_)
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

theorem dist_mixRows_le_of_mismatch {h : LocalExpansionData L} {κ : Type} [Fintype κ] {Γ : Type} (Z Z' : κ → SampleDomain → Γ) (hDataZ : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N : ℕ} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, prob (fun o => Z α o ≠ Z' α o) ≤ τ') (t : κ → ℝ≥0) :
    dist (mixRows h.W Z t) (mixRows h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * hKBound6 τ' (Real.log N)) := by
  unfold mixRows
  refine (dist_finset_box_sum_le_sum_dist4 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (dist_partitionElement_le_of_prob_ne h.W (hDataZ α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

theorem norm_mixRows_le {h : LocalExpansionData L} {κ : Type} [Fintype κ] {Γ : Type} (Z : κ → SampleDomain → Γ) (hDataZ : ∀ α, Loc (Z α)) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) (t : κ → ℝ≥0) :
    norm2 (mixRows h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold mixRows
  refine (norm_from_zero_finset_box_sum_le_sum _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [normOf_smul]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 := normFromZero_partitionElement_sq (W := h.W) (hDataZ α)
  calc norm2 (partitionValue h.W (Z α)) = Real.sqrt (H (Z α)) := by rw [← h2, Real.sqrt_sq (normOf_nonneg _)]
    _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (entropy_le_log_card_range    (hDataZ α) (hN α))

end ZeroEstimates.Field.Quantitative2.LowerBound.EntropyMixing
