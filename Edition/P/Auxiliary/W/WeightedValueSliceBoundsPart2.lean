/- Reading edition
Proves weighted values are bounded through logarithmic slice bounds on frequency
restrictions, absorbing log terms by an amplification argument, and transfers bounds along
weighted integral degenerations.
-/

module

public import P.Auxiliary.L.LabelCountsAndFrequencyRestrictionPart2
public import P.Auxiliary.P.PolynomialWeightedDegenerationPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem le_of_mul_le_mul_add_log {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace WeightedValuationBounds
variable (φ : WeightedValuationBounds V)

theorem val_tensor_pow_zero (T : (∀ v, X v) → ℚ) : φ.val (scale2 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : IntRestricts (scale2 0 U) (scale2 0 W) :=
    int_restricts_of_masked_pullback (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [scale2]) (by simp)
  have h0 : scale2 0 (scale2 0 T) ≠ 0 := fun h => by simpa [scale2] using congrFun h fun _ i => i.elim0
  have h1 : scale2 0 T ≠ 0 := fun h => by simpa [scale2] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (scale2 0 T)) h1) (this ▸ φ.mono (z (scale2 0 T) T) h0)

theorem val_slice_le_mul_val {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : coordinateSubmodule c T n τ ≠ 0) : φ.val (coordinateSubmodule c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (slice_int_restricts_pow c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [val_tensor_pow_zero]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => pow_ne_zero_of_slice_ne_zero hz ?_
  simp [hT, scale2, hn.ne']

def HasLogSliceBound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, coordinateSubmodule (fun _ a => a) T n τ ≠ 0 →
    φ.val (coordinateSubmodule (fun _ a => a) T n τ) + frequencyWeight wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem HasLogSliceBound.degeneration_le_with_log_error (h : φ.HasLogSliceBound T wt s C)
    (hR : WeightedDegeneration R (fun _ => w) (scale2 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ frequencyWeight wt fun v l => (τ v l : ℕ) then coordinateSubmodule (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, left_independent_input_proof (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [slice_eq_zero_of_counts_ne _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then scale2 n T z else 0 := by
    have ht : ∀ v, left_independent_input_proof (fun a => a) (z v) = fun l => (frequencyProfile (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [sum_eq_at_frequency_profile _ hU, ← frequency_weight_eq_sum wt ht]
    simp only [U]; split_ifs <;> simp [slice_eq_pow_of_counts_eq _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.cut2 (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.ne_zero_of_ne_zero h0)
  rw [log_card_frequency_profiles] at hb
  linarith [φ.val_le_of_degenerates_with hA h0]

theorem HasLogSliceBound.le (h : φ.HasLogSliceBound T wt s C)
    (hR : WeightedDegeneration R (fun _ => w) (scale2 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine le_of_mul_le_mul_add_log (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.scale2 m).rename (fun v => (flattenEquiv (X v) m n).symm) (U := scale2 (m * n) T)
    (weightSum4 := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← tensor_pow_flatten]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (sum_flatten2 (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.degeneration_le_with_log_error hm (tensorPow_ne_zero h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem normalized_slice_values_bddAbove (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ coordinateSubmodule (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (coordinateSubmodule (fun _ a => a) T n τ) + frequencyWeight wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), frequency_weight_eq_sum wt (counts_eq_of_slice_ne_zero hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.val_slice_le_mul_val hp]

theorem weighted_value_has_log_slice_bound (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.HasLogSliceBound T wt (φ.weightedValue T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [frequency_weight_eq_sum wt (counts_eq_of_slice_ne_zero hz)] using φ.val_slice_le_mul_val hp
  have : _ ≤ φ.weightedValue T wt := le_csSup (φ.normalized_slice_values_bddAbove T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem val_add_le_mul_weighted_value (hR : WeightedDegeneration R (fun _ => w) (scale2 n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedValue T wt :=
  (φ.weighted_value_has_log_slice_bound T wt).le hR h0

theorem masked_pullback_le_weighted_value (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = scale2 n T fun v => f v (x v))
    (hSizePos2 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.weightedValue T wt :=
  φ.val_add_le_mul_weighted_value ((WeightedDegeneration.refl2 _ _).comap2 f p hR hSizePos2 hw) h0

theorem weighted_value_le (h0 : T ≠ 0) (h : ∀ n τ, coordinateSubmodule (fun _ a => a) T n τ ≠ 0 →
    φ.val (coordinateSubmodule (fun _ a => a) T n τ) + frequencyWeight wt τ ≤ n * s) : φ.weightedValue T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => left_independent_input_proof (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [slice_eq_pow_of_counts_eq (τ := fun v => left_independent_input_proof (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, scale2,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.AuxiliaryTheory.PlanarValuation.WeightedDegeneration.coordinateSubmodule {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {weightSum4 : (∀ v, Y v) → ℝ}
    (h : WeightedDegeneration (scale2 n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U weightSum4) :
    WeightedDegeneration (coordinateSubmodule c T n τ) (fun _ => frequencyWeight β τ) U weightSum4 :=
  h.comap2 (fun _ a => a) (fun v a => left_independent_input_proof (c v) a = τ v) (fun _ hx => slice_eq_pow_of_counts_eq c T hx)
    (fun _ hx => slice_eq_zero_of_counts_ne c T hx) fun _ hx => (frequency_weight_eq_sum β hx).le

theorem HasLogSliceBound.weighted_value_le {φ : WeightedValuationBounds V} (h : φ.HasLogSliceBound T wt s C) (h0 : T ≠ 0) :
    φ.weightedValue T wt ≤ s :=
  φ.weighted_value_le h0 fun n _ hp => h.le ((WeightedDegeneration.refl2 (scale2 n T) _).coordinateSubmodule (fun _ a => a) wt) hp

end WeightedValuationBounds
end AuxiliaryTheory.PlanarValuation
