/- Reading edition
Establishes superadditivity of weighted values under tensor products, invariance under
nonzero scaling, a common integer denominator for rational polynomials, degeneration
monotonicity, and two-sided comparison for pushforwards along vertex maps.
-/

module

public import P.Auxiliary.M.MultiplicityTypeWeightedValuesPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MultiplicitySlices
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] (F : TensorValuation P)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
private theorem tensor_ne_zero5 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    tensor2 S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem add_weighted_value_le_tensor {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0)
    (hT : T ≠ 0) (ws : ∀ v, X v → ℝ) (wt : ∀ v, Y v → ℝ) :
    (ofFlat F y).weightedValue S ws + (ofFlat F y).weightedValue T wt ≤
      (ofFlat F y).weightedValue (tensor2 S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine le_of_mul_le_add_log (C := (ofFlat F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (ofFlat F y).exists_typeClass_lower_bound (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (ofFlat F y).exists_typeClass_lower_bound (fun _ a => a) wt hT n
  have key := (ofFlat F y).val_add_weight_le_tensor_pow (tensor_ne_zero5 hS hT) (fun v a => ws v a.1 + wt v a.2)
    (tensor_ne_zero5 hσ hτ) (fun v a => HasMultiplicity a.1 (σ v) ∧ HasMultiplicity a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [tensor2, multiplicity_slice_apply, hz, scale2, prod_mul_distrib])
    (fun z hz v => ⟨(of_multiplicity_slice_ne_zero (mul_ne_zero_iff.1 hz).1).1 v,
      (of_multiplicity_slice_ne_zero (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := frequencyWeight ws σ + frequencyWeight wt τ) fun z hz => by
      rw [← weight_sum_of_slice_ne_zero (mul_ne_zero_iff.1 hz).1 ws, ← weight_sum_of_slice_ne_zero (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [ofFlat_val, F.mul _ _ y hσ hτ] at key hs ht
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem multiplicity_slice_smul (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    coordinateSubmodule (fun _ a => a) (c • T) n τ = c ^ n • coordinateSubmodule (fun _ a => a) T n τ := by
  ext
  simp [coordinateSubmodule, scale2, prod_mul_distrib]

theorem weighted_value_le_smul {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (ofFlat F y).weightedValue T wt ≤ (ofFlat F y).weightedValue (c • T) wt := by
  refine (ofFlat F y).weighted_val_le_of_slice_bounds hT wt fun n τ hp => ?_
  have h := (ofFlat F y).val_typeClass_add_le (fun _ a => a) wt (c • T) n τ
    (by rw [multiplicity_slice_smul]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simp only [ofFlat_val, multiplicity_slice_smul, F.smul (pow_ne_zero _ hc)] at h ⊢
  exact h

theorem exists_common_poly_denominator {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

theorem weighted_val_le_of_degeneration {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : DegeneratesWith A e S T) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (ofFlat F y).weightedValue S ws ≤ (ofFlat F y).weightedValue T wt := by
  obtain ⟨q, B, hq, hB⟩ := exists_common_poly_denominator fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (weighted_value_le_smul F hq' h0 y ws).trans <| (ofFlat F y).weighted_le_of_poly_map (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v hWitness => hA v ?_
  · simp only [IntDegeneratesWith, DegeneratesWith] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, hWitness])

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq V'] [Fintype V] [Fintype V'] in
private theorem push_ne_zero3 (h0 : T ≠ 0) : push h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩

theorem weighted_value_le_push (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (ofFlat F (y ∘ h)).weightedValue T wt ≤
      (ofFlat F y).weightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (ofFlat F (y ∘ h)).weighted_val_le_of_slice_bounds h0 wt fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have key := (ofFlat F y).val_add_weight_le_tensor_pow (push_ne_zero3 h h0)
    (fun v' a => ∑ v with h v = v', wt v (a v)) (R := push h (coordinateSubmodule (fun _ a => a) T n τ))
    (Function.ne_iff.2 ⟨fun _ v => x v, hx⟩)
    (fun v' a => ∀ v, h v = v' → HasMultiplicity (a v) (τ v)) (fun _ a i v => a v i)
    (fun z hz => by simp [push, multiplicity_slice_apply, fun v => hz (h v) v rfl]; rfl)
    (fun z hz v' v hWitness => by subst hWitness; exact (of_multiplicity_slice_ne_zero (z := fun v => z (h v) v) hz).1 v)
    (w := frequencyWeight wt τ) fun z hz => by
      rw [← weight_sum_of_slice_ne_zero (z := fun v => z (h v) v) hz wt,
        ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
      refine (sum_congr rfl fun v' _ => ?_).le
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
  simp only [ofFlat_val, F.push'] at key ⊢
  exact key

theorem weighted_value_push_le (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (ofFlat F y).weightedValue (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤
      (ofFlat F (y ∘ h)).weightedValue T wt := by
  refine (ofFlat F y).weighted_val_le_of_slice_bounds (push_ne_zero3 h h0) _ fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have h1 : ∀ x, (∀ v', HasMultiplicity (x v') (τ v')) → coordinateSubmodule (fun _ a => a) (push h T) n τ x =
      push h (cut2 T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
    intro x hx
    simp [multiplicity_slice_apply, hx, push, cut2, fun v => (hx (h v)).sum_weights_eq fun a => wt v (a v)]
    rfl
  have hc := (ofFlat F (y ∘ h)).weight_slice_val_add_sum_le h0 wt
    (Function.ne_iff.2 ⟨_, (h1 x fun v' => (of_multiplicity_slice_ne_zero hx).1 v') ▸ hx⟩)
  have hres := F.upper_companion (rat_restricts_of_masked_comap (fun v' a => HasMultiplicity a (τ v')) (fun _ a v i => a i v) h1
    fun x hx => (of_multiplicity_slice_ne_zero hx).1) y
  have e : frequencyWeight (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
      ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
    rw [frequencyWeight, ← sum_fiberwise univ h]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v hWitness => by rw [(mem_filter.1 hWitness).2]
  simp only [ofFlat_val, F.push'] at hc hres ⊢
  linarith

end push
end AuxiliaryTheory.PlanarValuation.MultiplicitySlices
