/- Reading edition
Shows that disagreement between two orders of shifting requires modular wraparound in some
coordinate and bounds the fraction of such triples by |σ|q3/q1′.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage.PairShiftWraparound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

abbrev ShiftTriple (σ : Type) (q q₂ q₁ q₁' q₃ : ℕ) : Type :=
  ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) ×
    ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) × (Box fun _ : σ => q₃)

theorem val_add_nat_of_lt_modulus {n m : ℕ} (x : ZMod n) (hm : m < n) (h : x.val + m < n) :
    (x + (m : ZMod n)).val = x.val + m := by
  have hc : ((m : ZMod n)).val = m := ZMod.val_cast_of_lt hm
  rw [ZMod.val_add_of_lt (by rw [hc]; exact h), hc]

theorem exists_wraparound_of_shift_ne {σ : Type} {q q₂ q₁ q₁' q₃ : ℕ} [NeZero q] [NeZero q₂] [NeZero q₁] [NeZero q₁'] [NeZero q₃]
    (h : q₃ ≤ q₁') (p : ShiftTriple σ q q₂ q₁ q₁' q₃)
    (hp : PrimePowerApproximation.pairShift (addToSecondBox p.1 p.2.2) p.2.1 ≠ PrimePowerApproximation.pairShift p.1 (p.2.1.1, liftAdd p.2.1.2 p.2.2)) :
    ∃ α, q₁' ≤ (p.2.1.2 α).val + (p.2.2 α).val := by
  obtain ⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩ := p
  by_contra hNonzero
  push_neg at hNonzero
  apply hp
  refine Prod.ext rfl (funext fun α => ?_)
  have hValLtQOne : (c α).val < q₁' := lt_of_lt_of_le (ZMod.val_lt (c α : ZMod q₃)) h
  have key : ((d₂ α : ZMod q₁') + (((c α).val : ℕ) : ZMod q₁')).val = (d₂ α).val + (c α).val :=
    val_add_nat_of_lt_modulus (d₂ α : ZMod q₁') hValLtQOne (hNonzero α)
  simp only [PrimePowerApproximation.pairShift, addToSecondBox, liftAdd] at key ⊢
  rw [key, Nat.cast_add]
  ring

def wraparoundAt {σ : Type} [Fintype σ] [DecidableEq σ] (q q₂ q₁ q₁' q₃ : ℕ) [NeZero q] [NeZero q₂] [NeZero q₁] [NeZero q₁'] [NeZero q₃]
    (α : σ) : Finset (ShiftTriple σ q q₂ q₁ q₁' q₃) :=
  Finset.univ.filter fun p => q₁' ≤ (p.2.1.2 α).val + (p.2.2 α).val

theorem card_wraparoundAt_mul_le {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ q₁ q₁' q₃ : ℕ} [NeZero q] [NeZero q₂]
    [NeZero q₁] [NeZero q₁'] [NeZero q₃] (α : σ) :
    (wraparoundAt q q₂ q₁ q₁' q₃ α).card * q₁' ≤ Fintype.card (ShiftTriple σ q q₂ q₁ q₁' q₃) * q₃ := by
  let f : ShiftTriple σ q q₂ q₁ q₁' q₃ × ZMod q₁' → ShiftTriple σ q q₂ q₁ q₁' q₃ × ℕ := fun x =>
    ((x.1.1, (x.1.2.1.1, Function.update x.1.2.1.2 α ((x.1.2.1.2 α : ZMod q₁') + x.2)), x.1.2.2),
      (x.1.2.1.2 α : ZMod q₁').val + (x.1.2.2 α : ZMod q₃).val - q₁')
  have hle := Finset.card_le_card_of_injOn
    (s := wraparoundAt q q₂ q₁ q₁' q₃ α ×ˢ (Finset.univ : Finset (ZMod q₁')))
    (t := (Finset.univ : Finset (ShiftTriple σ q q₂ q₁ q₁' q₃)) ×ˢ Finset.range q₃) f ?_ ?_
  · simp only [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_range] at hle
    exact hle
  · intro x hx
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩, k⟩ := x
    have hx' : q₁' ≤ (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val := by
      simpa [wraparoundAt] using hx
    have h1 : (d₂ α : ZMod q₁').val < q₁' := ZMod.val_lt _
    have h2 : (c α : ZMod q₃).val < q₃ := ZMod.val_lt _
    have h3 : (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' < q₃ := by omega
    simpa [f] using h3
  · intro x hx y hy hxy
    obtain ⟨⟨⟨a₁, a₂⟩, ⟨d₁, d₂⟩, c⟩, k⟩ := x
    obtain ⟨⟨⟨a₁', a₂'⟩, ⟨d₁', d₂'⟩, c'⟩, k'⟩ := y
    have hx' : q₁' ≤ (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val := by
      simpa [wraparoundAt] using hx
    have hy' : q₁' ≤ (d₂' α : ZMod q₁').val + (c' α : ZMod q₃).val := by
      simpa [wraparoundAt] using hy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨⟨rfl, rfl⟩, ⟨rfl, hu⟩, rfl⟩, hn⟩ := hxy
    have hn' : (d₂ α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' =
        (d₂' α : ZMod q₁').val + (c α : ZMod q₃).val - q₁' := hn
    have hCastDTwoEq : (d₂ α : ZMod q₁') = d₂' α := ZMod.val_injective _ (by omega)
    have hk : k = k' := by
      have hα := congrFun hu α
      simp only [Function.update_self] at hα
      rw [hCastDTwoEq] at hα
      exact add_left_cancel hα
    have hd : d₂ = d₂' := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        exact hCastDTwoEq
      · have hβ' := congrFun hu β
        simp only [Function.update_of_ne hβ] at hβ'
        exact hβ'
    subst hd hk
    rfl

theorem card_filtered_box_product_bound {σ : Type} [Fintype σ] [DecidableEq σ] (q q₂ q₁ q₁' q₃ : ℕ) [NeZero q] [NeZero q₂] [NeZero q₁]
    [NeZero q₁'] [NeZero q₃] (h : q₃ ≤ q₁') :
    ((Finset.univ.filter fun p : ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) ×
        ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) × (Box fun _ : σ => q₃) =>
        PrimePowerApproximation.pairShift (addToSecondBox p.1 p.2.2) p.2.1 ≠ PrimePowerApproximation.pairShift p.1 (p.2.1.1, liftAdd p.2.1.2 p.2.2)).card : ℝ) ≤
      ((Fintype.card σ : ℝ) * q₃ / q₁') *
        (Fintype.card ((Box fun _ : σ => q) × (Box fun _ : σ => q₂)) *
          Fintype.card ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁')) * Fintype.card (Box fun _ : σ => q₃)) := by
  have hq : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (NeZero.pos q₁')
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card
    (t := Finset.univ.biUnion fun α : σ => wraparoundAt q q₂ q₁ q₁' q₃ α) ?_)) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨α, hα⟩ := exists_wraparound_of_shift_ne h p hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, wraparoundAt, Finset.mem_filter]
    exact ⟨α, hα⟩
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  have hα : ∀ α : σ, ((wraparoundAt q q₂ q₁ q₁' q₃ α).card : ℝ) ≤
      Fintype.card (ShiftTriple σ q q₂ q₁ q₁' q₃) * q₃ / q₁' := by
    intro α
    rw [le_div_iff₀ hq]
    exact_mod_cast card_wraparoundAt_mul_le α
  push_cast
  refine le_trans (Finset.sum_le_sum fun α _ => hα α) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [ShiftTriple, Fintype.card_prod, Nat.cast_mul]
  ring

end ZetaTheory.DefectVanishesOn.HalfThresholdStage.PairShiftWraparound
