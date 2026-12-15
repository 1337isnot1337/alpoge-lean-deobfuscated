/- Reading edition
Counts residues where modular shift addition overflows and bounds the proportion of box
triples where shifted addition fails to be associative by the number of coordinates times
a ratio t.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.CarryCounting2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

theorem card_filter_coord_mem_mul {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} [NeZero n] (i : σ) (s : Finset (ZMod n)) :
    (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card * n = s.card * Fintype.card (σ → ZMod n) := by
  have h1 : (Finset.univ.filter fun a : σ → ZMod n => a i ∈ s).card =
      s.card * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr ((Equiv.funSplitAt i (ZMod n)).subtypeEquiv (p := fun a => a i ∈ s)
        (q := fun p => p.1 ∈ s) (fun a => Iff.rfl)),
      Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x => x ∈ s)), Fintype.card_prod]
    simp
  have h2 : Fintype.card (σ → ZMod n) = n * Fintype.card ({j // j ≠ i} → ZMod n) := by
    rw [Fintype.card_congr (Equiv.funSplitAt i (ZMod n)), Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

theorem card_filter_overflow_le {n : ℕ} [NeZero n] (v : ℕ) :
    (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ v := by
  calc (Finset.univ.filter fun x : ZMod n => n ≤ x.val + v).card ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun x : ZMod n => x.val)
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_coe] at hx
          have := ZMod.val_lt x
          simp only [Finset.coe_Ico, Set.mem_Ico, Finset.mem_Ico, Finset.mem_coe]
          omega
        · intro x _ y _ h
          exact ZMod.val_injective n h
    _ = n - (n - v) := Nat.card_Ico _ _
    _ ≤ v := by omega

theorem shiftAdd_assoc_of_no_carry {σ : Type} {Q smallModulus q₂ : ℕ} [NeZero Q] [NeZero smallModulus] [NeZero q₂]
    (x : σ → ZMod Q) (a : σ → ZMod smallModulus) (b : σ → ZMod q₂) (h : ∀ i, (a i).val + (b i).val < smallModulus) :
    liftAdd (liftAdd x a) b = liftAdd x (liftAdd a b) := by
  funext i
  have hi := h i
  have hbv : (((b i).val : ℕ) : ZMod smallModulus).val = (b i).val := ZMod.val_cast_of_lt (by omega)
  simp only [liftAdd]
  rw [ZMod.val_add, hbv, Nat.mod_eq_of_lt hi]
  push_cast
  ring

theorem card_carry_failure_le {σ : Type} [Fintype σ] [DecidableEq σ] {Q smallModulus q₂ : ℕ} [NeZero Q] [NeZero smallModulus] [NeZero q₂] {t : ℝ}
    (ht : (q₂ : ℝ) ≤ t * smallModulus) :
    ((Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
        (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => liftAdd (liftAdd p.1 p.2.1) p.2.2 ≠ liftAdd p.1 (liftAdd p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * t) * (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => Q) * Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) *
        Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => q₂)) := by
  set boxCardQ := Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => Q)
  set auxBoxCard := Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus)
  set N2 := Fintype.card (WeightedStepFiberCompatibility.Box fun _ : σ => q₂)
  have hFilterPerIndex : ∀ i : σ, (Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
      (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => smallModulus ≤ (p.2.1 i).val + (p.2.2 i).val).card * smallModulus ≤ q₂ * (boxCardQ * auxBoxCard * N2) := by
    intro i
    have hinner : ∀ b : WeightedStepFiberCompatibility.Box fun _ : σ => q₂,
        (Finset.univ.filter fun a : WeightedStepFiberCompatibility.Box (fun _ : σ => smallModulus) => smallModulus ≤ (a i).val + (b i).val).card * smallModulus ≤
          q₂ * auxBoxCard := by
      intro b
      have hs := card_filter_overflow_le (n := smallModulus) (b i).val
      have hb : (b i).val < q₂ := ZMod.val_lt _
      have h1 := card_filter_coord_mem_mul (σ := σ) (n := smallModulus) i (Finset.univ.filter fun x : ZMod smallModulus => smallModulus ≤ x.val + (b i).val)
      have heq : (Finset.univ.filter fun a : WeightedStepFiberCompatibility.Box (fun _ : σ => smallModulus) => smallModulus ≤ (a i).val + (b i).val) =
          Finset.univ.filter fun a : σ → ZMod smallModulus =>
            a i ∈ Finset.univ.filter fun x : ZMod smallModulus => smallModulus ≤ x.val + (b i).val := by
        ext a
        simp
      rw [heq, h1]
      exact Nat.mul_le_mul_right _ (hs.trans hb.le)
    have hFilterBound : (Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
        (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => smallModulus ≤ (p.2.1 i).val + (p.2.2 i).val) =
        (Finset.univ : Finset (WeightedStepFiberCompatibility.Box fun _ : σ => Q)) ×ˢ
          (Finset.univ.filter fun r : (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) × (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) =>
            smallModulus ≤ (r.1 i).val + (r.2 i).val) := by
      ext p
      simp
    have hsum : (Finset.univ.filter fun r : (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) × (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) =>
        smallModulus ≤ (r.1 i).val + (r.2 i).val).card =
        ∑ b : WeightedStepFiberCompatibility.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : WeightedStepFiberCompatibility.Box (fun _ : σ => smallModulus) => smallModulus ≤ (a i).val + (b i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    rw [hFilterBound, Finset.card_product, Finset.card_univ, hsum, mul_assoc, Finset.sum_mul]
    calc boxCardQ * ∑ b : WeightedStepFiberCompatibility.Box (fun _ : σ => q₂),
          (Finset.univ.filter fun a : WeightedStepFiberCompatibility.Box (fun _ : σ => smallModulus) => smallModulus ≤ (a i).val + (b i).val).card * smallModulus ≤
        boxCardQ * ∑ _b : WeightedStepFiberCompatibility.Box (fun _ : σ => q₂), q₂ * auxBoxCard :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hinner b)
      _ = q₂ * (boxCardQ * auxBoxCard * N2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring
  have hsub : (Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
      (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => liftAdd (liftAdd p.1 p.2.1) p.2.2 ≠ liftAdd p.1 (liftAdd p.2.1 p.2.2)) ⊆
      Finset.univ.biUnion fun i : σ => Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) ×
        (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) × (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => smallModulus ≤ (p.2.1 i).val + (p.2.2 i).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra hNonzero
    push_neg at hNonzero
    exact hp (shiftAdd_assoc_of_no_carry p.1 p.2.1 p.2.2 hNonzero)
  have hAuxWidthPos : (0 : ℝ) < smallModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne smallModulus)
  have hN : (0 : ℝ) ≤ (boxCardQ * auxBoxCard * N2 : ℕ) := Nat.cast_nonneg _
  have hWr : ∀ i : σ, ((Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
      (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => smallModulus ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℝ) ≤
        t * (boxCardQ * auxBoxCard * N2 : ℕ) := by
    intro i
    have h := hFilterPerIndex i
    have hr : (((Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
        (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => smallModulus ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) * smallModulus ≤
          (q₂ : ℝ) * (boxCardQ * auxBoxCard * N2 : ℕ) := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ hAuxWidthPos
    calc _ ≤ (q₂ : ℝ) * (boxCardQ * auxBoxCard * N2 : ℕ) := hr
      _ ≤ (t * smallModulus) * (boxCardQ * auxBoxCard * N2 : ℕ) := mul_le_mul_of_nonneg_right ht hN
      _ = t * (boxCardQ * auxBoxCard * N2 : ℕ) * smallModulus := by ring
  calc ((Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
        (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => liftAdd (liftAdd p.1 p.2.1) p.2.2 ≠ liftAdd p.1 (liftAdd p.2.1 p.2.2)).card : ℝ)
      ≤ ((∑ i : σ, (Finset.univ.filter fun p : (WeightedStepFiberCompatibility.Box fun _ : σ => Q) × (WeightedStepFiberCompatibility.Box fun _ : σ => smallModulus) ×
          (WeightedStepFiberCompatibility.Box fun _ : σ => q₂) => smallModulus ≤ (p.2.1 i).val + (p.2.2 i).val).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : σ, t * (boxCardQ * auxBoxCard * N2 : ℕ) := by
        push_cast
        exact Finset.sum_le_sum fun i _ => by exact_mod_cast hWr i
    _ = (Fintype.card σ * t) * (boxCardQ * auxBoxCard * N2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        push_cast
        ring

end ZetaTheory.SieveParams.CarryCounting2
