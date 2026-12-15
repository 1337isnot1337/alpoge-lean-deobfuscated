/- Reading edition
Counts modular translates that produce a carry and extends the counting bound to finite
sets equipped with translation equivariant coordinates.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearErrorBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem card_carry_translates_le {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card ≤ v := by
  classical
  calc (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card
      ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun c => (a + c).val)
        · intro c hc
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt _⟩
        · intro c₁ _ c₂ _ h
          have := ZMod.val_injective n h
          simpa using this
    _ ≤ v := by rw [Nat.card_Ico]; omega

private theorem mul_card_carries_le {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (f : X → ZMod n) (v : X → ℕ) (V : ℕ) (hf : ∀ c x, f (e c x) = f x + c)
    (hWitness : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (f x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hinv : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (f (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (f x).val + v x).card := fun c =>
    Finset.card_equiv (e c) (by simp)
  calc n * (Finset.univ.filter fun x => n ≤ (f x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (f (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hinv c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (f x + c).val + v x).card := by
        simp only [Finset.card_filter, hf, hWitness]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_carry_translates_le (f x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

open Classical in
private theorem residue_box_coord_carry_bound {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (α : CoordIndex2 κ m) :
    N * (Finset.univ.filter fun p : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
        N ≤ (p.1.2.2 α).val + (p.2 α).val).card ≤
      N₁ * Fintype.card ((ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁)) := by
  let e : ZMod N → ((ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁)) ≃
      ((ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁)) := fun c =>
    { toFun := fun p => ((p.1.1, (p.1.2.1, p.1.2.2 + Pi.single α c)), p.2)
      invFun := fun p => ((p.1.1, (p.1.2.1, p.1.2.2 - Pi.single α c)), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine mul_card_carries_le e (fun p => p.1.2.2 α) (fun p => (p.2 α).val) N₁ (fun c p => ?_)
    (fun c p => rfl) (fun p => (ZMod.val_lt _).le)
  show (p.1.2.2 + Pi.single α c : CoordIndex2 κ m → ZMod N) α = p.1.2.2 α + c
  rw [Pi.add_apply, Pi.single_eq_same]

open Classical in
theorem residue_box_carry_count_bound {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] :
    ((Finset.univ.filter fun p : (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) =>
        ∃ α, N ≤ (p.1.2.2 α).val + (p.2 α).val).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) / N *
        (Fintype.card (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) * Fintype.card (CoordIndex2 κ m → ZMod N₁)) := by
  set P := (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsub : (Finset.univ.filter fun p : P => ∃ α, N ≤ (p.1.2.2 α).val + (p.2 α).val) ⊆
      Finset.univ.biUnion fun α : CoordIndex2 κ m =>
        Finset.univ.filter fun p : P => N ≤ (p.1.2.2 α).val + (p.2 α).val := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simpa using hp
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ α : CoordIndex2 κ m, ((Finset.univ.filter fun p : P => N ≤ (p.1.2.2 α).val + (p.2 α).val).card : ℝ)
      ≤ N₁ * Fintype.card P / N := by
    intro α
    rw [le_div_iff₀ hN]
    have := residue_box_coord_carry_bound (N := N) (N₁ := N₁) 𝓔 (Q := Q) α
    exact_mod_cast (by linarith [this] : _)
  have hIndexCardEq : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card P : ℝ) =
      Fintype.card (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) * Fintype.card (CoordIndex2 κ m → ZMod N₁) := by
    simp only [P, Fintype.card_prod]; push_cast; ring
  calc ((Finset.univ.filter fun p : P => ∃ α, N ≤ (p.1.2.2 α).val + (p.2 α).val).card : ℝ)
      ≤ ∑ α : CoordIndex2 κ m, ((Finset.univ.filter fun p : P => N ≤ (p.1.2.2 α).val + (p.2 α).val).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _α : CoordIndex2 κ m, (N₁ * Fintype.card P / N : ℝ) := Finset.sum_le_sum fun α _ => h2 α
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, hIndexCardEq, nsmul_eq_mul, hP]
        push_cast
        ring

end ZetaTheory.ShearErrorBounds
