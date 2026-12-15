/- Reading edition
Counts wraparound events in modular addition and uses an equivariance argument to bound
the proportion of pairs whose digit-shifted lower encoding fails to commute with addition.
-/

module
public import P.Zeta.F.FrameGramDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.DigitShiftWraparound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Filter ZetaTheory.BlockIndex3

private theorem card_filter_add_overflow_le {n : ℕ} [NeZero n] (a : ZMod n) (w : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card ≤ w := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + w).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · intro c hc
      simpa using hc
    · intro b hb
      simpa using hb
    · intro c _
      simp
    · intro b _
      simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + w).card
      ≤ (Finset.Ico (n - w) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ w := by
        rw [Nat.card_Ico]
        omega

private theorem mul_card_overflow_le_of_equivariant {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (hWitness : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · intro x hx
      simpa using hx
    · intro x hx
      simpa using hx
    · intro x _
      simp
    · intro x _
      simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, hWitness]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_filter_add_overflow_le (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem addLower_digitShift_of_no_wrap {κ m k N modulus_eq_step_mul_succ2 N₁ : ℕ} [NeZero modulus_eq_step_mul_succ2] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    (targetEquations : Finset (CoordIndex2 κ k → ℤ)) (x : weightedSimplex 𝓔 N) (γ : weightedSimplex targetEquations modulus_eq_step_mul_succ2) (D : CoordIndex2 κ k → ZMod N₁)
    (h : ∀ β, (γ.2 β).val + (D β).val < modulus_eq_step_mul_succ2) :
    addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 (translate5 (k := k) 𝓔 N x D) γ =
      addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 x (residualShiftAct (𝓔 := targetEquations) (N₁ := N₁) γ D) := by
  refine Prod.ext rfl (funext fun α => ?_)
  simp only [addLowerEncoding, translate5, residualShiftAct, liftAdd, extendByZero15, gridLiftInt]
  split_ifs with hα
  · have hβ := h (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)
    have hWitness : (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩) +
        ((D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val : ZMod modulus_eq_step_mul_succ2)).val =
        (γ.2 (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val + (D (α.1, ⟨α.2, Nat.lt_succ_of_le hα⟩)).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hβ),
        Nat.mod_eq_of_lt hβ]
    rw [hWitness]
    push_cast
    ring
  · simp

open Classical in
theorem card_digitShift_mismatch_le {κ m k N modulus_eq_step_mul_succ2 N₁ : ℕ} [NeZero N] [NeZero modulus_eq_step_mul_succ2] [NeZero N₁] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    (targetEquations : Finset (CoordIndex2 κ k → ℤ)) {τ : ℝ} (hτ : ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * modulus_eq_step_mul_succ2) :
    ((Finset.univ.filter fun p : weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁) =>
        addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 (translate5 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 p.1 (residualShiftAct (𝓔 := targetEquations) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      τ * (Fintype.card (weightedSimplex 𝓔 N) * Fintype.card (weightedSimplex targetEquations modulus_eq_step_mul_succ2) * Fintype.card (CoordIndex2 κ k → ZMod N₁)) := by
  have hIteratedBoundPos : (0 : ℝ) < modulus_eq_step_mul_succ2 := Nat.cast_pos.mpr (NeZero.pos modulus_eq_step_mul_succ2)
  let S : CoordIndex2 κ k → Finset (weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => modulus_eq_step_mul_succ2 ≤ (p.2.1.2 β).val + (p.2.2 β).val
  have hS : ∀ β, modulus_eq_step_mul_succ2 * (S β).card ≤ N₁ * Fintype.card (weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁)) :=
    fun β => mul_card_overflow_le_of_equivariant
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Pi.single β c : CoordIndex2 κ k → ZMod modulus_eq_step_mul_succ2)))
        (Equiv.refl _)))
      (fun p : weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁) => p.2.1.2 β)
      (fun p : weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁) => (p.2.2 β).val) N₁ (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have hPlaneNormCard : Fintype.card (CoordIndex2 κ k) = κ * (k + 1) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) * Fintype.card (weightedSimplex targetEquations modulus_eq_step_mul_succ2) * Fintype.card (CoordIndex2 κ k → ZMod N₁) =
      (Fintype.card (weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁)) : ℝ) := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hP]
  have hsum : modulus_eq_step_mul_succ2 * ∑ β, (S β).card ≤
      κ * (k + 1) * N₁ * Fintype.card (weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, modulus_eq_step_mul_succ2 * (S β).card
        ≤ ∑ _β : CoordIndex2 κ k, N₁ * Fintype.card (weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hPlaneNormCard, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁) =>
        addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 (translate5 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 p.1 (residualShiftAct (𝓔 := targetEquations) (N₁ := N₁) p.2.1 p.2.2)).card ≤ ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra hNonzero
    simp only [not_exists, not_le] at hNonzero
    exact hp (addLower_digitShift_of_no_wrap 𝓔 targetEquations p.1 p.2.1 p.2.2 hNonzero)
  have hScaledFilterCard : (modulus_eq_step_mul_succ2 : ℝ) * ((Finset.univ.filter fun p : weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁) =>
        addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 (translate5 (k := k) 𝓔 N p.1 p.2.2) p.2.1 ≠
          addLowerEncoding 𝓔 N targetEquations modulus_eq_step_mul_succ2 p.1 (residualShiftAct (𝓔 := targetEquations) (N₁ := N₁) p.2.1 p.2.2)).card : ℝ) ≤
      ((κ * (k + 1) * N₁ : ℕ) : ℝ) * Fintype.card (weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left modulus_eq_step_mul_succ2 hcard).trans hsum
  have hTauMulCard := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (weightedSimplex 𝓔 N × weightedSimplex targetEquations modulus_eq_step_mul_succ2 × (CoordIndex2 κ k → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hIteratedBoundPos
  calc _ ≤ _ := hScaledFilterCard
    _ ≤ _ := hTauMulCard
    _ = _ := by ring

end ZetaTheory.BlockIndex3.DigitShiftWraparound
