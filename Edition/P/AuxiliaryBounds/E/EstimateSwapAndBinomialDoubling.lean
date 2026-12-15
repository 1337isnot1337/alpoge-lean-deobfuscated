/- Reading edition
Shows estimates are symmetric under swapping summed index types, and passes binomial
tensor-power estimates from 2ᵗ to 2ᵗ⁺¹ terms with added height 3S³⁰ and error 3/S.
-/

module
public import P.AuxiliaryBounds.C.CongruenceAndMonotonicityOfBoundPredicate
public import P.AuxiliaryBounds.N.NumberFieldSizeParameterReindexing
public import P.AuxiliaryBounds.P.ProfileSplittingAndDigitRefinement

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

private theorem Setup2.Has2.swap {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.Has2 ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.Has2 ω S n (fun P => Sum.elim (a' P) (a P)) β (Sum.elim q' q) B e := by
  have h1 := (h.of_levels_eq (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).reindex3 hst (Equiv.sumComm σ σ')
  exact h1.congr_on_primes fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem Setup2.Has2.refine_digit_levels {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, IsDecreasingProfile n (a P))
    (hLogPLe2 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (hQZeroSize2 : w.SizeParams ω S n fun _ : Unit => Q₀) (hQ₁ : w.SizeParams ω S n fun _ : Unit => Q₁)
    (hQ₂ : w.SizeParams ω S n fun _ : Unit => Q₂) (hPairZeroOne : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1) {β : L ≃ₐ[ℚ] L}
    (h : w.Has2 ω S n (fun P (j : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) j (a P m μ)) β (fun _ => Q₀) B e) :
    w.Has2 ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => tensorPowBinomTerm t k (a P m μ)) β (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
  have hSPowThirtyNonneg : (0 : ℝ) ≤ S ^ 30 := by positivity
  have hOneDivSNonneg : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have hTwoDivSEqSum : 2 / S = 1 / S + 1 / S := by ring
  have hThreeDivSEqSum : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have hCastTNonneg : (0 : ℝ) ≤ t := t.2
  have hCastLeSOfLeTwiceT : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx =>
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have hQTwoMulSPowLeQZero : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeSTwentieth
    linarith
  have hF : HasUniformProfileBounds ω S n fun P (j : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) j (a P m μ) := by
    refine ⟨fun P hP => ⟨fun j => (ha P hP).tensorPowBinomTerm _ _, fun j m μ => hCastLeSOfLeTwiceT _ (tensor_pow_binom_term_le _ _ _)⟩, ?_, hLogPLe2⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQZeroSize2 _) (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQ₁ _) (fun _ => hPairZeroOne) (θ := t) (by linarith)
    (by linarith) (by linarith)
  have hF₁ : HasUniformProfileBounds ω S n fun P => Sum.elim (fun (j : Fin (2 ^ r)) m μ => min (tensorPowBinomTerm (2 * t) j (a P m μ)) t)
      (fun (j : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) j (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hLogPLe2⟩
    · rintro (j | j)
      exacts [((ha P hP).tensorPowBinomTerm _ _).min_const2 t, ((ha P hP).tensorPowBinomTerm _ _).sub_const3 t]
    · rintro (j | j) m μ
      · exact hCastLeSOfLeTwiceT _ ((min_le_right _ _).trans h2t)
      · exact hCastLeSOfLeTwiceT _ (tsub_le_self.trans (tensor_pow_binom_term_le _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (ZeroEstimates.Field.Quantitative2.size_params_sum_elim (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQZeroSize2 _) (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQ₁ _))
    (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQ₂ _) (by rintro (x | x); exacts [hQTwoMulSPowLeQZero, h12]) (θ := 0) (by simp; linarith)
    (by linarith) (by linarith)
  have hFSplit := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap hFSplit
  have h5 := h4.drop hreg hFSplit.swap
    (ZeroEstimates.Field.Quantitative2.size_params_sum_elim (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQ₂ _)
      (ZeroEstimates.Field.Quantitative2.size_params_sum_elim (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQZeroSize2 _) (ZeroEstimates.Field.Quantitative2.size_params_const_of_unit hQ₁ _)))
    (by linarith) (by linarith)
  have hSwappedEstimate := h5.reindex3 hFSplit.swap.restrict_left (dyadicInterleaveEquiv r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (j : Fin (2 ^ r)) m μ => min (tensorPowBinomTerm (2 * t) j (a P m μ)) t)
        (fun (j : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) j (a P m μ) - t) x m μ - 0 =
        tensorPowBinomTerm t (dyadicInterleaveEquiv r x) (a P m μ) := by
    rintro P (j | j) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [dyadic_interleave_inl_val, ramp_double_min_eq]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [dyadic_interleave_inr_val, ramp_double_sub_eq]
  have h7 := hSwappedEstimate.congr_on_primes (b := fun P (k : Fin (2 ^ (r + 1))) m μ => tensorPowBinomTerm t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((dyadicInterleaveEquiv r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end ZeroEstimates.Field.Quantitative2
