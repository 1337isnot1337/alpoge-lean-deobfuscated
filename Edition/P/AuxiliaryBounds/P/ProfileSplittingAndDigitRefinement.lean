/- Reading edition
Shows uniform profile bounds survive threshold splitting, swapping and restriction, and
refines a bound on 2ʳ digit pieces at width 2t into one on 2ʳ⁺¹ pieces at width t.
-/

module
public import P.AuxiliaryBounds.D.DyadicReindexingAndSizeBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem HasUniformProfileBounds.split {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    HasUniformProfileBounds ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [((ha.1 P hP).1 α).min_const2 θ, ((ha.1 P hP).1 α).sub_const3 θ]
  · rintro (α | α) m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 α m μ)
  · refine ⟨?_, ha.2.2⟩
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem HasUniformProfileBounds.swap {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : HasUniformProfileBounds ω S n fun P => Sum.elim (a P) (a' P)) :
    HasUniformProfileBounds ω S n fun P => Sum.elim (a' P) (a P) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [(h.1 P hP).1 (Sum.inr α), (h.1 P hP).1 (Sum.inl α)]
  · rintro (α | α) m μ
    exacts [(h.1 P hP).2 (Sum.inr α) m μ, (h.1 P hP).2 (Sum.inl α) m μ]
  · refine ⟨?_, h.2.2⟩
    have := h.2.1
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem HasUniformProfileBounds.restrict_left {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : HasUniformProfileBounds ω S n fun P => Sum.elim (a P) (a' P)) :
    HasUniformProfileBounds ω S n a := by
  refine ⟨fun P hP => ⟨fun α => (h.1 P hP).1 (Sum.inl α), fun α m μ => (h.1 P hP).2 (Sum.inl α) m μ⟩, ?_, h.2.2⟩
  have := h.2.1
  simp only [Fintype.card_sum, Nat.cast_add] at this
  have : (0 : ℝ) ≤ Fintype.card σ' := Nat.cast_nonneg _
  linarith

private theorem Setup2.Has2.swap {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ}
    {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.Has2 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.Has2 ω S n (fun P => Sum.elim (a' P) (a P)) (Sum.elim q' q) B e := by
  have h1 := (h.of_levels_eq (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).reindex3 hst (Equiv.sumComm σ σ')
  exact h1.congr_on_primes fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem Setup2.Has2.refine_digit_levels {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, IsDecreasingProfile n (a P))
    (hLogPLe2 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (hQZeroSize2 : SizeParams ω S n fun _ : Unit => Q₀) (hQ₁ : SizeParams ω S n fun _ : Unit => Q₁)
    (hQ₂ : SizeParams ω S n fun _ : Unit => Q₂) (hPairZeroOne : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1)
    (h : w.Has2 ω S n (fun P (β : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) β (a P m μ)) (fun _ => Q₀) B e) :
    w.Has2 ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => tensorPowBinomTerm t k (a P m μ)) (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.2.1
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
  have hF : HasUniformProfileBounds ω S n fun P (β : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).tensorPowBinomTerm _ _, fun β m μ => hCastLeSOfLeTwiceT _ (tensor_pow_binom_term_le _ _ _)⟩, ?_, hLogPLe2⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (size_params_const_of_unit hQZeroSize2 _) (size_params_const_of_unit hQ₁ _) (fun _ => hPairZeroOne) (θ := t) (by linarith) (by linarith) (by linarith)
  have hF₁ : HasUniformProfileBounds ω S n fun P => Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (tensorPowBinomTerm (2 * t) β (a P m μ)) t)
      (fun (β : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) β (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hLogPLe2⟩
    · rintro (β | β)
      exacts [((ha P hP).tensorPowBinomTerm _ _).min_const2 t, ((ha P hP).tensorPowBinomTerm _ _).sub_const3 t]
    · rintro (β | β) m μ
      · exact hCastLeSOfLeTwiceT _ ((min_le_right _ _).trans h2t)
      · exact hCastLeSOfLeTwiceT _ (tsub_le_self.trans (tensor_pow_binom_term_le _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (size_params_sum_elim (size_params_const_of_unit hQZeroSize2 _) (size_params_const_of_unit hQ₁ _)) (size_params_const_of_unit hQ₂ _)
    (by rintro (x | x); exacts [hQTwoMulSPowLeQZero, h12]) (θ := 0) (by simp; linarith) (by linarith) (by linarith)
  have hFSplit := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap hFSplit
  have h5 := h4.drop hreg hFSplit.swap (size_params_sum_elim (size_params_const_of_unit hQ₂ _) (size_params_sum_elim (size_params_const_of_unit hQZeroSize2 _) (size_params_const_of_unit hQ₁ _)))
    (by linarith) (by linarith)
  have hSwappedEstimate := h5.reindex3 hFSplit.swap.restrict_left (dyadicInterleaveEquiv r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (tensorPowBinomTerm (2 * t) β (a P m μ)) t)
        (fun (β : Fin (2 ^ r)) m μ => tensorPowBinomTerm (2 * t) β (a P m μ) - t) x m μ - 0 =
        tensorPowBinomTerm t (dyadicInterleaveEquiv r x) (a P m μ) := by
    rintro P (β | β) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [dyadic_interleave_inl_val, ramp_double_min_eq]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [dyadic_interleave_inr_val, ramp_double_sub_eq]
  have h7 := hSwappedEstimate.congr_on_primes (b := fun P (k : Fin (2 ^ (r + 1))) m μ => tensorPowBinomTerm t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((dyadicInterleaveEquiv r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end ZeroEstimates
