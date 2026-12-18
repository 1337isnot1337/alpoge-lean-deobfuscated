/- Reading edition
Shows the uniform approximation property survives agreement of weights on relevant primes,
weaker bounds, equal moduli and reindexing by an equivalence. Also shows uniform profile
bounds survive splitting each profile into a part capped at θ and a part reduced by θ,
under a cardinality bound. Defines an equivalence from two copies of a product with
dyadic addresses to the next dyadic level, by interleaving.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.Zeta.P.PaddingAndModulusContraction
public import P.ZeroEstimates.Q.QuantitativeApproximationPredicates
public import P.ZeroEstimates.W.WeightedApproximationTransport
public import P.ZeroEstimates.L.LayerTruncationStability
public import P.ZeroEstimates.S.SizeParameterReindexing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.UniformApproxTransfer

open ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem hasUniformApprox_congr {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a b : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : HasUniformApprox w ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) : HasUniformApprox w ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

open Classical in
theorem hasUniformApprox_mono {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : HasUniformApprox w ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : HasUniformApprox w ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

open Classical in
theorem hasUniformApprox_congr_modulus {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : HasUniformApprox w ω S n a q B e) (hq : ∀ α, q α = q' α) :
    HasUniformApprox w ω S n a q' B e := by
  obtain rfl : q = q' := funext hq
  exact h

open Classical in
theorem hasUniformApprox_reindex {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ]
    [Fintype σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : HasUniformApprox w ω S n a (fun α => q' (eqv α)) B e) :
    HasUniformApprox w ω S n (fun P i => a P (eqv.symm i.1, i.2)) q' B e := by
  intro X hX
  have hX' : Uniform2 fun o α => X (eqv α) o := by
    have := Locality.nondegenerate_comp_equiv hX (Equiv.piCongrLeft (fun α => ResidueVector w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').reindex3 hst (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → w.galoisIntegerLift 1 (X α₁) = w.galoisIntegerLift 1 (X α₂) := by
    rintro _ _ rfl
    rfl
  have h2 : scaledComponent w (fun α => X (eqv α)) ∘ (eqv.prodCongr (Equiv.refl (L ≃ₐ[ℚ] L))).symm = scaledComponent w X := by
    funext i o
    show i.2 • w.galoisIntegerLift 1 (X (eqv (eqv.symm i.1))) o = i.2 • w.galoisIntegerLift 1 (X i.1) o
    rw [key _ _ (eqv.apply_symm_apply i.1)]
  rw [h2] at h1
  exact h1

theorem uniform_bounds_split_profiles {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {ν : Type} [Fintype ν]
    {A : Nat.Primes → ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : HasUniformProfileBounds ω S n A)
    (hcard : 2 * (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) (θ : ℝ≥0) :
    HasUniformProfileBounds ω S n fun P (i : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α j μ => min (A P (α, i.2) j μ) θ) (fun α j μ => A P (α, i.2) j μ - θ) i.1 := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hA.2.2⟩
  · rintro ⟨α | α, τ⟩
    exacts [((hA.1 P hP).1 (α, τ)).min_const2 θ, ((hA.1 P hP).1 (α, τ)).sub_const3 θ]
  · rintro ⟨α | α, τ⟩ m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((hA.1 P hP).2 (α, τ) m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((hA.1 P hP).2 (α, τ) m μ)
  · have : (Fintype.card ((ν ⊕ ν) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 * Fintype.card (ν × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    rw [this]
    exact hcard

def sumProdFinTwoPowEquiv (σ : Type) (r : ℕ) : (σ × Fin (2 ^ r)) ⊕ (σ × Fin (2 ^ r)) ≃ σ × Fin (2 ^ (r + 1)) :=
  (Equiv.prodSumDistrib σ (Fin (2 ^ r)) (Fin (2 ^ r))).symm.trans
    (Equiv.prodCongr (Equiv.refl σ) (dyadicInterleaveEquiv r))

theorem addressSplit_inl (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    sumProdFinTwoPowEquiv σ r (Sum.inl (α, j)) = (α, dyadicInterleaveEquiv r (Sum.inl j)) := by
  simp [sumProdFinTwoPowEquiv]

theorem addressSplit_inr (σ : Type) (r : ℕ) (α : σ) (j : Fin (2 ^ r)) :
    sumProdFinTwoPowEquiv σ r (Sum.inr (α, j)) = (α, dyadicInterleaveEquiv r (Sum.inr j)) := by
  simp [sumProdFinTwoPowEquiv]

end ZetaTheory.GridApproximation.UniformApproxTransfer
