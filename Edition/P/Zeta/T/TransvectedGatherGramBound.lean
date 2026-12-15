/- Reading edition
Proves quadruple reordering for nondegeneracy and a Gram perturbation estimate in complete
CAT(0) cone spaces, then bounds the Gram pairing of a transvected family gather against a
uniformization by a profile weight plus an error.
-/

module

public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.N.NondegenerateFiniteExtension

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.PairTransvection
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_reorder_quad {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] {X : SampleDomain → A}
    {Y : SampleDomain → B} {T : SampleDomain → C} {H : SampleDomain → D} (h : Uniform2 fun ω => ((X ω, Y ω, T ω), H ω)) :
    Uniform2 fun ω => (X ω, Y ω, H ω, T ω) :=
  Locality.nondegenerate_comp_equiv h
    { toFun := fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2)
      invFun := fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem gram_le_of_dist_and_approx {V : Type*} [MetricSpace V] [MetricCone V] [CompleteCATZeroSpace V] (A B F : V) (M δ N : ℝ)
    (hd : dist A B ≤ δ) (hm : |pairing2 F B - M| ≤ δ) (hN : norm2 F ≤ N) : pairing2 A F ≤ M + δ + N * δ := by
  have h1 := abs_le.1 (MetricCone.abs_inner_sub_le_norm_mul_dist F A B)
  have h2 := abs_le.1 hm
  have h3 : norm2 F * dist A B ≤ N * δ := mul_le_mul hN hd dist_nonneg ((MetricCone.normOf_nonneg F).trans hN)
  rw [MetricCone.inner_comm A F]
  linarith [h1.2, h2.2]

theorem gram_transvected_gather_le : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ν → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (T : ν → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => (X ω, Y ω, fun z => T z ω)) → norm2 (E.S.stepFiber X) ^ 2 ≤ E.Z ^ (2 * κ + 8) →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ Y ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) (E.S.stepFiber X) ≤
        totalWeightSum m s₀ + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := star (L := L) κ (k + κ + 5)
  refine ⟨k₁, c₁, ?_⟩
  intro E hE ν _ _ m r e s₀ s₁ b X Y T hν hr hTailBound hs f₁ f₂ f₃ f₄ fb r₀ r₁ channelSide hChannelAux hChannel hU hF
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  obtain ⟨hd, hm⟩ := h₁ E hE m r e s₀ s₁ b X Y H T hν hr hTailBound hs f₁ f₂ f₃ f₄ fb r₀ r₁ channelSide hChannelAux hChannel
    (nondegenerate_reorder_quad hH)
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hW : (1 : ℝ) ≤ E.Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hN : norm2 (E.S.stepFiber X) ≤ E.Z ^ (κ + 4) := by
    have h2 : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
    rw [h2] at hF
    nlinarith [MetricCone.normOf_nonneg (E.S.stepFiber X)]
  have key := gram_le_of_dist_and_approx _ _ _ _ _ _ hd hm hN
  have hz : 0 < E.Z ^ k := by positivity
  have hZPos : 0 < E.Z := by linarith
  have hk₁ : E.Z ^ (k + κ + 5) = E.Z ^ k * (E.Z ^ (κ + 4) * E.Z) := by ring
  have hOneAddZPowLe : 1 + E.Z ^ (κ + 4) ≤ E.Z ^ (κ + 4) * E.Z := by nlinarith
  have hInvZPowLe : (1 + E.Z ^ (κ + 4)) * (E.Z ^ (k + κ + 5))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [hk₁]
    calc (1 + E.Z ^ (κ + 4)) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹
        ≤ (E.Z ^ (κ + 4) * E.Z) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹ :=
          mul_le_mul_of_nonneg_right hOneAddZPowLe (by positivity)
      _ = (E.Z ^ k)⁻¹ := by
          have h0 : E.Z ^ (κ + 4) * E.Z ≠ 0 := by positivity
          field_simp
  linarith [key, hInvZPowLe]

end ZetaTheory.ZeroDensityData2.PairTransvection

end
