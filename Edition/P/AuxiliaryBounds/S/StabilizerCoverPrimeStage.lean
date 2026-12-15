/- Reading edition
Shows that each prime's underlying prime divides its stage modulus. It also gives
constants under which sphere-cap inputs with trivial automorphism yield stabilizer covers
at every prime stage.
-/

module
public import P.AuxiliaryBounds.S.SphereCapEvaluationBound
public import P.AuxiliaryBounds.P.PrimeStageContextStructure
public import P.AuxiliaryBounds.S.SphereCapCardinalityBounds
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem underlyingPrime_dvd_ctx_modulus {w : Setup2 L} {c c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)}
    {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)} (U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps) (p : Place2 L)
    (hp : p ∈ Ps) : underlyingPrime p ∣ (U.ctx p hp).Γ := by
  set K := U.ctx p hp
  obtain ⟨k, hk⟩ := K.gamma_is_prime_power
  have hT : (100 : ℝ) ≤ sc.T := K.cardBound_ge_hundred
  have hT₂ : (1 : ℝ) ≤ U.sc₂.T := by
    rw [K.T_eq]; exact one_le_pow₀ (by linarith)
  have hβ₁ : g.β⁻¹ ≤ 1 := by
    have h1 := U.inner.2.2.1.2.1
    have h2 := U.inner.2.2.1.2.2
    have h3 : (U.sc₂.T ^ (4 * c₂ + 44))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT₂)
    linarith
  have hβ : 1 ≤ g.β := by
    have := g.beta_pos
    rwa [inv_le_one₀ this] at hβ₁
  have hBetaTCubeLeGamma : (g.β * sc.T) ^ 3 ≤ (K.Γ : ℝ) := K.cube_le_gamma
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exfalso
    rw [hk, h0, pow_zero] at hBetaTCubeLeGamma
    have : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
    have : (1 : ℝ) < (g.β * sc.T) ^ 3 := one_lt_pow₀ (by linarith) (by norm_num)
    push_cast at hBetaTCubeLeGamma
    linarith
  · rw [hk]; exact dvd_pow_self _ (Nat.pos_iff_ne_zero.1 h0)

open Classical in
theorem exists_stabilizer_cover_constants (hH : BandApproximantExists L) : ∃ cMin2 : ℕ, 10 ≤ cMin2 ∧ ∀ c₂ : ℕ, cMin2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s → σ = 1 →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ p (hp : p ∈ Ps),
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) (reducedResidueMixture w p U.lv.copyPoints Sum.inl t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) +
          sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by
  obtain ⟨threshold, -, hg⟩ := exists_threshold_weighted_log_bound (L := L) hH
  refine ⟨max 10 threshold, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have hTenLeCTwo : 10 ≤ c₂ := le_trans (le_max_left _ _) hc₂
  have hThresholdLeCTwo : threshold ≤ c₂ := le_trans (le_max_right _ _) hc₂
  obtain ⟨c₁, h₁⟩ := card_D_mul_bound_le_tau (L := L) c₂ cF hTenLeCTwo
  obtain ⟨c₃, h₃⟩ := card_index_le_T_pow_four_refined (L := L) c₂ cF hTenLeCTwo
  obtain ⟨c₄, h₄⟩ := refined_context_derived_bound (L := L) c₂ cF hTenLeCTwo
  refine ⟨max c₁ (max c₃ c₄), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC _ U
  letI := U.lv.modulusNeZero
  intro p hp t ht
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : c₃ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hCFourLeC : c₄ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set K := U.ctx p hp with hK
  have hUAtP := U.contextCondition p hp
  have hpos : K.U.IsAdmissibleExtension fun α => copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inl α) :=
    K.extension_of_admissible_moduli fun α => hUAtP.2 (Sum.inl α)
  have hLevelNondegenerate : Uniform2 (fun o γ => U.lv.copyPoints γ o) := (nondegenerate_pair_iff.1 U.lv.nondegenerate).1
  haveI : NeZero K.Γ := ⟨by
    obtain ⟨k, hk⟩ := K.gamma_is_prime_power
    rw [hk]; exact pow_ne_zero _ p.1.P.2.ne_zero⟩
  obtain ⟨E, hE, hI⟩ := exists_nondegenerate_indep (κ → ResidueVector w.D K.Γ) hLevelNondegenerate.1
  have hW : Uniform2 (fun o => ((fun γ => U.lv.copyPoints γ o), (fun α => E o α))) :=
    nondegenerate_pair_iff.2 ⟨hLevelNondegenerate, hE, hI.symm⟩
  have hdvd : underlyingPrime p ∣ K.Γ := underlyingPrime_dvd_ctx_modulus U p hp
  have hom : ∀ α, (Fintype.card w.D : ℝ) * K.Γ ≤ U.sc₂.τ * copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inl α) / 4 :=
    fun α => (h₁ c hc1 w sc g σ κ iA tA S q J Θ X V Ps s hC U p hp α).2
  have hcard := h₃ c hc3 w sc g σ κ iA tA S q J Θ X V Ps s hC U
  have hFourthEstimate := h₄ c hCFourLeC w sc g σ κ iA tA S q J Θ X V Ps s hC U
  have key := hg c₂ hThresholdLeCTwo cF hcF w U.sc₂ (extendedGrid g sc.T) sc.T σ p κ K (CopyIndex2 κ Ps sc.n)
    (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) _ U.lv.Λ le_rfl hUAtP hcard U.lv.copyPoints hLevelNondegenerate hFourthEstimate
    Sum.inl Sum.inl_injective hpos K.Γ (fun α o => E o α) hW hdvd hom 0 (Or.inl rfl) t ht 0 0 le_rfl
    (by simp) (by simp)
  simpa using key

end ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
