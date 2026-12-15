/- Reading edition
Derives size bounds from a cap setup hypothesis, showing the coefficient index set is at
most T and 100 times its square is at most T, with combined index types bounded by T⁴.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextStructure
public import P.AuxiliaryBounds.P.PrimeCountingCardinalityBounds
public import P.AuxiliaryBounds.G.GradedFamilySumSplitting
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.P.ParameterArithmeticInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Ackermann3

variable {w : Setup2 L} {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, SampleDomain → ResidueVector w.D (q α)} {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)}
  {s : κ → Place2 L → ℝ}

theorem beta_card_and_scale_bounds (h : SphereCapInput w c sc g σ iA tA S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.supportedSet ∧ 100 ≤ w.supportedSet ∧ w.supportedSet ^ 10 ≤ sc.T := by
  obtain ⟨⟨⟨_, _⟩, hW⟩, hWidth⟩ := h.hGood14
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  exact ⟨(one_le_pow₀ hOneLeT).trans hW.2.2.1, w.card_index_le_scale, w.reduction8.hundred, hWidth.2.2⟩

theorem card_D_le_T_and_sq_bound (h : SphereCapInput w c sc g σ iA tA S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, hLower26, hBound32, hGrowth29⟩ := beta_card_and_scale_bounds h
  have hOneLeW : (1 : ℝ) ≤ w.supportedSet := by linarith
  have hPowDvdPow : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  refine ⟨hLower26.trans ((le_self_pow₀ hOneLeW (by norm_num)).trans hGrowth29), ?_⟩
  have hHundredLePow : (100 : ℝ) ≤ w.supportedSet ^ 8 := hBound32.trans (le_self_pow₀ hOneLeW (by norm_num))
  have h2 : (Fintype.card w.D : ℝ) ^ 2 ≤ w.supportedSet ^ 2 := pow_le_pow_left₀ hPowDvdPow hLower26 2
  calc (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ w.supportedSet ^ 2 * w.supportedSet ^ 8 :=
        mul_le_mul h2 hHundredLePow (by norm_num) (by positivity)
    _ = w.supportedSet ^ 10 := by ring
    _ ≤ sc.T := hGrowth29

theorem card_index_le_half_T_pow_four (h : SphereCapInput w c sc g σ iA tA S q X V Ps s) :
    (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, hLower26, hBound32, hGrowth29⟩ := beta_card_and_scale_bounds h
  have hT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have : (100 : ℝ) ^ 10 ≤ w.supportedSet ^ 10 := pow_le_pow_left₀ (by norm_num) hBound32 10
    nlinarith
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [← w.card_index_eq_finrank2]
    have hWNonneg : (0 : ℝ) ≤ w.supportedSet := by linarith
    have hc : w.supportedSet = (w.supportedSet ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hWNonneg]; norm_num
    calc (Fintype.card w.D : ℝ) ≤ w.supportedSet := hLower26
      _ = (w.supportedSet ^ 10) ^ ((1 : ℝ) / 10) := hc
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hGrowth29 (by norm_num)
  exact h.card_indexType_le_T_pow_four hT hd (ScaleParams.scale_params_basic_bounds sc).2.2

end Ackermann3

theorem card_D_mul_bound_le_tau :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (stageDivisorTimesBase (underlyingPrime p) (copyScale g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h U p hp α => ?_⟩
  obtain ⟨hLeftBound, -, -, -⟩ := Ackermann3.beta_card_and_scale_bounds h
  obtain ⟨hCardLe, -⟩ := Ackermann3.card_D_le_T_and_sq_bound h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have hPowDvdPow : 0 ≤ d := Nat.cast_nonneg _
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hBetaPos : 0 < g.β := g.beta_pos
  set B : ℝ := g.β * sc.T with hB
  have hTLeB : sc.T ≤ B := le_mul_of_one_le_left (by linarith) hLeftBound
  have hBetaLeB : g.β ≤ B := le_mul_of_one_le_right hBetaPos.le (by linarith)
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hDLeB : d ≤ B := hCardLe.trans hTLeB
  have hP : ((underlyingPrime p : ℕ) : ℝ) ≤ sc.T := h.prime_le_T p hp
  have hP2 : 2 ≤ underlyingPrime p := (p.1.P).2.two_le
  have hx : 1 < copyScale g sc.T := by
    show 1 < (g.β * sc.T) ^ 3
    exact one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨hGAtX, hGBound, -⟩ := power_ceiling_bounds_and_dvd hP2 hx
  set G := powerCeiling (underlyingPrime p) (copyScale g sc.T) with hG
  have hOneLeG : (1 : ℝ) ≤ G := hx.le.trans hGAtX
  have hGPos : (0 : ℝ) < G := by linarith
  have hGLeBFour : (G : ℝ) ≤ B ^ 4 := by
    have h3 : ((underlyingPrime p : ℕ) : ℝ) * copyScale g sc.T ≤ B * B ^ 3 :=
      mul_le_mul (hP.trans hTLeB) le_rfl (by unfold copyScale; positivity) hB0.le
    have : (B : ℝ) * B ^ 3 = B ^ 4 := by ring
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(ScaleParams.scale_params_basic_bounds sc).1])
  have hq : ∀ k : ℕ, k ≤ c * (n + 1) → B ^ k ≤ (q α : ℝ) := by
    intro k hk
    calc B ^ k ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hk
      _ ≤ sc.Y ^ n * B ^ (c * (n + 1)) := le_mul_of_one_le_left (by positivity) hY
      _ ≤ (q α : ℝ) := h.side α
  have hLinearBound : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have hFourDBeta : 4 * d * g.β ≤ 4 * B ^ 2 := by
    have := mul_le_mul hDLeB hBetaLeB hBetaPos.le hB0.le
    nlinarith
  have hTauNonneg : 0 ≤ U.sc₂.τ := (inv_nonneg.mpr hBetaPos.le).trans hτ
  refine ⟨?_, ?_⟩
  · have hEvalEq : copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ sc.n α) =
        stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n := by
      have hNNeZero : sc.n ≠ 0 := by have := sc.one_le_n; omega
      have hm : (sc.n - 1) % (2 * sc.n + 1) + 1 = sc.n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [copyIndex3, hNNeZero, copyModulus, hm]
    rw [hEvalEq]
    have hb := (scaled_stage_modulus_bounds (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n).2
    simp only [stageDivisor, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    set localCount : ℝ := (stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n : ℝ) with hSizeDef
    have h1 : (G : ℝ) ^ (2 * n + 4) ≤ B ^ (8 * n + 16) := by
      calc (G : ℝ) ^ (2 * n + 4) ≤ (B ^ 4) ^ (2 * n + 4) := pow_le_pow_left₀ hGPos.le hGLeBFour _
        _ = B ^ (8 * n + 16) := by rw [← pow_mul]; ring_nf
    have h2 : (G : ℝ) ^ (2 * n + 3) ≤ B ^ (8 * n + 18) := by
      calc (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ hOneLeG (by omega)
        _ ≤ B ^ (8 * n + 16) := h1
        _ ≤ B ^ (8 * n + 18) := pow_le_pow_right₀ hB1 (by omega)
    have hQLower12 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) + (G : ℝ) ^ (2 * n + 3) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) ≤ 4 * B ^ 2 * B ^ (8 * n + 16) :=
        mul_le_mul hFourDBeta h1 (by positivity) (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) + B ^ (8 * n + 18) ≤ B ^ (8 * n + 19) := by
        have : B ^ (8 * n + 19) = B * B ^ (8 * n + 18) := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) = 4 * B ^ (8 * n + 18) := by ring
        have : (0 : ℝ) ≤ B ^ (8 * n + 18) := by positivity
        nlinarith
      linarith [hq (8 * n + 19) hLinearBound]
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have hMainBound : 4 * d * g.β * (G : ℝ) ^ (n + 4) ≤ localCount := by
      have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n ≤ localCount * (G : ℝ) ^ n := by
        have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hom : ((stageDivisorTimesBase (underlyingPrime p) (copyScale g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [stageDivisorTimesBase, stageDivisor, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    calc d * (G : ℝ) ^ (n + 4) = g.β⁻¹ * (d * g.β * (G : ℝ) ^ (n + 4)) := by field_simp
      _ ≤ U.sc₂.τ * (localCount / 4) := mul_le_mul hτ (by linarith) (by positivity) hTauNonneg
      _ = U.sc₂.τ * localCount / 4 := by ring
  · rw [U.hGammaEq9 p hp, ← hG]
    have hQLower12 : 4 * d * g.β * (G : ℝ) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ≤ 4 * B ^ 2 * B ^ 4 := mul_le_mul hFourDBeta hGLeBFour hGPos.le (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ 4 ≤ B ^ 7 := by
        have : B ^ 7 = B * B ^ 6 := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ 4 = 4 * B ^ 6 := by ring
        have : (0 : ℝ) ≤ B ^ 6 := by positivity
        nlinarith
      linarith [hq 7 (by omega)]
    calc d * (G : ℝ) = g.β⁻¹ * (d * g.β * (G : ℝ)) := by field_simp
      _ ≤ U.sc₂.τ * ((q α : ℝ) / 4) := mul_le_mul hτ (by linarith) (by positivity) hTauNonneg
      _ = U.sc₂.τ * (q α : ℝ) / 4 := by ring

theorem card_index_le_T_pow_four_refined :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps,
      (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  have h4 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.hundred_le_T; positivity
  linarith [Ackermann3.card_index_le_half_T_pow_four h]

open Classical in
theorem refined_context_derived_bound :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero;
      norm2 (U.lv.Λ.point2 U.lv.copyPoints) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  letI := U.lv.modulusNeZero
  obtain ⟨-, hCardUpper⟩ := Ackermann3.card_D_le_T_and_sq_bound h
  obtain ⟨⟨-, hn₂, -, hInnerAux, -⟩, -⟩ := U.inner
  have hX : Uniform2 (fun t γ => U.lv.copyPoints γ t) :=
    Locality.nondegenerate_fst_of_pair (E := fun t γ => U.lv.copyPoints γ t) (E' := fun t α => V α t) U.lv.nondegenerate
  have hγ : ∀ γ, Uniform2 (U.lv.copyPoints γ) := (nondegenerate_family_iff.mp hX).1
  rw [(OrderedLevels.StructuralData.pointToModel_split_norm_sq U.lv.Λ U.lv.copyPoints hX).2.2.2]
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  obtain ⟨-, hYBound, -⟩ := ScaleParams.scale_params_basic_bounds sc
  have hNLogNonneg : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := by positivity
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    have e1 : (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ (sc.T / 100) * sc.T :=
      mul_le_mul (by linarith) sc.depthBound2 hNLogNonneg (by linarith)
    nlinarith
  calc ∑ γ, norm2 (U.lv.Λ.part γ (U.lv.copyPoints γ)) ^ 2 ≤ ∑ term2 : CopyIndex2 κ Ps sc.n, sc.T ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have := U.lv.Λ.norm_sq_eq_weighted_step_sum γ (U.lv.copyPoints γ) (hγ γ)
        rw [hn₂, hInnerAux] at this
        linarith
    _ = (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) * sc.T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * sc.T ^ 2 := by
        have := Ackermann3.card_index_le_half_T_pow_four h
        have : (0 : ℝ) ≤ sc.T ^ 2 := by positivity
        nlinarith
    _ ≤ sc.T ^ 6 := by
        have : (0 : ℝ) ≤ sc.T ^ 6 := by positivity
        nlinarith

end ZeroEstimates.Field.Quantitative2.LowerBound
