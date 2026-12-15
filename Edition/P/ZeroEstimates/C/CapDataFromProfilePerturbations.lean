/- Reading edition
Shows how to weaken the exponent in profile perturbation data, transfer integer shift
witnesses, and construct cap data under the band approximation hypothesis.
-/

module
public import P.ZeroEstimates.S.SphereCapFiltrationAndPairingBounds
public import P.ZeroEstimates.Q.QuantitativeMainBoundComponents
public import P.ZeroEstimates.S.SmallSetIntegerShiftWitness
public import P.ZeroEstimates.E.EndomorphismOrderFiltrationBound
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence
public import P.ZeroEstimates.I.IntegerLiftShiftExceptionBound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FrobeniusStep

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

theorem one_le_beta_mul_T2 (width_params_exist : w.HasBalancedWitness c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans width_params_exist.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) (h : c' ≤ c) (hOneLeBetaT6 : 1 ≤ g.β * sc.T) :
    ProfilePerturbationData w sc g c' σ₀ σ₁ bound12 indexType2 N AlgNumbers :=
  { transfer16 with
    qBounds := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans hOneLeBetaT6) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT6 h
        have h2 := (transfer16.qBounds γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (AlgNumbers γ)], (transfer16.qBounds γ).2⟩
    cardBounds := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.hundred_le_T]) h)
        (Nat.cast_nonneg _)).trans transfer16.cardBounds.1, transfer16.cardBounds.2⟩ }

def ofMono (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) (h : c' ≤ c) (hOneLeBetaT6 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (FrobeniusProjectiveFiltration : IntegerShiftWitness (mono transfer16 h hOneLeBetaT6) F) : IntegerShiftWitness transfer16 F :=
  { FrobeniusProjectiveFiltration with }

end FrobeniusStep

theorem exists_shift_data_threshold (hH : BandApproximantExists L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2]
      [DecidableEq indexType2] (N : ℕ) [NeZero N] (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (transfer16 : ProfilePerturbationData w sc g c σ₀ Unit bound12 indexType2 N AlgNumbers) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : Place2 L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → transfer16.UnitIntervalModel lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (transfer16.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → transfer16.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p,
      D.transfer16 = transfer16 ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := exists_integerShiftWitness hH
  obtain ⟨c₃, hc₃⟩ := UniformConstants.exists_transvection_lift_error_small (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g width_params_exist σ₀ _ _ bound12 indexType2 _ _ _ _ N _ AlgNumbers _ transfer16 F hF p lo hi hBetaLeLo hlh hhi hJoin C _ _ hDivBound c₀ ul hUl2
    hcard hCAux3 hinj hneg hUl
  have hThousandLeC : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have hC1Le : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hCThreeLeC : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hOneLeBetaT6 : 1 ≤ g.β * sc.T := FrobeniusStep.one_le_beta_mul_T2 width_params_exist
  let FrobeniusProjectiveFiltration : IntegerShiftWitness transfer16 F := FrobeniusStep.ofMono transfer16 hC1Le hOneLeBetaT6
    (hc₁ w sc g (Setup2.HasBalancedWitness.mono w hC1Le width_params_exist) σ₀ Unit bound12 indexType2 N AlgNumbers (FrobeniusStep.mono transfer16 hC1Le hOneLeBetaT6) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', transfer16.τ • ul v ≠ ((FrobeniusProjectiveFiltration.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (FrobeniusProjectiveFiltration.cN_bounds v').2; omega)
  have hApplyCThree := fun v => hc₃ c hCThreeLeC w sc g width_params_exist σ₀ Unit bound12 indexType2 N AlgNumbers transfer16 (ul v) (hUl v)
  have hDistLe : ∀ v q, (w.res p).filtrationDefect FrobeniusProjectiveFiltration.D.supportFiltration ((p.1.ι (transfer16.τ • ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    endomorphismOrder_le_beta_sq_pow FrobeniusProjectiveFiltration hThousandLeC width_params_exist p hCAux3 ul hinj hoff hUl hApplyCThree hBetaLeLo hlh hhi hJoin hDivBound v q
  exact ⟨⟨transfer16, width_params_exist, hThousandLeC, F, FrobeniusProjectiveFiltration, lo, hi, hBetaLeLo, hlh, hhi, hJoin, hDivBound, c₀, ul, hUl2, hcard, hCAux3, hinj, hoff,
    hUl, hDistLe⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZeroEstimates.Field.Quantitative2.LowerBound
