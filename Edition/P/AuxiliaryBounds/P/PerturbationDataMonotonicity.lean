/- Reading edition
Shows that profile perturbation data persists for smaller exponents when βT is at least
one, and constructs shifted data with prescribed parameters beyond a fixed threshold.
-/

module
public import P.AuxiliaryBounds.S.SphereCapLocalPairingEstimates
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.I.IntegerShiftWitnessExistence
public import P.AuxiliaryBounds.S.ShiftedUnitEndomorphismOrderBound
public import P.AuxiliaryBounds.F.FieldApproximationBoundTransport
public import P.AuxiliaryBounds.T.TransvectionLiftCarryBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ProfilePerturbationMono

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

theorem one_le_beta_mul_T2 (hGood14 : w.HasBalancedWitness c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hGood14.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) (h : c' ≤ c) (hOneLeBetaT12 : 1 ≤ g.β * sc.T) :
    ProfilePerturbationData w sc g c' σ₀ σ₁ Nodes Grid N AlgNumbers :=
  { frame4 with
    pow_bounds2 := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans hOneLeBetaT12) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT12 h
        have h2 := (frame4.pow_bounds2 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (AlgNumbers γ)], (frame4.pow_bounds2 γ).2⟩
    scale_bounds2 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.hundred_le_T]) h)
        (Nat.cast_nonneg _)).trans frame4.scale_bounds2.1, frame4.scale_bounds2.2⟩ }

def ofMono (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) (h : c' ≤ c) (hOneLeBetaT12 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (FrobeniusProjectiveFiltration : IntegerShiftWitness (mono frame4 h hOneLeBetaT12) F) : IntegerShiftWitness frame4 F :=
  { FrobeniusProjectiveFiltration with }

end ProfilePerturbationMono

theorem exists_shift_data_threshold (hH : BandApproximantExists L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (Nodes Grid : Type) [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid]
      [DecidableEq Grid] (N : ℕ) [NeZero N] (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (frame4 : ProfilePerturbationData w sc g c σ₀ Unit Nodes Grid N AlgNumbers) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (p : Place2 L) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → frame4.IntervalBounds2 lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (frame4.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → frame4.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p,
      D.frame4 = frame4 ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := exists_integerShiftWitness hH
  obtain ⟨c₃, hc₃⟩ := TransvectionLift.exists_transvection_lift_error_small (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g hGood14 σ₀ _ _ Nodes Grid _ _ _ _ N _ AlgNumbers _ frame4 F hF p lo hi hBetaLeLo hlh hhi hJoin C _ _ hDivBound c₀ ul hUl
    hcard hCAux3 hinj hneg hulBound
  have hThousandLeC : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have hC1Le : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hCThreeLeC : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hOneLeBetaT12 : 1 ≤ g.β * sc.T := ProfilePerturbationMono.one_le_beta_mul_T2 hGood14
  let FrobeniusProjectiveFiltration : IntegerShiftWitness frame4 F := ProfilePerturbationMono.ofMono frame4 hC1Le hOneLeBetaT12
    (hc₁ w sc g (Setup2.HasBalancedWitness.mono w hC1Le hGood14) σ₀ Unit Nodes Grid N AlgNumbers (ProfilePerturbationMono.mono frame4 hC1Le hOneLeBetaT12) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', frame4.τ • ul v ≠ ((FrobeniusProjectiveFiltration.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (FrobeniusProjectiveFiltration.cN_bounds v').2; omega)
  have hApplyCThree := fun v => hc₃ c hCThreeLeC w sc g hGood14 σ₀ Unit Nodes Grid N AlgNumbers frame4 (ul v) (hulBound v)
  have hDistLe : ∀ v q, (w.res p).filtrationDefect FrobeniusProjectiveFiltration.D.supportFiltration ((p.1.ι (frame4.τ • ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    endomorphismOrder_le_beta_sq_pow FrobeniusProjectiveFiltration hThousandLeC hGood14 p hCAux3 ul hinj hoff hulBound hApplyCThree hBetaLeLo hlh hhi hJoin hDivBound v q
  exact ⟨⟨frame4, hGood14, hThousandLeC, F, FrobeniusProjectiveFiltration, lo, hi, hBetaLeLo, hlh, hhi, hJoin, hDivBound, c₀, ul, hUl, hcard, hCAux3, hinj, hoff,
    hulBound, hDistLe⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZeroEstimates.Field.Quantitative2.LowerBound
