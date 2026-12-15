/- Reading edition
Shows that the graded family continuity estimate persists when S increases and under
modulus changes with an increase of 20 in Λ.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.AsymptoticModulusStability
import P.Zeta.P.PathApproximationStability
import P.Zeta.R.RestrictionAndModulusTransferBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

theorem asymp_monotone_mono_scale {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {S S' Λ e : ℝ} (h : AsympMonotone y S Λ e) (hΛ : 0 ≤ Λ)
    (hS : S ≤ S') : AsympMonotone y S' Λ e := by
  intro X X' hX hX' τ h0 h1 hpr
  refine (h X X' hX hX' τ h0 h1 hpr).trans ?_
  unfold hKBound6
  gcongr

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem asymp_monotone_change_modulus {θ : ℝ≥0} (hθ : θ ≤ 1) {y : StructuralData w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : AsympMonotone y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    AsympMonotone (changeModulus θ q' y) S (Λ + 20) e := by
  have hCastNeZero : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [ModulusTransfer.card_pi_zmod_eq_prod, Real.log_prod (hCastNeZero q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [ModulusTransfer.card_pi_zmod_eq_prod, Real.log_prod (hCastNeZero q')]
    exact hq'
  have hpre : liftModulusFamily θ q' y = reweight θ Prod.snd
      (comap2 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => liftAdd a.1 a.2)
        (ModulusTransfer.balanced_residue_add q') y) := rfl
  have h1 : AsympMonotone (liftModulusFamily θ q' y) S (Λ + 2 * θ) e := by
    rw [hpre]
    exact asympMonotone_reweight θ Prod.snd hc' (asympMonotone_comap _ h)
  have h2 : AsympMonotone (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y)) S
      (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    asympMonotone_zeroSet 2 (asympMonotone_reweight 2 Prod.snd hc' (asympMonotone_reweight 2 Prod.fst hc h1))
  refine asympMonotone_mono (asympMonotone_push h2) ?_ le_rfl
  have hThetaRealLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

end ZetaTheory.TransferCertificate
