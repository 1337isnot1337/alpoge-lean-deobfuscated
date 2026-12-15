/- Reading edition
Bounds by T⁻⁹⁰¹ the probability that the Galois integer lift of a transvected vector
differs from the lifted vector plus v times the lifted perturbation, for v ≤ P ≤ T.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.S.ShiftedLiftErrorProbability

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.PerturbationTransfer
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

theorem prob_transvection_lift_ne_le (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (hWitness : v ≤ P) :
    prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 frame4.X (fun o => ((v : ℤ) : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o)) o ≠
      w.galoisIntegerLift 1 frame4.X o + ((v : ℤ) : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hv' : |((v : ℤ))| ≤ ((P : ℕ) : ℤ) + 2 := by
    rw [abs_of_nonneg (by positivity)]
    omega
  refine (DistinguishedCoordinateShift.shifted_integer_lift_error_le frame4 (v : ℤ) hv').trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := frame4.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hP2 : (P : ℝ) + 2 ≤ 2 * sc.T := by linarith
  have hN := frame4.scale_bounds2.1
  have hc' : 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T ^ c := by
    calc 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T * sc.T ^ 2 * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 904 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hTPowPos : (0 : ℝ) < sc.T ^ 901 := by positivity
  rw [div_le_iff₀ hNPos, inv_mul_eq_div, le_div_iff₀ hTPowPos]
  push_cast
  have hQ : (0 : ℝ) ≤ AlgNumbers (.inr frame4.j) := Nat.cast_nonneg _
  calc (Fintype.card w.D : ℝ) * ((P + 2) * AlgNumbers (.inr frame4.j)) * sc.T ^ 901
        = ((Fintype.card w.D : ℝ) * (P + 2)) * sc.T ^ 901 * AlgNumbers (.inr frame4.j) := by ring
    _ ≤ (sc.T * (2 * sc.T)) * sc.T ^ 901 * AlgNumbers (.inr frame4.j) := by gcongr
    _ = 2 * sc.T ^ 2 * sc.T ^ 901 * AlgNumbers (.inr frame4.j) := by ring
    _ ≤ sc.T ^ c * AlgNumbers (.inr frame4.j) := by gcongr
    _ = AlgNumbers (.inr frame4.j) * sc.T ^ c := by ring
    _ ≤ N := hN

end ZeroEstimates.Field.Quantitative2.PerturbationTransfer
