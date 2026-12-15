/- Reading edition
Combines conjugate residue approximation errors with an integer lift error to bound the
shifted family's approximation error by 2ε + δ.
-/

module
public import P.AuxiliaryBounds.D.DistinguishedCoordinateTransvections

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)] (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers)

private theorem measure_nonneg2 (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg

theorem conjugatesNearResidues_shift (P : Nat.Primes) (n : ℕ) {ε δ : ℝ} (v : ℤ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : w.conjugatesNearResidues P n ε E frame4.V)
    (hδ : prob (fun o => w.galoisIntegerLift 1 (shiftedX frame4 v) o ≠ w.galoisIntegerLift 1 frame4.X o + (v : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o) ≤ δ) :
    w.conjugatesNearResidues P n (2 * ε + δ) (shiftDistinguishedCoordinate frame4 E (v : ZMod ((P : ℕ) ^ n))) fun α => w.galoisIntegerLift 1 (extendWithShiftedX frame4 v α) := by
  set s : ZMod ((P : ℕ) ^ n) := (v : ZMod ((P : ℕ) ^ n)) with hs
  let e : (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => Option.elim i.1 (f i + s * f (some (.inr frame4.j), i.2)) fun _ => f i
      invFun := fun f i => Option.elim i.1 (f i - s * f (some (.inr frame4.j), i.2)) fun _ => f i
      left_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp
      right_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp }
  refine ⟨?_, ?_⟩
  · convert Locality.nondegenerate_comp_equiv hE.1 e
    all_goals first | rfl | (classical exact inferInstance)
  · rintro (_ | γ) τ'
    · have hA := hE.2 none τ'
      have hB := hE.2 (some (.inr frame4.j)) τ'
      have hsub : ∀ o, shiftDistinguishedCoordinate frame4 E s (none, τ') o ≠ w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 (extendWithShiftedX frame4 v none) o) →
          (E (none, τ') o ≠ w.primePowerReduction P n (τ' • frame4.V none o) ∨
            E (some (.inr frame4.j), τ') o ≠ w.primePowerReduction P n (τ' • frame4.V (some (.inr frame4.j)) o)) ∨
          w.galoisIntegerLift 1 (shiftedX frame4 v) o ≠ w.galoisIntegerLift 1 frame4.X o + (v : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o := by
        intro o h
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h
        show E (none, τ') o + s * E (some (.inr frame4.j), τ') o = w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 (shiftedX frame4 v) o)
        have hTauFixesV : τ' • ((v : 𝓞 L)) = (v : 𝓞 L) := by
          first
            | (rw [← zsmul_one, smul_comm, smul_one])
            | simp
        rw [h3, h1, h2, smul_add, smul_mul', map_add, hTauFixesV]
        congr 1
        rw [hs, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
        rfl
      have hENonneg : 0 ≤ ε := le_trans (measure_nonneg2 _) hA
      calc prob (fun o => shiftDistinguishedCoordinate frame4 E s (none, τ') o ≠ w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 (extendWithShiftedX frame4 v none) o))
          ≤ prob (fun o => (E (none, τ') o ≠ w.primePowerReduction P n (τ' • frame4.V none o) ∨
              E (some (.inr frame4.j), τ') o ≠ w.primePowerReduction P n (τ' • frame4.V (some (.inr frame4.j)) o)) ∨
              w.galoisIntegerLift 1 (shiftedX frame4 v) o ≠ w.galoisIntegerLift 1 frame4.X o + (v : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o) :=
            measureReal_mono (fun o h => hsub o h)
        _ ≤ prob (fun o => E (none, τ') o ≠ w.primePowerReduction P n (τ' • frame4.V none o)) +
              prob (fun o => E (some (.inr frame4.j), τ') o ≠ w.primePowerReduction P n (τ' • frame4.V (some (.inr frame4.j)) o)) +
              prob (fun o => w.galoisIntegerLift 1 (shiftedX frame4 v) o ≠ w.galoisIntegerLift 1 frame4.X o + (v : 𝓞 L) * w.galoisIntegerLift 1 (frame4.U (.inr frame4.j)) o) := by
            refine le_trans (measureReal_union_le _ _) ?_
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 2 * ε + δ := by linarith
    · have hA := hE.2 (some γ) τ'
      have hDeltaNonneg : 0 ≤ δ := le_trans (measure_nonneg2 _) hδ
      have hENonneg : 0 ≤ ε := le_trans (measure_nonneg2 _) hA
      have heq : (fun o => shiftDistinguishedCoordinate frame4 E s (some γ, τ') o ≠ w.primePowerReduction P n (τ' • w.galoisIntegerLift 1 (extendWithShiftedX frame4 v (some γ)) o)) =
          fun o => E (some γ, τ') o ≠ w.primePowerReduction P n (τ' • frame4.V (some γ) o) := rfl
      rw [heq]
      linarith

end ZeroEstimates.Field.Quantitative2.DistinguishedCoordinateShift
