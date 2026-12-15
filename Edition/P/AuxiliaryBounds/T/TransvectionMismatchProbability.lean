/- Reading edition
Shows that, for a good configuration, the probability that the residue lift of a
transvected row differs from the sum of the original lift and the added lift is at most
τ/4.
-/

module

public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.S.SphereCapTransvectionRenaming
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prob_transvect_ne_sum_le {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) (α : κ) :
    prob (fun o => residueLiftMap p (transvectSelectedRows w X pos W (pos α)) o ≠ residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) ≤ sc.τ / 4 := by
  have hc : transvectSelectedRows w X pos W (pos α) = w.shiftByIntegralVector 1 (X (pos α)) (w.galoisIntegerLift 1 (W α)) := by
    unfold transvectSelectedRows
    split_ifs with h
    · rw [show h.choose = α from hG.inj h.choose_spec]
    · exact absurd ⟨α, rfl⟩ h
  have hPairXWNondeg : Uniform2 (pair2 (X (pos α)) (W α)) := by
    let f : ((∀ γ, ResidueVector w.D (AlgNumbers γ)) × (κ → ResidueVector w.D ω)) →+ ResidueVector w.D (AlgNumbers (pos α)) × ResidueVector w.D ω :=
      ((Pi.evalAddMonoidHom (fun γ => ResidueVector w.D (AlgNumbers γ)) (pos α)).comp (AddMonoidHom.fst _ _)).prod
        ((Pi.evalAddMonoidHom (fun _ : κ => ResidueVector w.D ω) α).comp (AddMonoidHom.snd _ _))
    have hf : Function.Surjective f := by
      rintro ⟨x, y⟩
      refine ⟨(Function.update 0 (pos α) x, Function.update 0 α y), ?_⟩
      simp [f]
    exact Uniform2.comp hG.nondegeneratePair (uniform_fibers_surjective_add_hom f hf)
  have hEstimateAtOne := TransvectionRenaming.prob_lift_transvection_ne_add_le w hPairXWNondeg 1
  simp only [Int.cast_one, one_mul, Int.natAbs_one, Nat.cast_one, mul_one] at hEstimateAtOne
  have hQ : (0 : ℝ) < AlgNumbers (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : (Fintype.card w.D : ℝ) * ω / AlgNumbers (pos α) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ hQ]
    have := hG.side α
    linarith only [this]
  refine le_trans ?_ (hEstimateAtOne.trans hb)
  unfold prob
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro he
  apply ho
  simp only [residueLiftMap, hc, he, map_add]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
