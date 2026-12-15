/- Reading edition
Defines the joint family indexed by κ⊕κ that combines two indexed families of variables.
It proves that this joint family is mutually independent when the second family is
nondegenerate and independent of the base, and the first is determined by the base and
mutually independent.
-/

module
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZeroEstimates.Field.Quantitative2.CoordinateIndependence
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def sumElimFamily {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, SampleDomain → Γ α) (V : ∀ α, SampleDomain → Θ α) :
    ∀ j : κ ⊕ κ, SampleDomain → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

theorem mutuallyIndep_sumElim {Γ₁ : Type} {W₁ : SampleDomain → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, SampleDomain → Θ α} (hV : Uniform2 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, SampleDomain → Γ α} (hE : ∀ α, determinedBy (E α) W₁)
    (hIndep46 : mutuallyIndep E) : mutuallyIndep (sumElimFamily E V) := by
  obtain ⟨hVSpec, -⟩ := nondegenerate_family_iff.mp hV
  have hIndepVE : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact hIndep46.1 α
    | inr α => exact (hVSpec α).1
  · have hJointEventEq : (fun ω => ∀ j, sumElimFamily E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      apply propext
      constructor
      · intro h
        exact ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩
      · rintro ⟨h1, h2⟩ j
        cases j with
        | inl α => exact congrFun h2 α
        | inr α => exact congrFun h1 α
    have hEEventMeasure : prob (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, prob (fun ω => E α ω = c (.inl α)) := by
      rw [← hIndep46.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have hVEventMeasure : prob (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, prob (fun ω => V α ω = c (.inr α)) := by
      have hVCoordUniform : ∀ α, prob (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (hVSpec α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => hVCoordUniform α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show prob (fun ω => ∀ j, sumElimFamily E V j ω = c j) = ∏ j, prob (fun ω => sumElimFamily E V j ω = c j)
    rw [hJointEventEq, hIndepVE.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, hVEventMeasure, hEEventMeasure, mul_comm]
    rfl

end ZeroEstimates.Field.Quantitative2.CoordinateIndependence
