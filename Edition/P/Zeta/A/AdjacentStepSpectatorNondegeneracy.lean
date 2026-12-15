/- Reading edition
Proves joint nondegeneracy of the active variable, spectator tuple, and successor
variable, and deduces joint nondegeneracy of the combined non-active variable family.
-/

module

public import P.Zeta.A.AdjacentStepIndexDecomposition
import P.Zeta.N.NondegeneracyTransferBySameFibers

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

theorem nondegenerate_step_triple (F : E.DescentStepData) {k : ℕ} (hk : k < F.r) :
    Uniform2 fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω) := by
  have hk' : k < F.S.r := by rw [F.r_eq]; exact hk
  have hfr := F.X.nondegenerate_prefix_suffix k hk'.le
  have hp : Uniform2 (pair2 (fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω)) F.X.U) := by
    refine nondegenerate_of_same_fibers hfr (fun ω ω' => ?_) ?_
    · simp only [pair2, T₀, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hU⟩
        refine ⟨⟨by simpa using congrFun h2 ⟨0, by omega⟩, ⟨h1, funext fun i => congrFun h2 ⟨i + 2, by omega⟩⟩,
          congrFun h2 ⟨1, by omega⟩⟩, hU⟩
      · rintro ⟨⟨h0, ⟨h1, hh⟩, hPointwise⟩, hU⟩
        refine ⟨h1, funext fun i => ?_, hU⟩
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simpa using h0
        | 1, _ => exact hPointwise
        | i + 2, hi => exact congrFun hh ⟨i, by omega⟩
    · have e1 : (∏ x : Fin (F.S.r + 1 - k), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + (x : ℕ))))) =
          (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N k))) * (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + 1)))) *
            ∏ x : Fin (F.S.r - k - 1), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + ((x : ℕ) + 2)))) := by
        rw [show F.S.r + 1 - k = F.S.r - k - 1 + 2 by omega, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, add_zero, zero_add, Nat.reduceAdd, add_assoc]
        ring
      simp only [Fintype.card_prod, Fintype.card_pi, SpecTuple]
      rw [e1]
      ring
  exact Locality.nondegenerate_fst_of_pair hp

theorem nondegenerate_remaining_family (F : E.DescentStepData) {k : ℕ} (hk : k < F.r) : Uniform2 fun ω γ => remainingFamily F k γ ω := by
  have h2 : Uniform2 (pair2 (T₀ F k) (F.X.X (k + 1))) :=
    Locality.nondegenerate_snd_of_pair (E := F.X.X k) (nondegenerate_step_triple F hk)
  refine nondegenerate_of_same_fibers h2 (fun ω ω' => ?_) ?_
  · simp only [pair2, T₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext γ
      rcases γ with (i | i) | u
      · rw [congrFun (otherVar_inl_inl F k i) ω, congrFun (otherVar_inl_inl F k i) ω']; exact congrFun ha i
      · rw [congrFun (otherVar_inl_inr F k i) ω, congrFun (otherVar_inl_inr F k i) ω']; exact congrFun hb i
      · rw [congrFun (otherVar_inr F k) ω, congrFun (otherVar_inr F k) ω']; exact hc
    · intro h
      refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · have := congrFun h (.inl (.inl i))
        rw [congrFun (otherVar_inl_inl F k i) ω, congrFun (otherVar_inl_inl F k i) ω'] at this
        exact this
      · have := congrFun h (.inl (.inr i))
        rw [congrFun (otherVar_inl_inr F k i) ω, congrFun (otherVar_inl_inr F k i) ω'] at this
        exact this
      · have := congrFun h (.inr ())
        rw [congrFun (otherVar_inr F k) ω, congrFun (otherVar_inr F k) ω'] at this
        exact this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_unique, SpecTuple]
    rfl

end ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep

end
