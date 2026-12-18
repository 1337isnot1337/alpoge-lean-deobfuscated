/- Reading edition
Shows stacks over product indices equal nested stacks, computes √(Σ (e√c)²) as e√(Nc), and
proves the uniform stack approximation property survives replicating a family N times.
Warning: `dominatesValuation_replicate` states that preservation. No valuation
domination appears in its statement.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.S.StackedGradedFamilyActionBound
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

theorem stack_eval_curry {Γ : Fin N × σ → Type} [∀ p, Fintype (Γ p)] (G : ∀ p, StructuralData w (Γ p))
    (Z : SampleDomain → ∀ p, Γ p) (hDataZ : Uniform2 Z) :
    (StructuralData.stack G).Y Z = (StructuralData.stack fun i : Fin N => StructuralData.stack fun α : σ => G (i, α)).Y fun o i α => Z o (i, α) := by
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun p o => Z o p)).mp hDataZ
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hI (x := fun p => (G p).Y fun o => Z o p)
    fun p => ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((G p).mean _ (hU p)), (G p).fix _ (hU p)⟩
  show coneSum Finset.univ (fun p => (G p).Y fun o => Z o p) =
    coneSum Finset.univ fun i => coneSum Finset.univ fun α => (G (i, α)).Y fun o => Z o (i, α)
  have hswap := boxSum_comp_injective hK (fun p => (G p).Y fun o => Z o p) hmem
    (Prod.swap : σ × Fin N → Fin N × σ) Finset.univ fun i _ j _ h => Prod.swap_injective h
  rw [Finset.image_univ_of_surjective Prod.swap_surjective] at hswap
  exact hswap.symm.trans (boxSum_prod hK (fun k : σ × Fin N => (G k.swap).Y fun o => Z o k.swap)
    fun k => hmem _)

theorem sqrt_sum_const_sq3 (N c : ℕ) {e : ℝ} (h0 : 0 ≤ e * Real.sqrt c) :
    Real.sqrt (∑ _i : Fin N, (e * Real.sqrt c) ^ 2) = e * Real.sqrt ((N * c : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem dominatesValuation_replicate {sc : InfiniteDepthScaling} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : StructuralData w (Box q)}
    {lo U δ : ℝ} (hN1 : 1 ≤ N) (hA : PrimePowerApproximation.UniformStackApproximation sc p y lo U δ) :
    PrimePowerApproximation.UniformStackApproximation sc (fun r : Fin N × σ => p r.2) (replicateFamily N y) lo U δ := by
  intro Q _ hQ hQSpec J
  have hCardFinProd : (Fintype.card (Fin N × σ) : ℝ) = ((N * Fintype.card σ : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hi : ∀ i : Fin N, Le liftAdd (StructuralData.stack fun α => (J (i, α)).toRationalApproximantFamily.toStructuralData) y
      (δ * Real.sqrt (Fintype.card σ)) := fun i =>
    hA (fun α => Q (i, α)) (fun α => hQ (i, α)) (fun α => hQSpec (i, α)) fun α => J (i, α)
  have hpi := StackedActionBounds.le_stack hi
  refine ⟨fun d => (Equiv.addRight fun r => ((d r).val : ZMod (Q r))).bijective, ?_⟩
  intro A X hPairNondeg
  let e : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ i : Fin N, ∀ α : σ, ZMod (Q (i, α))) × (Fin N → Box q)) :=
    { toFun := fun V => (fun i α => V.1 (i, α), fun i α => V.2 (i, α))
      invFun := fun W => (fun r => W.1 r.1 r.2, fun r => W.2 r.1 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      (∀ i : Fin N, (∀ α : σ, ZMod (Q (i, α))) × Box q) :=
    { toFun := fun V i => (fun α => V.1 (i, α), fun α => V.2 (i, α))
      invFun := fun W => (fun r => (W r.1).1 r.2, fun r => (W r.1).2 r.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) ≃
      ((∀ r : Fin N × σ, ZMod (Q r)) × Box fun r : Fin N × σ => q r.2) :=
    { toFun := fun V => (V.1 + fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      invFun := fun V => (V.1 - fun r => ((V.2 r).val : ZMod (Q r)), V.2)
      left_inv := fun V => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun V => Prod.ext (sub_add_cancel _ _) rfl }
  have hANondeg : Uniform2 A := nondegenerate_fst_of_pair (E := A) (E' := X) hPairNondeg
  have hact : Uniform2 fun o => liftAdd (A o) (X o) := nondegenerate_fst_of_pair (E' := X) (nondegenerate_comp_equiv hPairNondeg g)
  have hComponentPairNondeg := ((nondegenerate_family_iff (E := fun i o => ((fun α => A o (i, α)), fun α => X o (i, α)))).mp
    (nondegenerate_comp_equiv hPairNondeg e₂)).1 ⟨0, hN1⟩
  have h0 : 0 ≤ δ * Real.sqrt (Fintype.card σ) := dist_nonneg.trans ((hi ⟨0, hN1⟩).2 _ _ hComponentPairNondeg)
  have key := hpi.2 (fun o i α => A o (i, α)) (fun o => unstackBox N (X o)) (nondegenerate_comp_equiv hPairNondeg e)
  rw [stack_eval_curry _ A hANondeg, stack_eval_curry _ (fun o => liftAdd (A o) (X o)) hact]
  exact key.trans_eq ((sqrt_sum_const_sq3 N _ h0).trans (by rw [hCardFinProd]))

end ZetaTheory.SieveParams.towerOutputBound
