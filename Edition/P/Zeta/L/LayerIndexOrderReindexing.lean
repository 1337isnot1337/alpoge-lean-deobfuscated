/- Reading edition
Reindexes between an index-set-first and layer-first product and shows that valuation
domination is preserved when the stacked object is pulled back along that reindexing.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.E.EquivalenceReindexingTransport
public import P.Zeta.G.GradedStackReindexing

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.ProductReindex

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

def swapBoxEquiv (N : ℕ) (τ : Type) (q : ℕ) : (∀ _k : τ × Fin N, ZMod q) ≃ (Box fun _ : Fin N × τ => q) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def reindexedStack {w : Setup2} (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    (y : StructuralData w (Box fun _ : τ => q)) : StructuralData w (∀ _k : τ × Fin N, ZMod q) :=
  TransferCertificate.comap2 (swapBoxEquiv N τ q) (TransferCertificate.uniform_fibers_equiv (swapBoxEquiv N τ q)) (replicateFamily N y)

theorem dominates_valuation_comap_swap {w : Setup2} {sc : InfiniteDepthScaling} {N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    {p : τ → ℕ → ℝ → ℝ≥0} {y : StructuralData w (Box fun _ : Fin N × τ => q)} {lo U δ : ℝ}
    (h : PrimePowerApproximation.UniformStackApproximation sc (fun k : Fin N × τ => p k.2) y lo U δ) :
    PrimePowerApproximation.UniformStackApproximation sc (fun k : τ × Fin N => p k.1) (TransferCertificate.comap2 (swapBoxEquiv N τ q) (TransferCertificate.uniform_fibers_equiv _) y) lo U δ := by
  intro Q _ hQ hQAux J
  have hi := h (fun k : Fin N × τ => Q (k.2, k.1)) (fun k => hQ (k.2, k.1)) (fun k => hQAux (k.2, k.1))
    (fun k => J (k.2, k.1))
  have hcard : (Fintype.card (Fin N × τ) : ℝ) = Fintype.card (τ × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hcard] at hi
  let f : (∀ k : τ × Fin N, ZMod (Q k)) ≃ (∀ k : Fin N × τ, ZMod (Q (k.2, k.1))) :=
    { toFun := fun a k => a (k.2, k.1)
      invFun := fun b k => b (k.2, k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl := EquivalenceReindexing.le_comap_of_equiv (act := liftAdd) (act' := liftAdd) f (swapBoxEquiv N τ q) (fun _ _ => rfl) hi
  refine EquivalenceReindexing.le_congr_left (fun A hA => ?_) hl
  exact StackReindexing.stack_eval_reindex (Equiv.prodComm τ (Fin N)) (fun k => (J k).toRationalApproximantFamily.toStructuralData) A hA

end ZetaTheory.DefectVanishesOn.GridAssembly.ProductReindex
