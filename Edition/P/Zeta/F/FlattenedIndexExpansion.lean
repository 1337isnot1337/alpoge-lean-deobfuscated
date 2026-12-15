/- Reading edition
Transfers a local product expansion over nested product indices to one over a single
flattened finite index, and shows the corresponding weighted sum scales by exactly N3N4.
-/

module

public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.S.SegmentOutputIndexing
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.S.ShiftedWeightStageConstruction
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.SegmentReindex

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.IntegralDifferentialLift ZetaTheory.SieveParams.towerOutputBound

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

theorem expansion_of_flattened_index {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) {D R o ε : ℝ}
    (s : HasLocalProductExpansion w sc h η
      (fun p : Fin N₄ × (((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) =>
        MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) p.2.1)
      (fun p => 2 ^ F (p.2.1.2 : ℕ)) D R o ε) :
    Nonempty (HasLocalProductExpansion w sc h η
      (MatrixExpBound.shiftedWeightSystem r fun t : Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => IndexSize.segmentOutput η β r h₀ t.1)
      (MatrixExpBound.dyadicModulus r F) D R o ε) := by
  classical
  obtain ⟨eK⟩ : Nonempty (((Φ × Fin N₂) × Fin N₃) × Fin N₄ ≃ Fin (Fintype.card Φ * N₂ * N₃ * N₄)) :=
    ⟨((((((Fintype.equivFin Φ).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin N₃))).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin N₄))).trans finProdFinEquiv⟩
  obtain ⟨s', -⟩ := reindex_expansion_with_dominance
    ({ toFun := fun a => ((eK.symm a.1.2).2, (((a.1.1, (eK.symm a.1.2).1.1), a.2), (eK.symm a.1.2).1.2))
       invFun := fun p => ((p.2.1.1.1, eK ((p.2.1.1.2, p.2.2), p.1)), p.2.1.2)
       left_inv := fun a => by simp
       right_inv := fun p => by simp } :
      (Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1) ≃
        Fin N₄ × (((Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) s
  obtain ⟨s'', -⟩ := HasLocalProductExpansion.congr_weights_preserving_y
    (P' := MatrixExpBound.shiftedWeightSystem r fun t : Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => IndexSize.segmentOutput η β r h₀ t.1) (funext fun a => rfl) s'
  exact ⟨s''⟩

theorem sum_wt_flatten_eq_mul {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) :
    ∑ α : (Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1),
        WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) =>
          IndexSize.segmentOutput η β r h₀ t.1) α) η r 0 (MatrixExpBound.topScaleIndex η) * (F α.2 : ℝ) =
      (N₃ * N₄ : ℝ) * ∑ α : (Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t : Fin (IndexSize.segmentCount β r h₀) × (Φ × Fin N₂) => IndexSize.segmentOutput η β r h₀ t.1) α) η r 0
          (MatrixExpBound.topScaleIndex η) * (F α.2 : ℝ) := by
  classical
  have key : ∀ (Λ' : Type) [Fintype Λ'] (G : Fin (IndexSize.segmentCount β r h₀) → Fin (r + 1) → ℝ),
      ∑ a : (Fin (IndexSize.segmentCount β r h₀) × Λ') × Fin (r + 1), G a.1.1 a.2 = (Fintype.card Λ' : ℝ) * ∑ t, ∑ l, G t l := by
    intro Λ' _ G
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h1 := key (Fin (Fintype.card Φ * N₂ * N₃ * N₄)) (fun (t : Fin (IndexSize.segmentCount β r h₀)) (l : Fin (r + 1)) => WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t' : Fin (IndexSize.segmentCount β r h₀) => IndexSize.segmentOutput η β r h₀ t') (t, l)) η r 0 (MatrixExpBound.topScaleIndex η) * (F l : ℝ))
  have h2 := key (Φ × Fin N₂) (fun (t : Fin (IndexSize.segmentCount β r h₀)) (l : Fin (r + 1)) => WeightSystem.wt (MatrixExpBound.shiftedWeightSystem r (fun t' : Fin (IndexSize.segmentCount β r h₀) => IndexSize.segmentOutput η β r h₀ t') (t, l)) η r 0 (MatrixExpBound.topScaleIndex η) * (F l : ℝ))
  refine Eq.trans h1 (Eq.trans ?_ (congrArg (fun z => (N₃ * N₄ : ℝ) * z) h2).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end ZetaTheory.SieveParams.Sieve.SegmentReindex
