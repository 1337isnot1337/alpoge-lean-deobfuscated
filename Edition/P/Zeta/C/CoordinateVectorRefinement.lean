/- Reading edition
Proves uniformity, locality, independence, and determination facts for a uniform
triple. Given `Uniform2 (fun o => (X₀ o, D o, B' o))`, the pair of `B'` with
`residualShiftAct (X₀ o) (D o)` is uniform. The variables `X₀`, `D`, `B'`, and
`shiftModVector 1 (B' o) (X₀ o)` are local. The stated independence pairs hold,
and each of the shifted pair with `X₀` and the pair of `B'` with `X₀` determines
the other.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CoordinateRefinement

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem coordinateVectors {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → (CoordIndex2 κ m → ZMod N₁)) (B' : SampleDomain → ResidueBox (κ := κ) Q)
    (h : Uniform2 (fun o => (X₀ o, D o, B' o))) :
    Uniform2 (pair2 B' (fun o => residualShiftAct (X₀ o) (D o))) ∧
    Loc X₀ ∧ Loc D ∧ Loc B' ∧ Loc (fun o => shiftModVector 1 (B' o) (X₀ o)) ∧
    Indep (pair2 X₀ D) B' ∧ Indep X₀ (pair2 (fun o => shiftModVector 1 (B' o) (X₀ o)) D) ∧
    determinedBy (pair2 (fun o => shiftModVector 1 (B' o) (X₀ o)) X₀) (pair2 B' X₀) ∧
    determinedBy (pair2 B' X₀) (pair2 (fun o => shiftModVector 1 (B' o) (X₀ o)) X₀) := by
  classical
  have hL : Loc (fun o => (X₀ o, D o, B' o)) := h.1
  have hNegAfterPos : ∀ (b : ResidueBox (κ := κ) Q) (x : weightedSimplex 𝓔 N), shiftModVector (-1) (shiftModVector 1 b x) x = b := by
    intro b x
    funext α
    simp only [shiftModVector]
    push_cast
    ring
  have hPosAfterNeg : ∀ (b : ResidueBox (κ := κ) Q) (x : weightedSimplex 𝓔 N), shiftModVector 1 (shiftModVector (-1) b x) x = b := by
    intro b x
    funext α
    simp only [shiftModVector]
    push_cast
    ring
  let e₁ : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) × ResidueBox (κ := κ) Q ≃
      (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) × (CoordIndex2 κ m → ZMod N₁) :=
    { toFun := fun p => ((p.2.2, residualShiftAct p.1 p.2.1), p.2.1)
      invFun := fun q => ((q.1.2.1, fun α => q.1.2.2 α - ((q.2 α).val : ZMod N)), q.2, q.1.1)
      left_inv := by
        rintro ⟨⟨e, r⟩, d, b⟩
        show ((e, fun α => r α + ((d α).val : ZMod N) - ((d α).val : ZMod N)), d, b) = ((e, r), d, b)
        simp only [add_sub_cancel_right]
      right_inv := by
        rintro ⟨⟨b, ⟨e, r⟩⟩, d⟩
        show ((b, (e, fun α => r α - ((d α).val : ZMod N) + ((d α).val : ZMod N))), d) = ((b, (e, r)), d)
        simp only [sub_add_cancel] }
  have h1 : Uniform2 (pair2 (pair2 B' (fun o => residualShiftAct (X₀ o) (D o))) D) := nondegenerate_comp_equiv h e₁
  let e₂ : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) × ResidueBox (κ := κ) Q ≃
      weightedSimplex 𝓔 N × ResidueBox (κ := κ) Q × (CoordIndex2 κ m → ZMod N₁) :=
    { toFun := fun p => (p.1, shiftModVector 1 p.2.2 p.1, p.2.1)
      invFun := fun q => (q.1, q.2.2, shiftModVector (-1) q.2.1 q.1)
      left_inv := by
        rintro ⟨x, d, b⟩
        show (x, d, shiftModVector (-1) (shiftModVector 1 b x) x) = (x, d, b)
        rw [hNegAfterPos]
      right_inv := by
        rintro ⟨x, c, d⟩
        show (x, shiftModVector 1 (shiftModVector (-1) c x) x, d) = (x, c, d)
        rw [hPosAfterNeg] }
  have h2 : Uniform2 (pair2 X₀ (pair2 (fun o => shiftModVector 1 (B' o) (X₀ o)) D)) := nondegenerate_comp_equiv h e₂
  have h3 : Uniform2 (pair2 (pair2 X₀ D) B') := nondegenerate_comp_equiv h (Equiv.prodAssoc _ _ _).symm
  refine ⟨nondegenerate_fst_of_pair h1, Loc.of_determined hL (fun _ _ hh => congrArg Prod.fst hh),
    Loc.of_determined hL (fun _ _ hh => congrArg (fun p => p.2.1) hh),
    Loc.of_determined hL (fun _ _ hh => congrArg (fun p => p.2.2) hh),
    Loc.of_determined hL (fun _ _ hh => congrArg (fun p => shiftModVector 1 p.2.2 p.1) hh),
    (nondegenerate_pair_iff.1 h3).2.2, (nondegenerate_pair_iff.1 h2).2.2, ?_, ?_⟩
  · intro ω ω' hh
    simp only [pair2, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [hh.1, hh.2], hh.2⟩
  · intro ω ω' hh
    simp only [pair2, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, hh.2⟩
    rw [← hNegAfterPos (B' ω) (X₀ ω), hh.1, hh.2, hNegAfterPos]

end ZetaTheory.Filter.CoordinateRefinement
