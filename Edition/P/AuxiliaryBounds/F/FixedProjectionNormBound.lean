/- Reading edition
Shows the norm of the fixed projection of a point is at most its residue-reduced distance
to any point lying in the fixed polar set.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem small (p : Place2 L) (y : h.W.M.F) (n : (h.A.res p.1.P).M.F) (hn : InFixedPolar n) :
    norm2 (fixedProj y) ≤ dist (h.restrictValue p y) n := by
  have hK := globally_fixed_closed_subcone (X := h.W.M.F)
  have hK' := globally_fixed_closed_subcone (X := (h.A.res p.1.P).M.F)
  have hpc := subcone_projection_estimates hK.1 hK.2 y
  have hθ : GloballyFixed (fixedProj y) := hpc.1
  have hinv : GloballyFixed (h.restrictValue p (fixedProj y)) := fun g => by
    rw [EquivariantModel.smul_eq_actOn, ← h.reduce_action, ← EquivariantModel.smul_eq_actOn, hθ g]
  have hny := (h.degree_reduce p y).2
  have hProjSpec := (h.degree_reduce p (fixedProj y)).2
  have hd := h.lipschitz_reduce p y (fixedProj y)
  have h2 : pairing2 y (fixedProj y) ≤ pairing2 (h.restrictValue p y) (h.restrictValue p (fixedProj y)) := by
    unfold pairing2
    rw [hny, hProjSpec]
    have := pow_le_pow_left₀ dist_nonneg hd 2
    linarith
  have h1 : pairing2 y (fixedProj y) = norm2 (fixedProj y) ^ 2 := hpc.2.1
  have hGramLe := subcone_projection_estimates hK'.1 hK'.2 (h.restrictValue p y)
  have h3 : pairing2 (h.restrictValue p y) (h.restrictValue p (fixedProj y)) ≤ pairing2 (fixedProj (h.restrictValue p y)) (h.restrictValue p (fixedProj y)) :=
    hGramLe.2.2.1 _ hinv
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, pairing2 a b ≤ norm2 a * norm2 b := fun a b => by
    have hab : |norm2 a - norm2 b| ≤ dist a b := abs_dist_sub_le a b 0
    have hsq : (norm2 a - norm2 b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold pairing2
    nlinarith
  have h5 : norm2 (fixedProj (h.restrictValue p y)) ≤ dist (h.restrictValue p y) n := by
    have hProjZero : fixedProj n = 0 := (fixed_polar_iff_fixed_proj_eq_zero n).1 hn
    have hl := (CompleteCATZeroSpace.lipschitz_proj (hK'.1.closed_convex_nonempty hK'.2)).dist_le_mul (h.restrictValue p y) n
    simp only [NNReal.coe_one, one_mul] at hl
    calc norm2 (fixedProj (h.restrictValue p y)) = dist (fixedProj (h.restrictValue p y)) (fixedProj n) := by rw [hProjZero]; rfl
      _ ≤ dist (h.restrictValue p y) n := hl
  have ha : 0 ≤ norm2 (fixedProj y) := dist_nonneg
  have hb : 0 ≤ norm2 (fixedProj (h.restrictValue p y)) := dist_nonneg
  have hNormSqLe : norm2 (fixedProj y) ^ 2 ≤ norm2 (fixedProj (h.restrictValue p y)) * norm2 (fixedProj y) := by
    have := h4 (fixedProj (h.restrictValue p y)) (h.restrictValue p (fixedProj y))
    rw [hProjSpec] at this
    linarith
  have hle : norm2 (fixedProj y) ≤ norm2 (fixedProj (h.restrictValue p y)) := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact hle.trans h5

end LocalExpansionData

end ZeroEstimates.Field
