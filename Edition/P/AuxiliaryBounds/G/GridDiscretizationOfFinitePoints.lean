/- Reading edition
Shows that a finite point bounded by R can be replaced by a grid-bounded point at mesh δ
and radius R+2δ. The new point keeps its support, does not increase in height and moves by
at most 2δ.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.Auxiliary.G.GridBoundedFiltrations
import P.Auxiliary.U.UltraproductFiltrationLimitClosure
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace GridDiscretization
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_gridBounded_approx {y : h.W.M.F} {R R' δ : ℝ} {I : Finset CoordSlot} (hδ : 0 < δ) (hy : h.isFiniteBasic y)
    (hR : IsBoundedBy y R) (hR' : R + 2 * δ ≤ R') (hI : SupportedOn I y) :
    ∃ w : h.W.M.F, h.isFiniteBasic w ∧ GridBounded w δ R' ∧ SupportedOn I w ∧ h.negativeDegreeIntegral w ≤ h.negativeDegreeIntegral y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.exists_dyadic_approx hy hδ
  have hm : mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  have hW : y.SupportedIn R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := Filtration2.discretize_translate hδ hW hθ
  have hfin : h.isFiniteBasic ((y.discretize δ θ hδ).translate2 (-θ)) := by
    simpa using h.isFiniteBasic_smul_translate 1 (-θ) (h.isFiniteBasic_discretize hδ hy)
  refine ⟨(y.discretize δ θ hδ).translate2 (-θ), hfin, hM.mono_radius hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.smul_eq_actOn] at e ⊢
    rw [h.W.actOn_shift]
    congr 1
    ext1
    funext a
    rw [h.W.actOn_step, Filtration2.step_discretize, ← h.W.actOn_step, e]
  · have e := h.height_smul_translate 1 (-θ) (y.discretize δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := Ultralimit3.dist_translate_le (y.discretize δ θ hδ) (-θ) 0
    have d2 := Filtration2.dist_discretize_le hδ y (θ := θ)
    rw [Filtration2.translate_zero, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.discretize δ θ hδ).translate2 (-θ)) (y.discretize δ θ hδ) y
    rw [dist_comm (y.discretize δ θ hδ) y] at this
    have hAbsNegThetaSubZeroLeDelta : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end GridDiscretization

end ZeroEstimates.Field
