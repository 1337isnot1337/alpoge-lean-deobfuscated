/- Reading edition
Shows bounded presentations are monotone in the size parameter, and combines this with the
presentation construction to prove the cotangent realization reduction step.
-/

module
public import P.AbelianHeights.B.BoundedPresentationOfModularRing
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}
private theorem bounded_mono {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) (hst : s ≤ t) : Bounded2 t P :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

theorem BoundedPresentation2.mono {P : NormalThetaPresentation g M} {s t : ℕ} (h : BoundedPresentation2 P s) (hst : s ≤ t) :
    BoundedPresentation2 P t := by
  refine ⟨h.level.trans hst, ?_, fun y => (h.weight y).trans hst, fun y => ?_, ?_⟩
  · obtain ⟨τ, hτ, y, hy, h1, h2, h3⟩ := h.sized
    exact ⟨τ, hτ, y, hy, h1.trans hst, h2.trans hst, fun l =>
      (h3 l).imp fun H hH => ⟨hH.1, bounded_mono hH.2.1 hst, hH.2.2⟩⟩
  · obtain ⟨q, hq, hb, hm⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hst, fun k => bounded_mono (hb.2 k) hst⟩, hm⟩
  · obtain ⟨n, hn, hns, h1, h2⟩ := h.forms2
    exact ⟨n, hn, hns.trans hst, h1, h2⟩

theorem cotangent_realization_reduction : PolynomialRelationLift := by
  intro hF G G' hL hT g M s hCover hs hw
  obtain ⟨P, hP⟩ := exists_bounded_presentation_of_span hL.1 hT hF hCover hs hw
  exact ⟨P, hP.mono (hL.le le_rfl (by norm_num))⟩

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
