/- Reading edition
When every expansion matrix is an upper unitriangular translation, the height of the
generic fiber at (Q, 1) equals a finite sum of negated Frobenius scores over shifted
steps.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.AuxiliaryBounds.F.FiltrationDegreeEstimates
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.I.IntegerStepFiltrationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace UnipotentExpansion2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem height_eq_sum_steps {k : ℕ} (E : h.ExpansionData k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.negativeDegreeIntegral (E.eval2 ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.degree2), -h.normalizedDegreeScore ((E.eval2 ((Q : L), 1)).step ((E.degree2 : ℝ) - j)) := by
  have hoff := FiltrationDegree.isAdapted_unipotent_pair h E hg hQ
  have hI : LocalModels.IsIntegerStep (E.eval2 ((Q : L), 1)) E.degree2 := by
    rw [← E.toData2.supportFiltration_eval_of_adapted hoff]
    exact E.toData2.supportFiltration_eval_boundedBy hoff.1
  show -∫ a, h.normalizedDegreeScore ((E.eval2 ((Q : L), 1)).step a) = _
  rw [hI.integral_eq_sum (fun S => h.normalizedDegreeScore S) h.score_bot h.score_top, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ => ((E.degree2 : ℤ) - i).toNat) (fun j _ => (E.degree2 : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hz : ((((E.degree2 : ℤ) - i).toNat : ℤ) : ℝ) = (((E.degree2 : ℤ) - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2 : (E.degree2 : ℝ) - (((E.degree2 : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    rw [h2]

end UnipotentExpansion2
end ZeroEstimates.Field
