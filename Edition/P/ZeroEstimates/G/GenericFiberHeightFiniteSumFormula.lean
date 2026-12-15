/- Reading edition
Expresses the height of the generic fiber of unipotent expansion data at an integer point
as a finite sum of negated Frobenius scores over integer steps.
-/

module
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.N.NormalizedDegreeInequalities
public import P.ZeroEstimates.S.SupportFiltrationDegreeAndUnipotentBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.I.IntegerStepFiltrationBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory
namespace LocalTop
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem height_eq_sum_steps {k : ℕ} (E : h.ExpansionData k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.integratedScore (E.eval2 ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.degree2), -h.normalizedDegreeScore ((E.eval2 ((Q : L), 1)).step ((E.degree2 : ℝ) - j)) := by
  have hoff := LocalOffset.isAdapted_unipotent_pair h E hg hQ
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

end LocalTop
end ZeroEstimates.Field
