/- Reading edition
Proves the bounded graph approximation statement from its packaged hypotheses,
using the imported homogeneous Witt lift and graph-substitution lemmas. The lift
Q is split into its parts of auxiliary weight at least 1 and below 1. The graph
substitution of the below-1 part is the approximant. It satisfies the required
weight and membership bounds, with the first weight bound upgraded via the
exponential-power hypothesis. The difference between the renamed binary form and
this approximant equals the graph substitution of the at-least-1 part. It lies
in the relation ideal times the weight-bounded polynomials. Warning:
QuadraticGroupFunctions is the below-1 part, neither quadratic nor a group
function; hHerm names its defining equation with no Hermitian object, and hlt
states a weight-at-least bound.
-/

module
public import P.Roth.H.HomogeneousWittDifferenceLifts
public import P.Roth.G.GraphRelationCoordinateReindexing
public import P.Roth.G.GraphSubstitutionWeightEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem bounded_graph_approximation : boundedGraphApproximation := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA hExpPow hApprox hLamBound _ _ hMAux _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, hQProp⟩ := exists_homogeneous_witt_lift p n d t R F A E hF hA hApprox
  obtain ⟨hQLeft, hQRight⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ indexWeight p auxOnlyWeight a), monomial a (Q.coeff a) with hHerm
  set QuadraticGroupFunctions := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ indexWeight p auxOnlyWeight a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + QuadraticGroupFunctions := by
    rw [hHerm, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hWeightFilter : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : WittMultiIndex (fun _ : Option (Fin 3) => n))
      (c : PrimeCoordinates.PrimeFieldClosure p), P (indexWeight p ω a) →
      ∀ b ∈ (monomial a c : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)).support, P (indexWeight p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have hQhExact : Qh ∈ exactWeight p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E := by
    rw [hHerm]
    exact Submodule.sum_mem _ fun a ha =>
      mem_exactWeight_iff.2 (hWeightFilter _ (· = E) a _ (mem_exactWeight_iff.1 hQLeft a (Finset.mem_filter.1 ha).1))
  have hQhWeight : Qh ∈ weightAtLeast p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) auxOnlyWeight 1 := by
    rw [hHerm]
    exact Submodule.sum_mem _ fun a ha => mem_weightAtLeast_iff.2 (hWeightFilter _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have hLowExact : QuadraticGroupFunctions ∈ exactWeight p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_exactWeight_iff.2 (hWeightFilter _ (· = E) a _ (mem_exactWeight_iff.1 hQLeft a (Finset.mem_filter.1 ha).1))
  have hlt : QuadraticGroupFunctions ∈ weightAtLeast p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weightAtLeast_iff.2 (hWeightFilter _ ((t : ℝ) ≤ ·) a _ (mem_weightAtLeast_iff.1 hQRight a (Finset.mem_filter.1 ha).1))
  have hlg : QuadraticGroupFunctions ∈ weightBelow p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) auxOnlyWeight 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weight_lt_iff.2 (hWeightFilter _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have hMain := graph_substitution_weight_bounds p n d t R F QuadraticGroupFunctions E lam s M τ hd hF hLamBound hMAux h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hLowExact, hlt⟩, hlg⟩)
  have hQhApply := graph_substitution_mem_relation_mul p n d k R F Qh E hd hF hExpPow (Submodule.mem_inf.2 ⟨hQhExact, hQhWeight⟩)
  obtain ⟨hTorusLeft, hTorusRight⟩ := Submodule.mem_inf.1 hMain
  obtain ⟨hLamMem, hTowerMem⟩ := Submodule.mem_inf.1 hTorusLeft
  refine ⟨substitutionHom p n R F QuadraticGroupFunctions, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hLamMem a ha).trans hExpPow, hTowerMem⟩, hTorusRight⟩, ?_⟩
  have e : renameBinaryToFactorSystem p n R A - substitutionHom p n R F QuadraticGroupFunctions = substitutionHom p n R F Qh := by
    rw [← hQProp, hsplit, map_add]
    ring
  rw [e]
  exact hQhApply

end ArithmeticCore.Roth2
