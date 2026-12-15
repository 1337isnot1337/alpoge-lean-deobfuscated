/- Reading edition
Evaluates the boundary cubic on both charts to show that every prime counted at (1,x)
contributes to the logarithmic radical of x.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module IsDedekindDomain

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private lemma aeval_boundary_chart_zero {F : Type} [Field F] [Algebra ℚ F] (x : F) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 0)
        (boundaryPoly.map (algebraMap (𝓞 ℚ) ℚ)) = x * (x - 1) := by
  simp [boundaryPoly]

private lemma aeval_boundary_chart_one {F : Type} [Field F] [Algebra ℚ F] {x : F} (hx : x ≠ 0) :
    MvPolynomial.aeval (fun i : Fin 2 => (![1, x] : Fin 2 → F) i / (![1, x] : Fin 2 → F) 1)
        (boundaryPoly.map (algebraMap (𝓞 ℚ) ℚ)) = (x - 1) / x ^ 2 := by
  simp [boundaryPoly]
  field_simp

private lemma nonunit_of_counted_prime
    (hWitness : projectiveLineModel.HomogeneousLocallyVanishing boundaryIdeal boundaryPoly)
    {F : Type} [Field F] [NumberField F] [Algebra ℚ F] {x : F} (hx : x ≠ 0)
    {w : HeightOneSpectrum (𝓞 F)}
    (hw : projectiveLineModel.IsBadPlace boundaryIdeal ![1, x] w) :
    w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1 := by
  obtain ⟨b, -, -, hlt⟩ := hw boundaryPoly hWitness
  by_contra! hNonzero
  obtain ⟨h1, h2⟩ := hNonzero
  change Fin 2 at b
  fin_cases b
  · have e := aeval_boundary_chart_zero (F := F) x
    erw [e] at hlt
    rw [map_mul, h1, h2, mul_one] at hlt
    exact lt_irrefl _ hlt
  · have e := aeval_boundary_chart_one (F := F) hx
    erw [e] at hlt
    rw [map_div₀, map_pow, h1, h2, one_pow, div_one] at hlt
    exact lt_irrefl _ hlt

private lemma finsum_le_of_predicate_imp2 {α : Type*} {p q : α → Prop} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (hq : {a | q a}.Finite) (h : ∀ a, p a → q a) :
    (∑ᶠ (a : α) (_ : p a), f a) ≤ ∑ᶠ (a : α) (_ : q a), f a := by
  have hp : {a | p a}.Finite := hq.subset fun a ha => h a ha
  change (∑ᶠ (a : α) (_ : a ∈ {a | p a}), f a) ≤ ∑ᶠ (a : α) (_ : a ∈ {a | q a}), f a
  rw [finsum_mem_eq_finite_toFinset_sum f hp, finsum_mem_eq_finite_toFinset_sum f hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => hq.mem_toFinset.2 (h a (hp.mem_toFinset.1 ha))) fun a _ _ => hf a

theorem count_bound_of_stalk_vanishing : CountBoundOfStalkVanishing := by
  classical
  intro hWitness F _ _ inst x hx0 hx1
  have hxSubOneNeZero : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite := by
    refine (ArithmeticResults.valuationSupport x ∪ ArithmeticResults.valuationSupport (x - 1)).finite_toSet.subset ?_
    intro v hv'
    rcases hv' with h | h
    · exact Finset.mem_union_left _ ((ArithmeticResults.mem_valuationSupport_iff hx0).2 h)
    · exact Finset.mem_union_right _ ((ArithmeticResults.mem_valuationSupport_iff hxSubOneNeZero).2 h)
  have hsum := finsum_le_of_predicate_imp2 (f := fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) (fun _ => Real.log_natCast_nonneg _) hS
      (p := fun w => projectiveLineModel.IsBadPlace boundaryIdeal ![1, x] w)
      fun w hw => nonunit_of_counted_prime hWitness hx0 hw
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  unfold SmoothProjModel.truncatedCount2 StatementData.logarithmicRadical2
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end ArithmeticCore.V.SchemeSetting2
