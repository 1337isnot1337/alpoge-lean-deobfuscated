/- Reading edition
Proves continuity of chart pair evaluations and closedness of the corresponding polynomial
vanishing locus, then uses these to reduce generic realization statements to supplied
closed-set hypotheses.
-/

module
public import P.AbelianHeights.G.GenericProjectionStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {ι : Type} {d : ℕ}

public theorem realization_of_relations : EliminationToMainReduction := by
  intro hN hF ι _ P h d 𝒢 hP hpres g p hg
  obtain ⟨N, hNProperty, hNSpec⟩ := hN ι P h d 𝒢 hP hpres g hg
  choose E hEStep hPres2 using hpres.2.2.2.2.1
  filter_upwards [hF ι d 𝒢.coord E N hEStep hNProperty p] with a ha
  intro x hx hgx
  exact ha x ⟨fun i => hPres2 i x hx.1, hNSpec x hx.1 hgx⟩ hx.2

private lemma continuous_chartPairEval {Z : Type} [TopologicalSpace Z]
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) {s : Z → Fin d → ℂ} {y : Z → ℂ}
    (hs : Continuous s) (hy : Continuous y) : Continuous fun z => nestedEval F (s z) (y z) := by
  have : (fun z => nestedEval F (s z) (y z)) = fun z =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval (s z) (F.coeff k) * y z ^ k := by
    funext z
    rw [nestedEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    ((MvPolynomial.continuous_eval _).comp hs).mul (hy.pow k)

private lemma isClosed_chart_locus (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) :
    IsClosed (eliminationLocus coord E N) := by
  have hs : Continuous fun x : ι → ℂ => fun j => eval x (coord j) :=
    continuous_pi fun j => MvPolynomial.continuous_eval _
  have : eliminationLocus coord E N =
      (⋂ i, {x | nestedEval (E i) (fun j => eval x (coord j)) (x i) = 0}) ∩
        {x | eval (fun j => eval x (coord j)) N = 0} := by
    ext x
    simp [eliminationLocus]
  rw [this]
  exact (isClosed_iInter fun i =>
    isClosed_eq (continuous_chartPairEval (E i) hs (continuous_apply i)) continuous_const).inter
    (isClosed_eq ((MvPolynomial.continuous_eval N).comp hs) continuous_const)

public theorem closed_locus_reduction :
    GenericFiberReduction := by
  intro hA hB ι _ d coord E N hE hN p
  exact hA ι d _ p (isClosed_chart_locus coord E N)
    fun i₀ b => hB ι d coord E N hE hN p i₀ b

end ArithmeticCore.AbelianHeights2
