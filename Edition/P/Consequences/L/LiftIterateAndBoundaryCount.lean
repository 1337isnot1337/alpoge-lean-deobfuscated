/- Reading edition
Bounds iterates of a derived growth function by a fourfold lift for bounded iteration
counts, and shows the boundary count of number field points is nonnegative.
-/

module
public import P.Consequences.C.CotangentGeneratorsOnEmptyLocus
public import P.Consequences.I.IteratedGrowthBoundsForElimination

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField IsDedekindDomain GeneratedCotangent2

theorem iterate_bound_le_lift {G G' : ℕ → ℕ} (hIndexJ : ArithmeticCore.V.Vojta.IteratedLift 4 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    cotangentGrowthBound G ((Vojta.eliminationStep (Vojta.combinedBoxGrowthBound G))^[j] (Vojta.squareOfSizeAddTwo g)) ≤ G' g := by
  have h := (iterated_elimination_le_lifted_growth hIndexJ g 0 j hj).1
  simp only [ArithmeticCore.V.Vojta.growthValue, add_zero] at h
  refine le_trans ?_ h
  unfold cotangentGrowthBound Vojta.boxEstimateBound
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem importedLogForms.boundaryCount_nonneg {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) : 0 ≤ ω.boundaryCount2 z :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

end ArithmeticResults.LogCotangent2
