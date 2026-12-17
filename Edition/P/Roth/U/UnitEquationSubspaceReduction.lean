/- Reading edition
Shows being a unit outside a finite set of places is monotone in that set, and minimal
vanishing subsums survive nonzero scaling. From assumed place-set existence and
finiteness hypotheses, it assembles the finiteness consequence for unit equation
ratios. Warning: `unitMonomial2` is a shared name with a numeric suffix.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private lemma is_t_unit_mono {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : isUnitOutside T x) :
    isUnitOutside T' x :=
  ⟨hx.1, fun v hVNotMem => hx.2 v fun h => hVNotMem (hT h)⟩

private lemma minimal_vanishing_subsum_smul {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : IsMinimalVanishingSubsum y I) :
    IsMinimalVanishingSubsum z I := by
  obtain ⟨hcard, hYNeZero, hsum, hsub⟩ := hy
  have hSubsetSumEq : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI hSubsetSumZero => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (hYNeZero j hj)
  · rw [hSubsetSumEq I subset_rfl, hsum, mul_zero]
  · rw [hSubsetSumEq J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI hSubsetSumZero)

private lemma unitMonomial_div {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    unitMonomial2 γ n / unitMonomial2 δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold unitMonomial2
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem unit_equation_finite_of_subspace : RatioFinitenessOfUnitSums := by
  classical
  intro hExistsT hfinite K _ _ r k a β I j₀ hIndexSpec
  choose T hT using fun j : Fin r => hExistsT K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ hIndexSpec).subset ?_
  rintro ρ ⟨n, hMinimalVanishing, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [normalizedCharacterRatios, hIndexSpec]
  · simp [normalizedCharacterRatios, hj]
  · simp only [normalizedCharacterRatios, hj, ↓reduceIte, unitMonomial_div]
    exact is_t_unit_mono (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine minimal_vanishing_subsum_smul (c := ((unitMonomial2 (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) hMinimalVanishing
    simp only [normalizedCharacterRatios, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end ArithmeticCore.Roth2.Subspace2
