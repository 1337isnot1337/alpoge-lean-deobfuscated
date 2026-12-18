/- Reading edition
Proves exponential_sum_unit_reduction, giving PartitionBoundOfNormalizedHeight A from the inputs hSumAux and hProductAux. The private lemma nondegenerate_sum_smul shows nonzero scaling preserves IsMinimalVanishingSubsum. The private lemmas unit_outside_pow_product and unit_outside_div show isUnitOutside is closed under integer power products and division.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private lemma nondegenerate_sum_smul {ι R : Type} [Field R] {y : ι → R} {I : Finset ι}
    (h : IsMinimalVanishingSubsum y I) {c : R} (hc : c ≠ 0) :
    IsMinimalVanishingSubsum (fun i => c * y i) I := by
  obtain ⟨hcard, hTermsNeZero, hsum, hPartSpec⟩ := h
  refine ⟨hcard, fun i hi => mul_ne_zero hc (hTermsNeZero i hi), ?_, fun J hJSubset hJNe => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hc (hPartSpec J hJSubset hJNe)

private lemma unit_outside_pow_product {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {k : ℕ} {γ : Fin k → Kˣ}
    (hγ : ∀ i, isUnitOutside T (γ i : K)) (n : Fin k → ℤ) :
    isUnitOutside T (unitMonomial2 γ n : K) := by
  refine ⟨Units.ne_zero _, fun v hWitness => ?_⟩
  simp only [unitMonomial2, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  exact Finset.prod_eq_one fun i _ => by rw [(hγ i).2 v hWitness, one_zpow]

private lemma unit_outside_div {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {u w : Kˣ} (hu : isUnitOutside T (u : K))
    (hw : isUnitOutside T (w : K)) : isUnitOutside T ((u / w : Kˣ) : K) := by
  refine ⟨Units.ne_zero _, fun v hWitness => ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, hu.2 v hWitness, hw.2 v hWitness, div_one]

theorem exponential_sum_unit_reduction (A : ℕ → ℕ → ℕ) : PartitionBoundOfNormalizedHeight A := by
  intro hSumAux hProductAux K _ _ d hd T r k a β hβ n hn
  set y : Fin r → K := fun j => a j * (unitMonomial2 (β j) n : K) with hy
  obtain ⟨P, hPartSpec, hdisj, hcov⟩ := hSumAux K (Fin r) y hn
  refine ⟨P, hPartSpec, hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _)), ?_⟩
  intro I hI j₀ hjBaseMem j hj
  set x : Fin r → K := fun j' =>
    ((unitMonomial2 (β j') n / unitMonomial2 (β j₀) n : Kˣ) : K) with hx
  have hx₀ : x j₀ = 1 := by simp [hx]
  have hxProperty : ∀ j' ∈ I, isUnitOutside T (x j') := fun j' _ =>
    unit_outside_div (unit_outside_pow_product (hβ j') n)
      (unit_outside_pow_product (hβ j₀) n)
  have hax : (fun j' => a j' * x j') =
      fun j' => ((unitMonomial2 (β j₀) n : K))⁻¹ * y j' := by
    funext j'
    simp only [hx, hy, Units.val_div_eq_div_val]
    ring
  have hWeightedSumProperty : IsMinimalVanishingSubsum (fun j' => a j' * x j') I := by
    rw [hax]
    exact nondegenerate_sum_smul (hPartSpec I hI) (inv_ne_zero (Units.ne_zero _))
  exact hProductAux K d hd T r a x I j₀ hjBaseMem hx₀ hxProperty hWeightedSumProperty j hj

end ArithmeticCore.Roth2.Subspace2
