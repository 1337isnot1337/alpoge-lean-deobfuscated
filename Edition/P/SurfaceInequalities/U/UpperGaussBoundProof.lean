/- Reading edition
Proves a root extraction inequality for nonnegative reals and uses Gauss valuation
extensions with trace power bounds to show weighted Gauss quantities are bounded above by
valuations.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal Classical

namespace UpperGaussBound

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_eq_algebra_map_aeval_gen (x : K) (p : k[X]) :
    aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem rpow_inv_le_of_le_pow {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (h : g ≤ t ^ (n + 1)) :
    g ^ (1 / (n + 1 : ℝ)) ≤ t := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc g ^ (1 / (n + 1 : ℝ)) ≤ (t ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow hg h (by positivity)
    _ = t := by
        rw [one_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.pow_rpow_inv_natCast ht (by omega)

end UpperGaussBound

open UpperGaussBound in
theorem upper_gauss_bound_proof : UpperGaussBoundStep := by
  intro hP hD hT hO hF k K _ _ _ _ X s b hb β w φ hφ c ρ hρ
  obtain ⟨oSet, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := IsCurveFunctionField.charZero3 (k := k) (F := K)
  have : FiniteDimensional k⟮X.x⟯ K := hfin
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  obtain ⟨originD, hOriginD⟩ := (hD k K β X.x c).1 ρ hρ oSet inferInstance
  obtain ⟨ν, hNuSpec, hNuBound⟩ := hT k⟮X.x⟯ K originD (φ * exists_conjugating X b ^ w)
  have hNuCert : IsGaussValuationAt β X.x c ρ ν := by
    intro p
    rw [← hOriginD p, aeval_eq_algebra_map_aeval_gen, hNuSpec]
  refine ⟨ν, hNuCert, ?_⟩
  have hpos : ∀ j, 0 < max ρ (valuationReal β (c - b j)) := fun j => lt_of_lt_of_le hρ (le_max_left _ _)
  have hProdPos : 0 < ∏ j, max ρ (valuationReal β (c - b j)) := Finset.prod_pos fun j _ => hpos j
  have hNuEq : (ν (exists_conjugating X b) : ℝ) = ∏ j, max ρ (valuationReal β (c - b j)) := by
    unfold exists_conjugating
    rw [map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := hNuCert (Polynomial.X - C (b j))
    simp only [map_sub, aeval_X, aeval_C] at h1
    rw [h1, (hP k β c ρ hρ).lin (b j)]
  have hsup : (⨆ i : Fin (indexWeight X), taylorGaussNorm (valuationReal β) (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) ≤ ν (φ * exists_conjugating X b ^ w) := by
    refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
    have htrace := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have hg : taylorGaussNorm (valuationReal β) (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (i.1 + 1))) c ρ =
        originD (algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * exists_conjugating X b ^ w) ^ (i.1 + 1)))) := by
      rw [← hOriginD, aeval_eq_algebra_map_aeval_gen]
      unfold TracePolyRepresents at htrace
      rw [htrace]
    refine rpow_inv_le_of_le_pow (by rw [hg]; exact NNReal.coe_nonneg _) (NNReal.coe_nonneg _) i.1 ?_
    rw [hg, ← NNReal.coe_pow]
    exact_mod_cast hNuBound (i.1 + 1)
  have hψ : (ν (φ * exists_conjugating X b ^ w) : ℝ) = ν φ * (∏ j, max ρ (valuationReal β (c - b j))) ^ w := by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, hNuEq]
  unfold auxiliaryImage
  calc _ ≤ (ν (φ * exists_conjugating X b ^ w) : ℝ) * (ρ / ∏ j, max ρ (valuationReal β (c - b j))) ^ w :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = ν φ * ρ ^ w := by
        rw [hψ, div_pow, mul_assoc, mul_div_assoc', mul_comm (_ ^ w) (ρ ^ w), mul_div_assoc,
          div_self (pow_ne_zero _ hProdPos.ne'), mul_one]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
