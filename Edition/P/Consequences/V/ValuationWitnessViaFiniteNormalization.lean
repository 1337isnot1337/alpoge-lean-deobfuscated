/- Reading edition
For a nonintegral element, constructs a discrete valuation exceeding one on it and a
polynomial localization whose module-finite integral closure contains the original
algebra.
-/

module
public import P.Vojta.A.AssembledLogJacobianBounds

@[expose] public section

noncomputable section

namespace ArithmeticResults.GeneratedCotangent2

open MvPolynomial

theorem exists_valuation_of_not_integral {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {ρ : K}
    (hρ : ¬ IsIntegral A ρ) :
    ∃ (s : ℕ) (T : Fin s → K) (q : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K))
      (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
      IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T ∧ Prime q ∧ 1 < v ρ ∧
      v (aeval T q) < 1 ∧
      (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) (⊥ : IntermediateField ℚ K),
        ¬ q ∣ b ∧ x * aeval T b = aeval T a) ∧
      (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
      (∀ b ∈ B, v b ≤ 1) ∧ (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) ∧
      ∀ a ∈ A, a ∈ B := by
  classical
  obtain ⟨S, hS⟩ := hA
  set κ : IntermediateField ℚ K := ⊥
  have hAEstimate : A ≤ (Algebra.adjoin κ (S : Set K)).restrictScalars ℚ := by
    rw [← hS, Algebra.adjoin_le_iff]
    intro x hx
    exact (Subalgebra.mem_restrictScalars _).mpr (Algebra.subset_adjoin hx)
  have htop : IntermediateField.adjoin κ (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨p, hp, r, hr, rfl⟩ := hK x
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (hAEstimate hp))
      (IntermediateField.algebra_adjoin_le_adjoin κ (S : Set K) (hAEstimate hr))
  have hfg : (⊤ : IntermediateField κ K).FG := ⟨S, htop⟩
  let subA : Subalgebra κ K :=
    { carrier := A
      mul_mem' := A.mul_mem
      add_mem' := A.add_mem
      algebraMap_mem' := fun r => by
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp r.2
        change (r : K) ∈ A
        rw [← hc]
        exact A.algebraMap_mem c }
  have hMemFG : subA.FG := by
    refine ⟨S, le_antisymm ?_ fun x hx => hAEstimate hx⟩
    rw [Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ A
    rw [← hS]
    exact Algebra.subset_adjoin hx
  have hNotInt : ¬ IsIntegral subA ρ := fun h =>
    hρ (ArithmeticCore.V.LogJacobianBounds.is_integral_of_subalgebra_inclusion (fun x hx => hx) h)
  obtain ⟨s, T, hT, hLeT, hRhoLeT⟩ := ArithmeticCore.V.LogJacobianBounds.reduceSubspacePreservingImage K κ hfg subA hMemFG ρ hNotInt
  obtain ⟨q, v, R, B, e, hq, hvRho, hvAux, hR, hB, hBe, hBMem, hunit⟩ :=
    ArithmeticCore.V.LogJacobianBounds.exists_pole_valuation K κ hfg s T hT ρ hRhoLeT
  refine ⟨s, T, q, v, R, B, e, hT, hq, hvRho, hvAux, hR, hB, hBe, hBMem, hunit, fun a ha => ?_⟩
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
    intro x hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, rfl⟩ := hx
    refine (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    rw [map_one, mul_one]
    rfl
  exact (hB a).mpr (ArithmeticCore.V.LogJacobianBounds.is_integral_of_subalgebra_inclusion hsub (hLeT a ha))

end ArithmeticResults.GeneratedCotangent2
