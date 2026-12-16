/- Reading edition
Combines comparisons between algebraic number bounds with equality and valuation extension
results to establish fiber witnesses and quantitative invariance implications.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.AdditionalResults.E.EqualityTestsAndAlgebraicBoundDescent
set_option autoImplicit false
open MvPolynomial ArithmeticBackground BoundConditions
noncomputable section

namespace ImportedFramework.K
namespace AdditionalConsequences
variable {g : ℕ} {c : Qbar}
theorem isPlaneNorm_of_core (h : PureShimuraBounds2.flagWeightsSatisfy g c) : IsExceptionalNumber (g + 2) c :=
  AuxiliaryBoundConditions.bounded_number_of_size (h.imp fun _ a => ⟨a.1, a.2.1, fun i => by have := a.2.2.1 i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, a.2.2.2⟩)
theorem bound_of_injective_map (h : IsExceptionalNumber g c) : PureShimuraBounds2.flagWeightsSatisfy (U 1 g) c := by
  obtain ⟨p, a, b, l, e⟩ := AuxiliaryBoundConditions.bounded_number_iff_exists_polynomial.1 h
  have u : 2 ^ g ≤ U 1 g := ((PureShimuraBounds2.FieldClosureComparison.two_pow_le_ack_four le_rfl).trans (ack_le_ack (by omega) le_rfl : ack 4 g ≤ ack 6 g)).trans (coreA_le_U (k := 1) (U_zero2 g).ge)
  refine ⟨p, a, b.trans (le_U 1 g), fun i => ?_, e⟩
  have : (p.coeff i).natAbs ≤ AuxiliaryBoundConditions.coeffNatAbsSum6 p := by
    by_cases m : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (l.trans u)
theorem ack_four_add_le_uniform (g : ℕ) : ack 4 (g + 18) + 2 ≤ U 2 g := by
  have := ack_strictMono_right 4 (show g + 18 < g + 19 by omega)
  have := ack_strictMono_right 4 (show g + 19 < g + 20 by omega)
  have : ack 4 (g + 20) ≤ U 2 g := (ack_le_ack (by omega) (le_trans (by omega) (add_le_U_succ 0 g)) : ack 4 (g + 20) ≤ ack 6 (U 1 g)).trans
    (coreA_le_U (k := 1) (c := 1) le_rfl)
  omega
end AdditionalConsequences
open AdditionalConsequences
theorem equality_and_valuation_consequences : AdditionalConsequences := fun K σ _ _ _ _ _ g _ _ => by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  have b := add_le_U_succ 0 g
  have u : U 1 (g + 1) ≤ U 2 g := uniform_comp_le (b := 0 + 1) (by omega)
  refine ⟨PureShimuraBounds2.FieldClosureComparison.equivalence_extension_of_closure (T := equalityComparison K) (fun _ => PureShimuraBounds2.FieldClosureComparison.comparison_unique2) fun _ _ => PureShimuraBounds2.FieldClosureComparison.equality_core_holds,
    PureShimuraBounds2.FieldClosureComparison.equivalence_extension_of_closure (T := valuationComparison K) (fun w : {O : ValuationSubring K // O ≠ ⊤} => PureShimuraBounds2.ValuationBound2.progression2 (v := w.1.valuation))
      fun w w' : {O : ValuationSubring K // O ≠ ⊤} => PureShimuraBounds2.ValuationBound2.fieldClosureComparison_core_valuation_le (PureShimuraBounds2.ValuationBound2.unipotentCriterion_holds w.2) (PureShimuraBounds2.ValuationBound2.unipotentCriterion_holds w'.2),
    fun _ => PureShimuraBounds2.FieldClosureComparison.bounded_fiber_witnesses_of_one (T := equalityComparison K) (fun _ => PureShimuraBounds2.FieldClosureComparison.comparison_unique2) (fun _ _ => PureShimuraBounds2.FieldClosureComparison.equality_core_holds) fun _ => one_of_equality, fun c h => ?_,
    fun c h => height_bound_map.2 (bound_of_injective_map h), fun S => ⟨fun h _ z _ z' e => h z z' fun P p => ?_, fun h z z' e => h () z () z' fun P Q p q => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := exists_root_of_pow_eq (k := Qbar) h
    exact ⟨c, isPlaneNorm_of_core (height_bound_map.1 h), rfl⟩
  · have t : ∀ P : MvPolynomial σ Qbar, productCoeff (g + 1) P → PureShimuraBounds2.productCoeff (U 2 g) (map (algebraMap Qbar K) (rename (co K σ).symm P)) := fun P p =>
      have p := p.reindex2 (by omega) (co K σ).symm.injective
      productCoeff_map_iff.2 ⟨p.1.trans ((le_U 1 _).trans u), fun m => PureShimuraBounds2.AlgebraicHeight.alg_bound_mono (bound_of_injective_map (p.2 m)) u⟩
    have : PureShimuraBounds2.ev z _ = PureShimuraBounds2.ev z _ ↔ PureShimuraBounds2.ev z' _ = PureShimuraBounds2.ev z' _ := e _ _ (t P (p.mono g.le_succ)) (t 0 (boundedPoly_zero (by omega)))
    rw [ev_map_algebraMap_eq_aeval_rename, ev_map_algebraMap_eq_aeval_rename, ev_map_algebraMap_eq_aeval_rename, ev_map_algebraMap_eq_aeval_rename] at this
    simpa [rename_rename] using this
  · have s := productCoeff_sub p q
    obtain ⟨D, d⟩ := exists_descent_of_galois_scalar (k := Qbar) s
    rw [← d, productCoeff_map_iff] at s
    have := ack_four_add_le_uniform g
    have := e _ (productCoeff.reindex2 (P := D) ⟨s.1.trans (by omega), fun m => (isPlaneNorm_of_core (s.2 m)).mono this⟩ (by omega) (co K σ).injective)
    rw [← ev_map_algebraMap_eq_aeval_rename, ← ev_map_algebraMap_eq_aeval_rename, d, PureShimuraBounds2.ev, PureShimuraBounds2.ev, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
    exact this
end ImportedFramework.K
