/- Reading edition
Bounds polynomial expressions on period points polynomially and constructs geometric base
change models with evaluation maps, combining these to derive the base change statement
from the conjecture inputs.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.P.PolynomialGrowthAndAlgebraicSpecialization
import P.Varieties.S.SpecializingFunctionFieldElements

open MvPolynomial ArithmeticCore ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2
namespace GeometricBaseChangeProof

theorem hcLe2 {p : ℕ} (S : Polynomial (MvPolynomial (Fin p) ℂ)) : complexifyPolynomial S = S := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _)

theorem exists_polynomial_growth_on_period_points {p m : ℕ} (Z : PeriodRepresentation p) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ)) :
    ∃ (B : ℝ) (c : ℕ), ∀ q ∈ Z.periodPoints2, ∀ i, ‖(S i).eval₂ (eval q.1) q.2‖ ≤ B * (1 + normSq2 q.1) ^ c := by
  have r : ∀ q : Z.periodPoints2, 1 ≤ (fun q : Z.periodPoints2 => 1 + normSq2 q.1.1) q := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g : ∀ i, Analytic7.HasPolyUpperBound (fun q : Z.periodPoints2 => 1 + normSq2 q.1.1) fun q => ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun i =>
    Analytic7.polyGrowth_eval_at_monic_root (ξ := fun q : Z.periodPoints2 => q.1.1) (t := fun q : Z.periodPoints2 => q.1.2) r (fun q => norm_le_one_add_sum_sq q.1.1) Z.monic (fun q => q.2.1) (S i)
  obtain ⟨B, c, -, inducedMap⟩ := Analytic7.HasPolyUpperBound.sum2 (f := fun i (q : Z.periodPoints2) => ‖(S i).eval₂ (eval q.1.1) q.1.2‖) r Finset.univ g
  refine ⟨B, c, fun q hq i => le_trans ?_ (inducedMap ⟨q, hq⟩)⟩
  exact Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem exists_geometric_base_change (z : ExplicitEstimateStatements) : forAllComplexDifferentialModels fun E _ _ p _ A τ _ _ y => ∀ g₀ : E, ∃ (t : E) (Z : PeriodRepresentation p) (R : Subalgebra ℂ E) (_ : A ≤ R) (ev : ComplexVec p × ℂ → R →ₐ[ℂ] ℂ),
    evalPolynomialAtParams (fun i => (τ i : E)) t Z.eqn = 0 ∧ g₀ ∈ R ∧ (∀ i, ∃ S, evalPolynomialAtParams (k := ℂ) (fun i => (τ i : E)) t S = aeval (fun i => (τ i : E)) Z.additional_joint_input_proof * y i) ∧
      (∀ S, ∃ hS : evalPolynomialAtParams (fun i => (τ i : E)) t S ∈ R, ∀ q ∈ Z.periodPoints2, ev q ⟨_, hS⟩ = evalAt4 S q) ∧
      ∀ U σ, Z.IsLocalSection U σ → ∀ a, AnalyticOnNhd ℂ (fun w => ev (w, σ w) a) U := by
  intro E _ _ p m A τ δ₀ δ y hBasis24 hFg3 hDeltaMem9 g₀
  have := hFg3.rescaleUnit
  obtain ⟨x, x0, x1, hxProp⟩ := Analytic7.transportModel (π := aeval fun i => (y i : E)) (survives hFg3.gen)
  have du : ∀ i j, δ i (τ j) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [hDeltaMem9, hBasis24.dual]
    split_ifs <;> simp)
  obtain ⟨t, Δ, Z, R, h, ev, ⟨hd, ⟨Q, hQ, -, hQWeight⟩, -⟩, hu, hZProp, sh⟩ := z.right_terminal_step ℂ E (Option (Fin m)) p A τ δ (fun i => (τ i : E))
    (fun o => o.elim g₀ fun i => (y i : E)) ⟨⟨m, x, x0, x1, hxProp⟩⟩ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hFg3.gen.symm⟩) hBasis24.basis du (fun i => ⟨δ₀ i, hDeltaMem9 i⟩) hBasis24.basis
  have hd' : Δ = Z.additional_joint_input_proof := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (hcLe2 Q)).symm
  subst hd' hQ'
  simp only [hcLe2] at hZProp
  exact ⟨t, Z, R, h, ev, (hQWeight Z.eqn).2 dvd_rfl, (hu none).1, fun i => (hu (some i)).2, hZProp, fun U σ s => (sh U σ s).1⟩
end GeometricBaseChangeProof
open GeometricBaseChangeProof

theorem period_parametrization_of_estimates : ExplicitEstimateStatements → PeriodParametrizationExists := by
  intro z E _ _ p m A τ δ₀ δ y hBasis24 hFg3 hDeltaMem9 g₀ hg0
  have := hFg3.rescaleUnit
  obtain ⟨t, Z, R, h, ev, d1, d2, d3, hRProp, hRLast⟩ := exists_geometric_base_change z E p m A τ δ₀ δ y hBasis24 hFg3 hDeltaMem9 (g₀ : E)⁻¹
  choose S hS using d3
  have hAevalNeZero : aeval (fun i => (τ i : E)) Z.additional_joint_input_proof ≠ 0 := (map_ne_zero_iff _ hBasis24.basis.1).2 Z.hDisc7
  obtain ⟨e, he, heProp, ⟨g₁, g1, hg1Prop⟩, hEBound⟩ := exists_algebraic_function_representation (τ := τ) (y := y) (t := t) (Δ := Z.additional_joint_input_proof) (P := Z.eqn) (W := Z.periodPoints2) hFg3.gen (fun _ => Iff.rfl) hAevalNeZero d1 h ev hRProp S hS hg0 d2
  obtain ⟨B, c, inducedMap⟩ := exists_polynomial_growth_on_period_points Z S
  refine ⟨Z, e, g₁, B, c, g1, fun q hq => ⟨(heProp q hq).1, fun i => ?_⟩, fun U σ s => ⟨s.1, fun a => ?_, fun w hw => (heProp (w, σ w) (s.2.2 w hw)).2.1⟩, hg1Prop, hEBound⟩
  · rw [← norm_mul, (heProp q hq).2.2 i]
    exact inducedMap q hq i
  · simp only [he]
    exact hRLast U σ s (Subalgebra.inclusion h a)

end ProjectiveVarieties2
