/- Reading edition
Applies box-estimate regularity inputs to lift one-dimensional covering data and an
algebraic relation to a two-dimensional covering space with a controlled discriminant
polynomial.
-/

import P.GeometricBounds.R.RegularFunctionsOnRootTowers
import P.GeometricBounds.P.PolynomialNonvanishingAcrossFibers
import P.GeometricBounds.R.RootTowerChartsAndFiniteCover

noncomputable section

open Set

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Hyperbolic2 (ComplexVec)

open PolynomialRootTower in
theorem two_dim_cover_discriminant_extension : RootCoverOfBoxEstimates := by
  intro l k d m B _ U u E hk hU hu hE h
  obtain ⟨Q, hQ⟩ := exists_polynomial_detecting_fiber_nonzero l hU hE
  have hΔ : ∀ ξ : ComplexVec 2, MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 ↔
      MvPolynomial.eval (firstCoordinate ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.stableLead (firstCoordinate ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0 := fun ξ => by
    rw [map_mul, eval_rename_base_projection, mul_ne_zero_iff]
    exact and_congr_right (hQ ξ)
  have hs : IsAdmissibleTowerPolynomial U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q) := fun ξ hξ =>
    ⟨((hΔ ξ).1 hξ).1, fun x hx => (h x hx.1).2 _ (((hΔ ξ).1 hξ).2 x hx)⟩
  have ht : ∀ v : ComplexVec 1, MvPolynomial.eval v U.Δ ≠ 0 →
      ∃ t, MvPolynomial.eval ![v 0, t] (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 := fun v hWitness =>
    (exists_parameter_nonzero_on_fiber hU (fun x hx => (h x hx).1) v).imp fun t ht => (hΔ _).2 (by rw [base_projection_pair]; exact ⟨hWitness, ht⟩)
  have h₀ : MvPolynomial.rename (fun _ => 0) U.Δ * Q ≠ 0 := fun e => by
    obtain ⟨v, hWitness⟩ := ChartCover2.exists_eval_ne_zero_of_ne_zero hU.1
    obtain ⟨t, ht⟩ := ht v hWitness
    exact ht (by rw [e, map_zero])
  have hu' := fun p => (hu p).1
  refine ⟨rootTower U u _, ⟨hU, root_tower_is_finite_cover l hk hU hu' hs h₀, continuous_fst.continuousOn,
    fun z hz => ⟨hz.1, rfl⟩, fun x hx => ?_⟩, fun _ => rfl, regular_root_coordinate hk (holomorphic_root_coordinate l hk hU hu' hs h₀) fun p =>
      regular_base_pullback (hu p) (holomorphic_base_pullback l hk hU hu' hs h₀ (hu' p)), fun f hf => holomorphic_base_pullback l hk hU hu' hs h₀ hf,
    fun z hz => ((hΔ _).1 hz.2.1).2 z.1 ⟨hz.1, (base_projection_pair _ _).symm⟩, rfl⟩
  obtain ⟨t, ht⟩ := ht _ (hU.2.1 x hx)
  exact specialization_ne_zero_of_eval_ne_zero ht

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
