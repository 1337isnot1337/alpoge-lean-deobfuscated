/- Reading edition
Extends selected Jacobian coordinates vanishing at a point to affine sections whose germs
generate the maximal ideal and whose number equals the stalk dimension.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinateIdealsAndRegularParameters
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem germ_mem_maximal_ideal_iff_mem_prime_ideal {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    X.presheaf.germ U x hx s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      s ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let algStalk2 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have hLoc15 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have h := IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal s
  exact h

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem exists_coord_generators_of_stalk_dim (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.coord2 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (d : ℕ) (f : Fin d → Γ(X, U)),
      (∀ i, X.presheaf.germ U x hx (f i) ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∧
      (∀ j ∈ J₀, ∃ i, f i = c.coord2 j) ∧
      Ideal.span (Set.range fun i => X.presheaf.germ U x hx (f i)) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) := by
  let algInst : Algebra (affineCoordinateRing k m) Γ(X, U) := c.algebra
  have hEtale : Algebra.Etale (affineCoordinateRing k m) Γ(X, U) := c.algebra_etale hU
  let algStalk2 : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hx).hom.toAlgebra
  have hLoc15 : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have halg : ∀ t : Γ(X, U),
      algebraMap Γ(X, U) (X.presheaf.stalk x) t = X.presheaf.germ U x hx t := fun _ => rfl
  have hCoordEq : ∀ j : Fin m, coordinateImage k m Γ(X, U) j = c.coord2 j := by
    intro j
    show c.polynomialMap (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.coord2 j
    exact c.polynomial_map_X j
  have hq : ∀ j ∈ J₀, coordinateImage k m Γ(X, U) j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    rw [hCoordEq j]
    exact (germ_mem_maximal_ideal_iff_mem_prime_ideal hU x hx (c.coord2 j)).mp (hJ₀ j hj)
  obtain ⟨d, f, hf1, hf2, hfMain, hfAux⟩ :=
    exists_parameters_extending_coords k m Γ(X, U)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x) J₀ hq
  refine ⟨d, f, ?_, ?_, ?_, hfAux⟩
  · intro i
    exact (germ_mem_maximal_ideal_iff_mem_prime_ideal hU x hx (f i)).mpr (hf1 i)
  · intro j hj
    obtain ⟨i, hi⟩ := hf2 j hj
    exact ⟨i, by rw [hi, hCoordEq j]⟩
  · simpa only [halg] using hfMain

theorem exists_parameters_of_coords_in_prime (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, c.coord2 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.coord2 j) ∧
      isRegularSystemOfParameters (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨d, f, -, h2, h3, h4⟩ :=
    exists_coord_generators_of_stalk_dim hU c x hx J₀
      (fun j hj => (germ_mem_maximal_ideal_iff_mem_prime_ideal hU x hx (c.coord2 j)).mpr (hJ₀ j hj))
  exact ⟨d, f, h2, h3, h4⟩

theorem exists_parameters_of_germs_in_maximal
    (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, X.presheaf.germ U x hx (c.coord2 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      (∀ j ∈ J₀, ∃ i, f i = c.coord2 j) ∧
      isRegularSystemOfParameters (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) :=
  exists_parameters_of_coords_in_prime hU c x hx J₀
    (fun j hj => (germ_mem_maximal_ideal_iff_mem_prime_ideal hU x hx (c.coord2 j)).mp (hJ₀ j hj))

theorem exists_parameters_of_jacobian_chart (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, U)),
      isRegularSystemOfParameters (X.presheaf.stalk x) n
        (fun i => X.presheaf.germ U x hx (f i)) := by
  obtain ⟨n, f, -, hf⟩ :=
    exists_parameters_of_coords_in_prime hU c x hx ∅ (by simp)
  exact ⟨n, f, hf⟩

end SchemeGeometry
