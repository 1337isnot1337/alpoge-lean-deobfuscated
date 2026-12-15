/- Reading edition
Bounds the number of chart coordinates vanishing at a point by the Krull dimension of its
stalk, using both affine prime ideals and germs.
-/

import Mathlib
import R.AdditionalResults.J.JacobianCoordinatesToRegularParameters
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

private theorem nontrivial_sections_of_mem_affine (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    Nontrivial Γ(X, U) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have := hs
  have h1 : (1 : Γ(X, U)) ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [Subsingleton.elim (1 : Γ(X, U)) 0]
    exact Ideal.zero_mem _
  exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem ideal_le_prime_of_mem_support2 (I : X.IdealSheafData)
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (hxI : x ∈ I.support) :
    I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨U, hU⟩) hx).mp hxI
  rw [Scheme.mem_zeroLocus_iff] at h1
  intro f hf
  rw [← germ_mem_maximal_ideal_iff_mem_prime_ideal hU x hx f, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact h1 f hf ((X.mem_basicOpen f x hx).mpr hu)

private theorem coord_injective (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    (x : X) (hx : x ∈ U) : Function.Injective c.coord2 := by
  let inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra_etale hU
  have : Nontrivial Γ(X, U) := nontrivial_sections_of_mem_affine hU x hx
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := inferInstance
  have := Module.Flat.isTorsionFree (R := MvPolynomial (ULift.{u} (Fin m)) k) (M := Γ(X, U))
  have hAlgInjective : Function.Injective
      (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hinj : Function.Injective ⇑c.polynomialMap := hAlgInjective
  intro a b hab
  have h1 : (MvPolynomial.X (ULift.up a) : MvPolynomial (ULift.{u} (Fin m)) k)
      = MvPolynomial.X (ULift.up b) := by
    apply hinj
    rw [EtaleCoordinateChart.polynomial_map_X, EtaleCoordinateChart.polynomial_map_X, hab]
  have h2 : (ULift.up a : ULift.{u} (Fin m)) = ULift.up b := MvPolynomial.X_injective h1
  exact congrArg ULift.down h2

theorem card_coords_in_prime_le_stalk_dim (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (hIndexJ : ∀ j ∈ J, c.coord2 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  classical
  obtain ⟨d, f, -, hf2, -, hd⟩ :=
    exists_coord_generators_of_stalk_dim hU c x hx J
      (fun j hj => (germ_mem_maximal_ideal_iff_mem_prime_ideal hU x hx (c.coord2 j)).mpr (hIndexJ j hj))
  rw [← hd]
  rcases Finset.eq_empty_or_nonempty J with rfl | hJNe
  · simp only [Finset.card_empty]
    exact_mod_cast Nat.zero_le d
  · obtain ⟨j₀, hj0Mem⟩ := hJNe
    obtain ⟨i₀, -⟩ := hf2 j₀ hj0Mem
    have hch : ∀ j : Fin m, ∃ i : Fin d, j ∈ J → f i = c.coord2 j := by
      intro j
      by_cases hj : j ∈ J
      · obtain ⟨i, hi⟩ := hf2 j hj
        exact ⟨i, fun _ => hi⟩
      · exact ⟨i₀, fun h => absurd h hj⟩
    choose g hg using hch
    have hgMapsTo : ∀ a ∈ J, g a ∈ (Finset.univ : Finset (Fin d)) := fun a _ => Finset.mem_univ _
    have hgInjOn : Set.InjOn g (J : Set (Fin m)) := by
      intro a ha b hb hab
      have h1 : c.coord2 a = c.coord2 b := by
        rw [← hg a (Finset.mem_coe.mp ha), ← hg b (Finset.mem_coe.mp hb), hab]
      exact coord_injective hU c x hx h1
    have hcard : J.card ≤ (Finset.univ : Finset (Fin d)).card :=
      Finset.card_le_card_of_injOn g hgMapsTo hgInjOn
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    exact_mod_cast hcard

theorem card_vanishing_germs_le_stalk_dim (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) (J : Finset (Fin m))
    (hIndexJ : ∀ j ∈ J, X.presheaf.germ U x hx (c.coord2 j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (J.card : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
  card_coords_in_prime_le_stalk_dim hU c x hx J
    (fun j hj => (germ_mem_maximal_ideal_iff_mem_prime_ideal hU x hx (c.coord2 j)).mp (hIndexJ j hj))

theorem coord_mem_prime_of_coordinate_support
    (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m)
    (j : Fin m) (D : X.IdealSheafData) (hD : restrictIdeal2 D U = c.coordinateIdeal {j})
    (x : X) (hx : x ∈ U) (hxD : x ∈ D.support) :
    c.coord2 j ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : D.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' ((({j} : Finset (Fin m))) : Set (Fin m))) :=
    EtaleCoordinateChart.ideal_eq_span_coords c hU D {j} hD
  have h2 : D.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    ideal_le_prime_of_mem_support2 D hU hx hxD
  refine h2 ?_
  rw [h1]
  exact Ideal.subset_span ⟨j, by simp, rfl⟩

end SchemeGeometry
