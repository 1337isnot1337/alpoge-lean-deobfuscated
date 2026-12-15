/- Reading edition
If I = Zᵐ·I0 and I has order at most m everywhere, then I0 is a unit along Z and inherits
the iterated power bound from I.
-/

import Mathlib
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem exists_mem_prime_ideal_of_eq {X : Scheme.{u}} (V : X.affineOpens)
    (q : PrimeSpectrum Γ(X, V.1)) :
    ∃ (y : ↥X) (hy : y ∈ V.1), V.2.primeIdealOf ⟨y, hy⟩ = q := by
  have hV : IsAffineOpen V.1 := V.2
  have hyV : hV.fromSpec.base q ∈ V.1 := by
    have hmem : hV.fromSpec.base q ∈ Set.range (hV.fromSpec.base) := Set.mem_range_self q
    rw [hV.range_fromSpec] at hmem
    exact hmem
  refine ⟨_, hyV, ?_⟩
  exact hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hyV⟩)

theorem ideal_eq_top_of_disjoint_support2 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (V : X.affineOpens) (h : ∀ y : ↥X, y ∈ V.1 → y ∉ Z.support) :
    Z.ideal V = ⊤ := by
  by_contra hNonzero
  obtain ⟨m, hm, hIdealLeMax⟩ := Ideal.exists_le_maximal (Z.ideal V) hNonzero
  have hmp : m.IsPrime := hm.isPrime
  obtain ⟨y, hyV, hStalkSpec⟩ := exists_mem_prime_ideal_of_eq V ⟨m, hmp⟩
  let _ : Algebra Γ(X, V.1) (X.presheaf.stalk y) :=
    (X.presheaf.germ V.1 y hyV).hom.toAlgebra
  have hLocalization := V.2.isLocalization_stalk (⟨y, hyV⟩ : V.1)
  rw [hStalkSpec] at hLocalization
  have hloc : IsLocalization m.primeCompl (X.presheaf.stalk y) := hLocalization
  refine h _ hyV ?_
  rw [mem_support_iff_stalk_le_maximal, stalk_ideal_eq_germ_map Z y V hyV]
  refine le_trans (Ideal.map_mono hIdealLeMax) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ m f).mp hu hf

private theorem exists_affine_ideal_top_off_support {X : Scheme.{u}}
    (I : X.IdealSheafData) (y : ↥X) (hy : y ∉ I.support) :
    ∃ V : X.affineOpens, y ∈ V.1 ∧ I.ideal V = ⊤ := by
  obtain ⟨U, hyU, -⟩ :=
    Scheme.exists_affineOpen_mem_le (X := X) (x := y) (U := ⊤) trivial
  have hny := hy
  rw [AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := U) hyU,
    AlgebraicGeometry.Scheme.mem_zeroLocus_iff] at hny
  push Not at hny
  obtain ⟨s, hs, hyMemBasic⟩ := hny
  refine ⟨X.affineBasicOpen s, hyMemBasic, ?_⟩
  let _ : Algebra Γ(X, U.1) Γ(X, X.basicOpen s) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have hloc : IsLocalization.Away s Γ(X, X.basicOpen s) := U.2.isLocalization_basicOpen s
  have hunit : IsUnit (algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s) :=
    IsLocalization.map_units (M := Submonoid.powers s) Γ(X, X.basicOpen s)
      ⟨s, Submonoid.mem_powers s⟩
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen s) s ∈ I.ideal (X.affineBasicOpen s) := by
    rw [← I.map_ideal_basicOpen U s]
    exact Ideal.mem_map_of_mem _ hs
  exact Ideal.eq_top_of_isUnit_mem _ hmem hunit

theorem not_mem_residual_support_of_max_order {X : Scheme.{u}}
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (hSplit23 : ∀ x : ↥X, orderAt I x ≤ (m : ℕ∞)) {x : ↥X} (hx : x ∈ Z.support) :
    x ∉ I₀.support := by
  intro hx0
  have hStalkLeMax : stalkIdeal Z x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal Z x).mp hx
  have hI0 : stalkIdeal I₀ x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal I₀ x).mp hx0
  have hStalkLePow : stalkIdeal I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (m + 1) := by
    rw [hfac, stalk_ideal_mul, stalk_ideal_pow, pow_succ]
    exact Ideal.mul_mono (Ideal.pow_right_mono hStalkLeMax m) hI0
  have h1 := (le_order_at_iff_stalk_le_pow I x (m + 1)).mpr hStalkLePow
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans h1 (hSplit23 x)
  have h4 : m + 1 ≤ m := by exact_mod_cast h3
  omega

theorem iterated_power_bound_residual (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I I₀ : X.IdealSheafData) (m : ℕ) (hfac : I = Z ^ m * I₀)
    (hSplit23 : ∀ x : ↥X, orderAt I x ≤ (m : ℕ∞)) (hPowerBound22 : IteratedIdealPowerBound k p I m) :
    IteratedIdealPowerBound k p I₀ m := by
  refine (iteratedIdealPowerBound_iff k p I₀ m).mpr ?_
  intro i hi
  refine ideal_le_of_local_affine_le ?_
  intro y
  by_cases hYSupport2 : y ∈ Z.support
  · obtain ⟨V, hyV, hV⟩ := exists_affine_ideal_top_off_support I₀ y
      (not_mem_residual_support_of_max_order Z I I₀ m hfac hSplit23 hYSupport2)
    refine ⟨V, hyV, ?_⟩
    have htop : (I₀ ^ (m - i)).ideal V = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show I₀.ideal V ^ (m - i) = ⊤
      rw [hV, ← Ideal.one_eq_top, one_pow]
    rw [htop]
    exact le_top
  · obtain ⟨V, hyV, hV⟩ := exists_affine_ideal_top_off_support Z y hYSupport2
    refine ⟨V, hyV, ?_⟩
    have hIdealEq : I.ideal V = I₀.ideal V := by
      rw [hfac, Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show Z.ideal V ^ m * I₀.ideal V = I₀.ideal V
      rw [hV, ← Ideal.one_eq_top, one_pow, one_mul]
    have hDerivIdealEq : (iteratedDerivIdealSheaf k p i I).ideal V
        = (iteratedDerivIdealSheaf k p i I₀).ideal V := by
      rw [iteratedDerivIdealSheaf_ideal, iteratedDerivIdealSheaf_ideal, hIdealEq]
    have hb : ((iteratedDerivIdealSheaf k p i I).ideal V) ^ m ≤ (I.ideal V) ^ (m - i) := by
      have hIdealLe := Scheme.IdealSheafData.le_def.mp ((iteratedIdealPowerBound_iff k p I m).mp hPowerBound22 i hi) V
      rwa [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow] at hIdealLe
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    show ((iteratedDerivIdealSheaf k p i I₀).ideal V) ^ m ≤ (I₀.ideal V) ^ (m - i)
    rw [← hIdealEq, ← hDerivIdealEq]
    exact hb

end SchemeGeometry
