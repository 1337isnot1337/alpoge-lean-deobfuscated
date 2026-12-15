/- Reading edition
Proves homogeneous relation ideals commute with localization of the base, by clearing
denominators of polynomials and using that homogeneous components commute with coefficient
maps.
-/

module
public import P.AbelianHeights.L.LocalizationStabilityStatements
public import Mathlib.RingTheory.MvPolynomial.Localization

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B]

private theorem exists_clear_denominators_poly (G : MvPolynomial ι B) :
    ∃ s ∈ M, ∃ G₀ : MvPolynomial ι A, C (algebraMap A B s) * G = map (algebraMap A B) G₀ := by
  let _ : Algebra (MvPolynomial ι A) (MvPolynomial ι B) := algebraMvPolynomial
  obtain ⟨⟨G₀, ⟨_, s, hs, rfl⟩⟩, h⟩ := IsLocalization.surj (M.map (C (σ := ι))) G
  exact ⟨s, hs, G₀, by simpa [mul_comm] using h⟩

private theorem homogeneous_component_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (G : MvPolynomial ι R) :
    homogeneousComponent n (map f G) = map f (homogeneousComponent n G) := by
  ext d
  simp [coeff_homogeneousComponent, coeff_map, apply_ite f]

theorem relationIdealLocalizes_holds : relationIdealLocalizes := by
  intro A B K ι _ _ _ _ _ _ _ M _ y
  have hAevalMap (G₀ : MvPolynomial ι A) : aeval y (map (algebraMap A B) G₀) = aeval y G₀ :=
    aeval_map_algebraMap B y G₀
  have hunit (s : M) : algebraMap B K (algebraMap A B s) ≠ 0 :=
    ((IsLocalization.map_units B s).map (algebraMap B K)).ne_zero
  refine ⟨le_antisymm (fun G hG => ?_) (Ideal.map_le_iff_le_comap.2 fun G₀ hG₀ => ?_), ?_⟩
  · obtain ⟨s, hs, G₀, h⟩ := exists_clear_denominators_poly M G
    have hG₀ : G₀ ∈ coordinateRelationIdeal2 A y := by
      rw [RingHom.mem_ker] at hG ⊢
      rw [← hAevalMap, ← h, map_mul, hG, mul_zero]
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨s, hs⟩ : M)
    have hG : G = C (↑u⁻¹ : B) * map (algebraMap A B) G₀ := by
      rw [← h, ← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
    rw [hG]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hG₀)
  · simpa [RingHom.mem_ker, hAevalMap] using hG₀
  · intro hA G hG m
    obtain ⟨s, hs, G₀, h⟩ := exists_clear_denominators_poly M G
    have hG₀ : aeval y G₀ = 0 := by rw [← hAevalMap, ← h, map_mul, hG, mul_zero]
    have key := congrArg (aeval y) (congrArg (homogeneousComponent m) h)
    rw [homogeneousComponent_C_mul, homogeneous_component_map, hAevalMap, hA G₀ hG₀ m, map_mul,
      aeval_C] at key
    exact (mul_eq_zero.1 key).resolve_left (hunit ⟨s, hs⟩)

end ArithmeticCore.AbelianHeights2.LogChartPatching
