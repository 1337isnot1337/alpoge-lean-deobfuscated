/- Reading edition
Combines concentration outside four points with an additional circle bound to reduce the
allowed circle exceptions to three above the threshold N + B + 4.
-/

module
public import P.Consequences.P.PlaneRationalDistanceStatements

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open Complex

theorem sharp_concentration_of_circle_bound : combinedPlaneBound := by
  intro N B hSubsetDichotomy hBAux S hRS hN
  obtain ⟨T, hTS, hFourLe, hl | ⟨c, r, hc⟩⟩ := hSubsetDichotomy S hRS (lt_of_le_of_lt (by norm_cast; omega) hN)
  · exact ⟨T, hTS, Or.inl ⟨hl, hFourLe⟩⟩
  have hB : (B : ℕ∞) < T.encard := by
    by_contra! hTB
    have : S.encard ≤ ((N + B + 4 : ℕ) : ℕ∞) := by
      calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
        _ ≤ 4 + B := add_le_add hFourLe hTB
        _ ≤ _ := by norm_cast; omega
    exact (lt_of_lt_of_le hN this).false
  let e := orthonormalBasisOneI.repr.symm
  have hR : HasRationalComplexDistances (e '' S) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := hRS p hp q hq
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  have hcos : EuclideanGeometry.Cospherical (e '' T) := by
    refine ⟨e c, r, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [e.dist_map]
    exact hc p hp
  obtain ⟨T', -, hTPrimeBound2, c', r', hc'⟩ :=
    hBAux (e '' S) (e '' T) hR (Set.image_mono hTS) (e.injective.encard_image T ▸ hB) hcos
  refine ⟨S ∩ e ⁻¹' T', Set.inter_subset_left, Or.inr ⟨⟨e.symm c', r', fun p hp ↦ ?_⟩, ?_⟩⟩
  · rw [← e.dist_map, e.apply_symm_apply]
    exact hc' (e p) hp.2
  · rw [Set.sdiff_self_inter, ← e.injective.encard_image, Set.image_sdiff_preimage]
    exact hTPrimeBound2

end ArithmeticResults.HyperellipticHeights
