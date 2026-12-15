/- Reading edition
Proves that a finite type algebra has a finite set of elements whose values determine any
ring map into a field, then uses this to compare points through open affine
neighbourhoods.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter WeightedCopyFamily NodalFamily2

theorem exists_finset_determining_field_homs {A B : Type} [CommRing A] [CommRing B] {i : A →+* B} (hi : i.FiniteType) {κ : ℚ →+* A}
    (hκ : Function.Surjective κ) : ∃ s : Finset B, ∀ (L : Type) [Field L] (φ φ' : B →+* L),
      (∀ g ∈ s, φ g = φ' g) → φ = φ' := by
  let _ := i.toAlgebra
  obtain ⟨s, hs⟩ := hi.out
  refine ⟨s, fun L _ φ φ' h => RingHom.ext fun g => ?_⟩
  induction hs.ge (Algebra.mem_top (x := g)) using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap a =>
    obtain ⟨r, rfl⟩ := hκ a
    exact RingHom.congr_fun (Subsingleton.elim (φ.comp (i.comp κ)) (φ'.comp (i.comp κ))) r
  | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | mul _ _ _ _ h1 h2 => rw [map_mul, map_mul, h1, h2]

theorem points_separated_by_finite_generators : UltraproductEqualityInput := by
  intro hK Φ 𝒰 E _ K _ e p he p' q h h'
  obtain ⟨V, hA, hq, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Φ.X.isBasis_affineOpens
    (show pointImage q ∈ (⊤ : Φ.X.Opens) from trivial)
  have hg : genericPoint Φ.X ∈ V := ((genericPoint_spec Φ.X).mem_open_set_iff V.isOpen).2 ⟨_, trivial, hq⟩
  obtain ⟨s, hs⟩ := exists_finset_determining_field_homs (HasRingHomProperty.appLE @LocallyOfFiniteType (Φ.π ≫ Φ.b) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hA⟩ le_top) (κ := (Scheme.ΓSpecIso (.of ℚ)).inv.hom)
    (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective
  have hEventually : ∀ᶠ k in 𝒰, ∀ g ∈ s, ∃ z, HasValueAt (p k) (Φ.X.presheaf.germ V _ hg g) z ∧
      HasValueAt (p' k) (Φ.X.presheaf.germ V _ hg g) z := (eventually_all_finset s).2 fun g _ => by
    obtain ⟨u, hu⟩ := ((hK.localEquation Φ.X).2.2 V hg g _ hq).1
    obtain ⟨w, hw⟩ := he.1 (Scheme.stalkClosedPointTo q u)
    exact (((h.2 _ w).1 ⟨u, hu, hw.symm⟩).and ((h'.2 _ w).1 ⟨u, hu, hw.symm⟩)).mono fun k hk => ⟨_, hk⟩
  filter_upwards [hEventually, (h.1 V).1 hq, (h'.1 V).1 hq] with k h1 h2 h3
  obtain ⟨φ, hφ⟩ := ((hK.residueLift4 _ V _).1 (p k)).1 h2
  obtain ⟨φ', hφ'⟩ := ((hK.residueLift4 _ V _).1 (p' k)).1 h3
  obtain rfl : φ = φ' := hs _ φ φ' fun g hgs => by
    obtain ⟨z, e1, e2⟩ := h1 g hgs
    exact (((hφ g).1 z).1 (((hK.placeResidueProperties _ _ _).2.1 V hg g z h2).1 e1)).trans
      (((hφ' g).1 z).1 (((hK.placeResidueProperties _ _ _).2.1 V hg g z h3).1 e2)).symm
  exact ((hK.residueLift4 _ V _).2 hA φ).unique (fun g => ((hφ g).1 _).2 rfl) fun g => ((hφ' g).1 _).2 rfl

end ArithmeticCore.SmoothCurveData.MainAssembly
