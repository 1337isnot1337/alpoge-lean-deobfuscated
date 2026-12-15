/- Reading edition
Relates nested principal opens as localizations and frames agreeing on derivations,
coordinates and volume, combining localization stability statements to obtain the local
patch statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {h' h : R}

private abbrev principalOpenAlgebra (hle : adjoinInverse K h' ≤ adjoinInverse K h) : Algebra (adjoinInverse K h') (adjoinInverse K h) :=
  (Subalgebra.inclusion hle).toRingHom.toAlgebra

private theorem is_localization_of_principal_open_le (hle : adjoinInverse K h' ≤ adjoinInverse K h)
    [IsLocalization.Away h (adjoinInverse K h)] :
    letI := principalOpenAlgebra hle
    IsLocalization.Away (algebraMap R (adjoinInverse K h') h) (adjoinInverse K h) := by
  let := principalOpenAlgebra hle
  have hR (r : R) : algebraMap (adjoinInverse K h') (adjoinInverse K h) (algebraMap R _ r) = algebraMap R _ r := rfl
  refine ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [hR] using (IsLocalization.Away.algebraMap_isUnit (S := adjoinInverse K h) h).pow n
  · obtain ⟨⟨r, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨⟨algebraMap R _ r, _, n, rfl⟩, by simpa [hR] using hz⟩
  · simp [Subalgebra.inclusion_injective hle hab]

private theorem field_eq_of_frame_agree {A B ι ν : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]
    {g : ℕ} {y : ι → K} (P : ChartDerivationData A ν g y) (P' : ChartDerivationData B ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.coordinates2 = P.coordinates2)
    (hWitness : P'.volume = P.volume) (E : Fin g → ν) (j : Fin g) (v : K) :
    P'.field E j v = P.field E j v := by
  simp [ChartDerivationData.field, ChartDerivationData.scaledCofactor, hd, hc, hWitness]

theorem localPatches_of_localization : patchDatumReduction := by
  intro hA hC hP hR hF hN hW hV R K _ _ _ g F i E h hh hdvd
  obtain ⟨hloc, hsub⟩ := hA R K F.injective h hh
  have hle := hsub _ (dvd_of_mul_right_dvd hdvd)
  let := principalOpenAlgebra hle
  have : IsScalarTower (adjoinInverse K (F.den i)) (adjoinInverse K h) K := .of_algebraMap_eq fun _ => rfl
  have := is_localization_of_principal_open_le hle
  set M := Submonoid.powers (algebraMap R (adjoinInverse K (F.den i)) h)
  obtain ⟨P, hd, hc, hWitness, hm, hf⟩ :=
    hP (adjoinInverse K (F.den i)) (adjoinInverse K h) K _ _ M g F.coord (F.polynomial2 i)
  obtain ⟨l, hl, hs⟩ :=
    hF (adjoinInverse K (F.den i)) (adjoinInverse K h) K _ _ M F.coord _ (F.form i) (F.support4 i)
  have hl' (f : F.CoordDual) (t : K) (ht ht') :
      l f ⟨t, ht'⟩ = algebraMap (adjoinInverse K (F.den i)) (adjoinInverse K h) (F.form i f ⟨t, ht⟩) := by
    obtain ⟨_, e⟩ := hl f t ht
    exact e
  have hunit : IsUnit (algebraMap R (adjoinInverse K h) h) := IsLocalization.Away.algebraMap_isUnit h
  have := F.smoothOverBase i
  have : Algebra.FormallySmooth (adjoinInverse K (F.den i)) (adjoinInverse K h) := .of_isLocalization M
  refine ⟨{
    base := E
    polynomial2 := P
    deriv_eq := fun j f => (hd j f).trans (F.polynomialDerivEq i j f)
    coordinatesEq := hc.trans (F.polynomialCoordinatesEq i)
    volume_eq := hWitness.trans (F.polynomialVolumeEq i)
    minorEq := fun E => by rw [hm, F.polynomialMinorEq]; rfl
    minorUnit := by
      rw [hm, F.polynomialMinorEq]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_of_mul_left_dvd hdvd)) hunit :)
    injective := Subtype.val_injective
    smooth := fun c => (hC (adjoinInverse K (F.den i)) (adjoinInverse K h) K _ M F.coord).1 c (F.smooth i c)
    faithful := fun c => hf c (F.faithful i c)
    blockOfSubmodules := (hR (adjoinInverse K (F.den i)) (adjoinInverse K h) K _ M F.coord).2 (F.blockOfSubmodules i)
    evalZero4 := fun T _ _ q m hm => by
      let : Algebra (adjoinInverse K (F.den i)) T :=
        ((algebraMap (adjoinInverse K h) T).comp (algebraMap (adjoinInverse K (F.den i)) (adjoinInverse K h))).toAlgebra
      rw [baseChangeRelationIdeal, (hR (adjoinInverse K (F.den i)) (adjoinInverse K h) K _ M F.coord).1, baseChangeRelationIdeal,
        Ideal.map_map]
      convert hV _ T _ _ q m (F.evalZero4 i T q m hm) using 2
      exact RingHom.ext (map_map _ _)
    rank_le := hN (adjoinInverse K (F.den i)) (adjoinInverse K h) K _ M F.coord _ _ Subtype.val_injective
      Subtype.val_injective (F.finrank_eq i)
    form := l
    mapCompat3 := fun f γ => by rw [hl' f _ (monomialProduct_mem_gradedPiece _ _ _), F.mapCompat3]; rfl
    support4 := hs
    independent := fun A _ x hb => by
      obtain ⟨β, hβ⟩ := F.independent i A (x.comp (algebraMap _ _)) hb
      refine ⟨β, ?_⟩
      convert hβ using 3 with b f
      simp only [RingHom.comp_apply, field_eq_of_frame_agree _ _ hd hc hWitness]
      rw [← hl']
    exists_point := fun A _ x => by
      obtain ⟨e, he⟩ := F.exists_point i A (x.comp (algebraMap _ _))
      exact (hC (adjoinInverse K (F.den i)) (adjoinInverse K h) K _ M F.coord).2.2 A F.origin x e he
    smoothOverInt := .comp ℤ (adjoinInverse K (F.den i)) (adjoinInverse K h)
    smoothOverBase := .of_isLocalization (Submonoid.powers h)
    polynomialJacobianCoords := fun f => (hW (adjoinInverse K (F.den i)) (adjoinInverse K h) _ M _ _ (F.polynomialJacobianCoords i f)).some }, rfl⟩

end ArithmeticCore.AbelianHeights2.LogChartPatching
