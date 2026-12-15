/- Reading edition
Proves that complete section families of standard filtrations are preserved under ring
base change and constructs a finite complete section family over a characteristic-zero
field after splitting a finite extension.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthWiring

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth

open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace complete_section_family_step

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

theorem coeff_map2 (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) : (y.map ρ).coeff n = ρ (y.coeff n) := rfl

theorem map_map2 (C : SaturatedFiltration R g) (ρ : R →+* R') (ρ' : R' →+* R'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

theorem map_id2 (C : SaturatedFiltration R g) : C.map (RingHom.id R) = C := rfl

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem map_mem_span_of_mem_span2 (C : SaturatedFiltration R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem is_standard_map3 {C : SaturatedFiltration R g} (hC : C.IsStandard) (ρ : R →+* R') : (C.map ρ).IsStandard where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    rw [coeff_map2, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  coeffSingle j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.coeffSingle j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact map_mem_span_of_mem_span2 C ρ (hC.mul i j)

theorem matched_and_isUnit_of_subsingleton [Subsingleton R] (C : SaturatedFiltration R g) : C.MatchedGenerated ∧ IsUnit C.base_scale_input :=
  ⟨⟨HahnSeries.ext (funext fun _ => Subsingleton.elim _ _), fun _ _ _ => Subsingleton.elim _ _⟩,
    isUnit_of_subsingleton _⟩

theorem isCompleteSectionFamily_map (cells : CellDecomposition) (hg : 0 < g) (ρ : R →+* R') (C : SaturatedFiltration R g) {ι : Type}
    (C' : ι → SaturatedFiltration R g) (hs : IsUnit (small g : R)) (hC : C.IsStandard) (hRefines3 : C.IsCompleteSectionFamily C') :
    (C.map ρ).IsCompleteSectionFamily fun a => (C' a).map ρ := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := hRefines3.1 a
    have hSt := (cells.hSeriesAux2 R g C hg hs hC).1 _ b (C' a) hb.1
    have hSt2 : (C.map ρ).IsNormalizedBasisChange (C' a).order_nonpos_and_gap_encard_eq (ρ ∘ b) ((C' a).map ρ) := hSt.2.2 R' ρ
    refine ⟨ρ ∘ b, hSt2, ?_⟩
    by_cases hR' : Nontrivial R'
    · have : Nontrivial R := ρ.domain_nontrivial
      obtain ⟨P, m, hP⟩ := cells.hSeriesEstimates R g C (C' a).order_nonpos_and_gap_encard_eq hg hs hC
      have h1 := (hP R (RingHom.id R) b).1 ⟨C' a, by rw [map_id2]; exact hb⟩
      obtain ⟨C'', hC''⟩ : ∃ C'', (C.map ρ).IsGlobalSection (C' a).order_nonpos_and_gap_encard_eq (ρ ∘ b) C'' := by
        refine (hP R' ρ (ρ ∘ b)).2 ⟨?_, fun i => ?_⟩
        · have h := h1.1.map ρ
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id] at h
        · have h := congrArg ρ (h1.2 i)
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id, map_zero] at h
      have hs' : IsUnit (small g : R') := by simpa using hs.map ρ
      have he := ((cells.hSeriesAux2 R' g (C.map ρ) hg hs' (is_standard_map3 hC ρ)).1 _ _ _
        hC''.1).2.1 _ hSt2
      show ((C' a).map ρ).MatchedGenerated ∧ IsUnit ((C' a).map ρ).base_scale_input
      rw [he]; exact hC''.2
    · have : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hR'
      exact matched_and_isUnit_of_subsingleton _
  · rw [map_map2] at hD
    obtain ⟨a, rfl⟩ := hRefines3.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

theorem exists_split_complete_section_family (cells : CellDecomposition) (hg : 0 < g) {K : Type} [Field K] [CharZero K] (C : SaturatedFiltration K g)
    (hC : C.IsStandard) (P : (K →+* K) → Prop)
    (hP : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ∃ τ : L →+* K, P (τ.comp (algebraMap K L))) :
    ∃ τ : K →+* K, P τ ∧ ∃ (r : ℕ) (C' : Fin r → SaturatedFiltration K g), (C.map τ).IsCompleteSectionFamily C' := by
  have hs : IsUnit (small g : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have : FaithfulSMul K (AlgebraicClosure K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨T, hT⟩ := cells.hExtensionData K (AlgebraicClosure K) g C hg hs hC
  let L := IntermediateField.adjoin K (T : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨r, C'', hC''⟩ := hT L.toSubalgebra (IntermediateField.subset_adjoin _ _)
  obtain ⟨τ, hτ⟩ := hP L hfd
  let i : L.toSubalgebra →+* L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs' : IsUnit (small g : L.toSubalgebra) := by simpa using hs.map (algebraMap K L.toSubalgebra)
  have h := isCompleteSectionFamily_map cells hg (τ.comp i) _ C'' hs' (is_standard_map3 hC _) hC''
  rw [map_map2] at h
  exact ⟨τ.comp (algebraMap K L), hτ, r, _, h⟩

end complete_section_family_step

theorem complete_section_family_step : SectionFamilyExistenceStep := by
  intro cells hCellProp g hg
  refine ⟨fun R R' ι _ _ ρ C C' hs hC hRefines3 => complete_section_family_step.isCompleteSectionFamily_map cells hg ρ C C' hs hC hRefines3,
    fun G C hC => ?_⟩
  obtain ⟨τ, ⟨N, hN, hτ⟩, r, C', h⟩ := complete_section_family_step.exists_split_complete_section_family cells hg C hC
    (fun τ => ∃ N > 0, G.IsPowerSubstitution N τ) fun L _ _ hfd => by
      obtain ⟨N, hN, τ, hτ⟩ := hCellProp G L hfd
      exact ⟨τ, N, hN, hτ⟩
  exact ⟨N, hN, τ, r, C', hτ, h⟩

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
