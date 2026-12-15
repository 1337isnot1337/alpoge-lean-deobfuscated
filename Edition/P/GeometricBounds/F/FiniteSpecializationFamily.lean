/- Reading edition
Combines cell decomposition, meromorphic germ facts, tower approximation, and basis-change
descent to construct a punctured-ball filtration family extending continuously to the
specialized residue filtration at the origin.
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

namespace finite_specialization_family_step

theorem map_map2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : SaturatedFiltration R g) (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem map_c3 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : SaturatedFiltration R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

theorem is_unit_nat_cast_to_subring {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem is_unit_nat_cast_subalgebra {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem eventually_eq_of_germ_eq {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem exists_punctured_ball_of_eventually {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem ring_hom_ext_of_adjoin_eq_top {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

end finite_specialization_family_step

theorem finite_specialization_family_step : FiniteSpecializationStep := by
  intro cells hlBound2 reps descend G g N e R _ _ _ C ρ ρ' D Φ hg hN hC hGenusLink2 hD hSumBound hiso
  classical
  have holdsAtLocal := cells.order_zero_constant_coeff.hReduce
  have hGenerate := cells.order_zero_constant_coeff.generate
  have uniformBound := cells.order_zero_constant_coeff.base2
  have hSmallNeZero : small g ≠ 0 := Nat.factorial_ne_zero _
  have hDAux := (holdsAtLocal G.O g D hD).2.2.2.2.2.1 G.K G.O.subtype
  have hStandard : (D.map G.O.subtype).IsStandard := hDAux.1
  have hMatched : (D.map G.O.subtype).MatchedGenerated := hDAux.2.2.1 hSumBound
  obtain ⟨T, hT⟩ := descend G.K g (C.map ρ') (D.map G.O.subtype) (G.s ^ e) Φ hg hiso hMatched.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (coordinateBox g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
  let S : Subalgebra ℚ G.K := (⊤ : Subalgebra ℚ R).map ρ'.toRatAlgHom ⊔
    Algebra.adjoin ℚ (extra : Set G.K)
  have hSFG : S.FG := (Subalgebra.FG.map _ ⟨t, ht⟩).sup (Subalgebra.fg_adjoin_finset _)
  have hRhoMem : ∀ a, ρ' a ∈ S := fun a =>
    (le_sup_left : _ ≤ S) (Subalgebra.mem_map.2 ⟨a, Algebra.mem_top, rfl⟩)
  have hex : ∀ x ∈ extra, x ∈ S := fun x hx =>
    (le_sup_right : _ ≤ S) (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
  have hsS : (G.s : G.K) ∈ S := hex _ (by simp [extra])
  have hSInvMem : ((G.s⁻¹ : G.Kˣ) : G.K) ∈ S := hex _ (by simp [extra])
  let ιS : S →+* G.K := (S.val : S →+* G.K)
  have hIotaInj : Function.Injective ιS := Subtype.val_injective
  let rhoRestrict : R →+* S := ρ'.codRestrict S hRhoMem
  have hCompEq : ιS.comp rhoRestrict = ρ' := by ext x; rfl
  let sUnit : Sˣ := ⟨⟨G.s, hsS⟩, ⟨_, hSInvMem⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  let μ₀ : Sˣ := sUnit ^ e
  have hUnitMap : Units.map (ιS : S →* G.K) sUnit = G.s := Units.ext rfl
  have hμ₀ : ιS (μ₀ : S) = ((G.s ^ e : G.Kˣ) : G.K) := by
    rw [← hUnitMap, ← map_zpow]
    rfl
  let C₀ : SaturatedFiltration S g := C.map rhoRestrict
  have hC0Standard : C₀.IsStandard := ((holdsAtLocal R g C hC).2.2.2.2.2.1 S rhoRestrict).1
  have hMapEq : C₀.map ιS = C.map ρ' := by
    simp only [C₀, finite_specialization_family_step.map_map2, hCompEq]
  have hCoeffMem : ∀ j w, (D.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (hGenerate G.K S.toSubring g (D.map G.O.subtype) hg
      (finite_specialization_family_step.is_unit_nat_cast_to_subring S _ hSmallNeZero) hStandard).2 hMatched ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨D₀, hD0Standard, hDZeroMap, -, -⟩ := (holdsAtLocal G.K g (D.map G.O.subtype) hStandard).2.2.2.2.2.2 S ιS hIotaInj
    (fun j w => ⟨⟨_, hCoeffMem j w⟩, rfl⟩)
  obtain ⟨Φ₀, hPhi0⟩ := hT S ιS C₀ D₀ μ₀ hIotaInj
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (finite_specialization_family_step.is_unit_nat_cast_subalgebra S _ hSmallNeZero) hC0Standard hD0Standard hMapEq hDZeroMap hμ₀
  obtain ⟨r₀, hr₀, E, hE⟩ := reps G S hSFG
  have hEventually : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (∀ a ∈ t, E u (rhoRestrict a) = ρ (u ^ N) a) ∧ E u (sUnit : S) = u := by
    refine Filter.Eventually.and ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_
    · refine finite_specialization_family_step.eventually_eq_of_germ_eq ?_
      rw [← (hE (rhoRestrict a)).2.1]
      exact hGenusLink2 a
    · refine finite_specialization_family_step.eventually_eq_of_germ_eq ?_
      rw [← (hE (sUnit : S)).2.1]
      exact G.coord
  obtain ⟨r₁, hr₁, hr₁'⟩ := finite_specialization_family_step.exists_punctured_ball_of_eventually hEventually
  have hMapAgree : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, C₀.map (E u) = C.map (ρ (u ^ N)) := by
    intro u hu
    have hu' : u ∈ ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    have hh : (E u).comp rhoRestrict = ρ (u ^ N) :=
      finite_specialization_family_step.ring_hom_ext_of_adjoin_eq_top ht _ _ fun a ha => (hr₁' u hu').1 a ha
    simp only [C₀, finite_specialization_family_step.map_map2, hh]
  have hEtaEval : ∀ u ∈ ball (0 : ℂ) (min r₀ r₁) \ {0}, E u (sUnit : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  set r := min r₀ r₁
  have hrPos : 0 < r := lt_min hr₀ hr₁
  have hball : ball (0 : ℂ) r ⊆ ball 0 r₀ := Metric.ball_subset_ball (min_le_left _ _)
  let phiFamily := fun u : ℂ => ((uniformBound S).2 μ₀).2 Φ₀ hPhi0.1 |>.2.2.1 ℂ (E u)
  let C' : ℂ → SaturatedFiltration ℂ g := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (phiFamily u).choose
  have hCornerEq : D₀.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq := congrArg SaturatedFiltration.order_nonpos_and_gap_encard_eq hDZeroMap
  have hCoeffEq : ∀ j w, ((D₀.c j w : S) : G.K) = ((D.c j w : G.O) : G.K) := fun j w =>
    congrArg (fun K => SaturatedFiltration.c K j w) hDZeroMap
  refine ⟨C', ⟨hN, r, hrPos, ?_, ?_, Ψ, ?_, ?_⟩, by simp [C']⟩
  · intro j w
    have hmem : (D₀.c j w : S).1 ∈ G.O := by rw [hCoeffEq]; exact (D.c j w).2
    refine (((hE (D₀.c j w)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte, finite_specialization_family_step.map_c3, Function.update_self]
      exact congrArg G.ev (Subtype.ext (hCoeffEq j w).symm)
    · simp only [C', hu, ↓reduceIte, finite_specialization_family_step.map_c3, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [C', ↓reduceIte]
      exact ⟨trivial, ((holdsAtLocal G.O g D hD).2.2.2.2.2.1 ℂ G.ev).1⟩
    · simp only [C', hu, ↓reduceIte]
      exact ⟨hCornerEq, ((holdsAtLocal S g D₀ hD0Standard).2.2.2.2.2.1 ℂ (E u)).1⟩
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    rw [← hMapAgree u hu]
    show ((phiFamily u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(phiFamily u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (phiFamily u).choose_spec
    have H := ((holdsAtLocal S g C₀ hC0Standard).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 D₀ μ₀ Φ₀ (phiFamily u).choose hD0Standard hPhi0
      hspec.1 hspec.2
    have hUnitPow : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) sUnit = u := Units.ext (hEtaEval u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, C', u.ne_zero, ↓reduceIte]
    generalize (phiFamily u).choose = phiLift at H ⊢
    rw [hUnitPow, hMapAgree u hu'] at H
    exact H

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
