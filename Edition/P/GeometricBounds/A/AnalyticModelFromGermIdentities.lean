/- Reading edition
Converts finitely many germ identities into simultaneous equalities on a punctured disk to
construct an analytic model with the prescribed specialization at zero.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2

open Genus2.LocalModelGrowth
open Genus2.LocalModelGrowth Set Cone Genus2
open scoped LaurentSeries

namespace analytic_model_from_germ

open Filter Topology Metric

theorem map_map2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : Genus2.SaturatedFiltration R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [Genus2.SaturatedFiltration.map, Genus2.SaturatedFiltration.mk.injEq, true_and]
  funext j
  ext n
  simp

theorem coordinate_map_apply {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : PointedFiltration R g n)
    (ρ : R →+* R') (p : PointedFiltrationCoord n) : (M.map ρ).coordinate9 p = ρ (M.coordinate9 p) := by
  rcases p with p | q <;> rfl

theorem natCast_isUnit_rat_subalgebra_subring {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S.toSubring) := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem : (n : K)⁻¹ ∈ S.toSubring := by
    rw [Subalgebra.mem_toSubring]
    have h : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [h]
    exact S.algebraMap_mem _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  simp [hK]

theorem isUnit_natCast_of_ne {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (n : ℕ)
    (hn : n ≠ 0) : IsUnit (n : S) := by
  have h := (Ne.isUnit (Nat.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ S)
  simpa using h

theorem eventually_eq_of_punctured_germ_eq {f h : ℂ → ℂ}
    (H : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = (h : Germ (𝓝[≠] (0 : ℂ)) ℂ)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = h t :=
  Filter.Germ.coe_eq.1 H

theorem exists_punctured_ball_of_eventually {p : ℂ → Prop} (H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p t) :
    ∃ r > (0 : ℝ), ∀ t ∈ ball (0 : ℂ) r \ {0}, p t := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 H)
  exact ⟨r, hr, fun t ht => h t ht.1 ht.2⟩

theorem ringHom_ext_of_rat_adjoin_eq_top {R B : Type} [CommRing R] [Algebra ℚ R] [CommRing B] [Algebra ℚ B]
    {t : Set R} (ht : Algebra.adjoin ℚ t = ⊤) (φ₁ φ₂ : R →+* B) (h : ∀ a ∈ t, φ₁ a = φ₂ a) :
    φ₁ = φ₂ := by
  have H := AlgHom.ext_of_adjoin_eq_top ht (φ₁ := φ₁.toRatAlgHom) (φ₂ := φ₂.toRatAlgHom) h
  ext x
  exact DFunLike.congr_fun H x

theorem exists_radius_germ_eval_compat (G : GermFieldModel) {R S : Type} [CommRing R] [CommRing S]
    (t : Finset R) (rhoRestrict : R →+* S) (ιS : S →+* G.K) (E : ℂ → S →+* ℂ) (ρ : ℂ → R →+* ℂ) (N : ℕ)
    (sUnit : S) (hE : ∀ a, G.ι (ιS a) = (fun s => E s a : ℂ → ℂ))
    (hRhoEval4 : ∀ a, G.ι (ιS (rhoRestrict a)) = (fun s => ρ (s ^ N) a : ℂ → ℂ))
    (hs : G.ι (ιS sUnit) = (id : ℂ → ℂ)) :
    ∃ r > (0 : ℝ), ∀ u ∈ ball (0 : ℂ) r \ {0},
      (∀ a ∈ t, E u (rhoRestrict a) = ρ (u ^ N) a) ∧ E u sUnit = u := by
  refine exists_punctured_ball_of_eventually (Filter.Eventually.and
    ((Filter.eventually_all_finset t).2 fun a _ => ?_) ?_)
  · refine eventually_eq_of_punctured_germ_eq ?_
    rw [← hE (rhoRestrict a)]
    exact hRhoEval4 a
  · refine eventually_eq_of_punctured_germ_eq ?_
    rw [← hE sUnit]
    exact hs

end analytic_model_from_germ

theorem analytic_model_from_germ : AnalyticModelFromInputs := by
  intro cellsAux G g n N e R _ _ _ M ρ ρ' D Φ hg hN hM hRhoEval4 hD hDCond hiso
  classical
  have cells := cellsAux.cells
  have hCellsProp := cellsAux.hPointEval
  have holdsAtLocal := cells.order_zero_constant_coeff.hReduce
  have hGenerate := cells.order_zero_constant_coeff.generate
  have uniformBound := cells.order_zero_constant_coeff.base2
  have hSmallNe : small g ≠ 0 := Nat.factorial_ne_zero _
  have hDAux := (holdsAtLocal G.O g D.toSaturatedFiltration hD.1).2.2.2.2.2.1 G.K G.O.subtype
  have hDStd : (D.toSaturatedFiltration.map G.O.subtype).IsStandard := hDAux.1
  have hDProp : (D.toSaturatedFiltration.map G.O.subtype).MatchedGenerated := hDAux.2.2.1 hDCond
  have hMStd : (M.toSaturatedFiltration.map ρ').IsStandard := ((holdsAtLocal R g M.toSaturatedFiltration hM.1).2.2.2.2.2.1 G.K ρ').1
  obtain ⟨T, hT⟩ := cellsAux.basis_change_specialises G.K g (M.toSaturatedFiltration.map ρ') (D.toSaturatedFiltration.map G.O.subtype)
    (G.s ^ e) Φ hg hiso.1 hDProp.1
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℚ R).FG)
  let extra : Finset G.K := T ∪ {(G.s : G.K), ((G.s⁻¹ : G.Kˣ) : G.K)} ∪
    (Genus2.coordinateBox g).image (fun p => ((D.c p.1 p.2 : G.O) : G.K))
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
  let C₀ : Genus2.SaturatedFiltration S g := M.toSaturatedFiltration.map rhoRestrict
  have hC0Std : C₀.IsStandard := ((holdsAtLocal R g M.toSaturatedFiltration hM.1).2.2.2.2.2.1 S rhoRestrict).1
  have hC0Map : C₀.map ιS = M.toSaturatedFiltration.map ρ' := by
    simp only [C₀, analytic_model_from_germ.map_map2, hCompEq]
  have hCoeffMem : ∀ j w, (D.toSaturatedFiltration.map G.O.subtype).c j w ∈ S.toSubring := by
    refine (hGenerate G.K S.toSubring g (D.toSaturatedFiltration.map G.O.subtype) hg
      (analytic_model_from_germ.natCast_isUnit_rat_subalgebra_subring S _ hSmallNe) hDStd).2 hDProp ?_
    intro p hp
    rw [Subalgebra.mem_toSubring]
    exact hex _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
  obtain ⟨mappedFiltration, hMappedProp, hMappedEq, -, -⟩ :=
    (holdsAtLocal G.K g (D.toSaturatedFiltration.map G.O.subtype) hDStd).2.2.2.2.2.2 S ιS hIotaInj
      (fun j w => ⟨⟨_, hCoeffMem j w⟩, rfl⟩)
  obtain ⟨Φ₀, hPhi0Spec⟩ := hT S ιS C₀ mappedFiltration μ₀ hIotaInj
    (fun x hx => ⟨⟨x, hex x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))⟩, rfl⟩)
    (analytic_model_from_germ.isUnit_natCast_of_ne S _ hSmallNe) hC0Std hMappedProp hC0Map hMappedEq hμ₀
  obtain ⟨Φ', hPhiPrimeProp, hPhiPrimeSpec⟩ := (((uniformBound S).2 μ₀).2 Φ₀ hPhi0Spec.1).2.2.1 G.K ιS
  have hMuMap : Units.map (ιS : S →* G.K) μ₀ = G.s ^ e := Units.ext hμ₀
  have hEquivariant3 : (M.toSaturatedFiltration.map ρ').EquivariantBasisChanges (D.toSaturatedFiltration.map G.O.subtype) (G.s ^ e) Φ' := by
    have H := ((holdsAtLocal S g C₀ hC0Std).2.2.2.2.2.1 G.K ιS).2.2.2.2 mappedFiltration μ₀ Φ₀ Φ' hMappedProp hPhi0Spec hPhiPrimeProp hPhiPrimeSpec
    rw [hC0Map, hMappedEq, hMuMap] at H
    exact H
  have hPhiEq : Φ' = Φ := (cells.hNormalFormData G.K g (M.toSaturatedFiltration.map ρ') (G.s ^ e) hMStd).1 _ Φ' Φ hg
    (Nat.cast_ne_zero.2 hSmallNe) hEquivariant3 hiso.1
  have hUniqueLift : ∀ i, ∃! p' : ℕ → S, StepBounds.IsPoint2 mappedFiltration p' ∧
      ∀ j, (rhoRestrict ∘ M.val i) j = StepBounds.nonpositiveCoeffPairing p' (Φ₀ (C₀.f j)) := by
    intro i
    have hp := (((hCellsProp R g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 S rhoRestrict).1
    exact (((hCellsProp S g C₀ hC0Std).2 (rhoRestrict ∘ M.val i) hp).2.2.2.2.2 mappedFiltration μ₀ Φ₀ hMappedProp hPhi0Spec).1
  choose entryVals hEntries6 _ using hUniqueLift
  let D₀ : PointedFiltration S g n := ⟨mappedFiltration, entryVals⟩
  have hCompVal : ∀ i, ιS ∘ entryVals i = G.O.subtype ∘ D.val i := by
    intro i
    have hValStd := (((hCellsProp R g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.1 G.K ρ').1
    have hU := (((hCellsProp G.K g (M.toSaturatedFiltration.map ρ') hMStd).2 (ρ' ∘ M.val i) hValStd).2.2.2.2.2
      (D.toSaturatedFiltration.map G.O.subtype) (G.s ^ e) Φ hDStd hiso.1).1
    refine hU.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have h := (((hCellsProp S g mappedFiltration hMappedProp).2 (entryVals i) (hEntries6 i).1).2.2.2.2.1 G.K ιS).1
      rwa [hMappedEq] at h
    · intro j
      have h1 := (hEntries6 i).2 j
      have h2 := (((hCellsProp S g mappedFiltration hMappedProp).2 (entryVals i) (hEntries6 i).1).2.2.2.2.1 G.K ιS).2 (Φ₀ (C₀.f j))
      rw [← hPhiEq, ← hC0Map]
      show ρ' (M.val i j) = StepBounds.nonpositiveCoeffPairing (ιS ∘ entryVals i) (Φ' ((C₀.f j).map ιS))
      rw [hPhiPrimeSpec, h2, ← h1]
      rfl
    · exact (((hCellsProp G.O g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 G.K G.O.subtype).1
    · exact hiso.2 i
  have hDetEq : ∀ p, ((D₀.coordinate9 p : S) : G.K) = ((D.coordinate9 p : G.O) : G.K) := by
    intro p
    rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · exact congrArg (fun K => Genus2.SaturatedFiltration.c K j w) hMappedEq
    · exact congrFun (hCompVal i) j
  obtain ⟨r₀, hr₀, E, hE⟩ := cellsAux.local_family G S hSFG
  obtain ⟨r₁, hr₁, hr₁'⟩ := analytic_model_from_germ.exists_radius_germ_eval_compat G t rhoRestrict ιS E ρ N (sUnit : S)
    (fun a => (hE a).2.1) (fun a => hRhoEval4 a) G.coord
  set r := min r₀ r₁
  have hrPos : 0 < r := lt_min hr₀ hr₁
  have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hCompPow : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, (E u).comp rhoRestrict = ρ (u ^ N) := by
    intro u hu
    have hu' : u ∈ Metric.ball (0 : ℂ) r₁ \ {0} :=
      ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩
    exact analytic_model_from_germ.ringHom_ext_of_rat_adjoin_eq_top ht _ _ fun a ha => (hr₁' u hu').1 a ha
  have hMapPow : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, C₀.map (E u) = M.toSaturatedFiltration.map (ρ (u ^ N)) := by
    intro u hu
    simp only [C₀, analytic_model_from_germ.map_map2, hCompPow u hu]
  have hEvalUnit : ∀ u ∈ Metric.ball (0 : ℂ) r \ {0}, E u (sUnit : S) = u := fun u hu =>
    (hr₁' u ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩).2
  let phiFamily := fun u : ℂ => ((uniformBound S).2 μ₀).2 Φ₀ hPhi0Spec.1 |>.2.2.1 ℂ (E u)
  let M' : ℂ → PointedFiltration ℂ g n := fun u => if u = 0 then D.map G.ev else D₀.map (E u)
  let Ψ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩ := fun u => if u = 0 then AlgEquiv.refl else (phiFamily u).choose
  have hCornerEq : mappedFiltration.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq := congrArg Genus2.SaturatedFiltration.order_nonpos_and_gap_encard_eq hMappedEq
  refine ⟨M', ⟨hN, r, hrPos, ?_, ?_, Ψ, ?_, ?_⟩, by simp [M']⟩
  · intro p
    have hmem : (D₀.coordinate9 p : S).1 ∈ G.O := by rw [hDetEq]; exact (D.coordinate9 p).2
    refine (((hE (D₀.coordinate9 p)).2.2 hmem).mono hball).congr fun u _ => ?_
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte, analytic_model_from_germ.coordinate_map_apply, Function.update_self]
      exact congrArg G.ev (Subtype.ext (hDetEq p).symm)
    · simp only [M', hu, ↓reduceIte, analytic_model_from_germ.coordinate_map_apply, Function.update_of_ne hu]
  · intro u _
    by_cases hu : u = 0
    · subst hu
      simp only [M', ↓reduceIte]
      refine ⟨trivial, ((holdsAtLocal G.O g D.toSaturatedFiltration hD.1).2.2.2.2.2.1 ℂ G.ev).1, fun i => ?_⟩
      exact (((hCellsProp G.O g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 ℂ G.ev).1
    · simp only [M', hu, ↓reduceIte]
      refine ⟨hCornerEq, ((holdsAtLocal S g mappedFiltration hMappedProp).2.2.2.2.2.1 ℂ (E u)).1, fun i => ?_⟩
      exact (((hCellsProp S g mappedFiltration hMappedProp).2 (entryVals i) (hEntries6 i).1).2.2.2.2.1 ℂ (E u)).1
  · intro j l
    refine ((hE ((Φ₀ (C₀.f j)).coeff l)).1.continuousOn.mono
      (Set.sdiff_subset_sdiff_left hball)).congr fun u hu => ?_
    have hu0 : u ≠ 0 := hu.2
    simp only [Ψ, hu0, ↓reduceIte]
    show ((phiFamily u).choose ((M.toSaturatedFiltration.map (ρ (u ^ N))).f j)).coeff l = _
    rw [← hMapPow u hu]
    show ((phiFamily u).choose ((C₀.f j).map (E u))).coeff l = _
    rw [(phiFamily u).choose_spec.2]
    rfl
  · intro u hu
    have hu' : (u : ℂ) ∈ Metric.ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hu, u.ne_zero⟩
    have hspec := (phiFamily u).choose_spec
    have H := ((holdsAtLocal S g C₀ hC0Std).2.2.2.2.2.1 ℂ (E u)).2.2.2.2 mappedFiltration μ₀ Φ₀ (phiFamily u).choose hMappedProp hPhi0Spec
      hspec.1 hspec.2
    have hRhoEval : ∀ i j, ρ ((u : ℂ) ^ N) (M.val i j) =
        StepBounds.nonpositiveCoeffPairing (E u ∘ entryVals i) ((phiFamily u).choose ((C₀.f j).map (E u))) := by
      intro i j
      have h1 := (hEntries6 i).2 j
      have h2 := (((hCellsProp S g mappedFiltration hMappedProp).2 (entryVals i) (hEntries6 i).1).2.2.2.2.1 ℂ (E u)).2 (Φ₀ (C₀.f j))
      rw [hspec.2, h2, ← h1, ← hCompPow u hu']
      rfl
    have hUnitPow : Units.map ((E u) : S →* ℂ) μ₀ = u ^ e := by
      have h1 : Units.map ((E u) : S →* ℂ) sUnit = u := Units.ext (hEvalUnit u hu')
      simp only [μ₀, map_zpow, h1]
    simp only [Ψ, M', u.ne_zero, ↓reduceIte]
    generalize (phiFamily u).choose = choiceMap at H hRhoEval ⊢
    rw [hUnitPow, hMapPow u hu'] at H
    refine ⟨H, fun i j => ?_⟩
    show ρ ((u : ℂ) ^ N) (M.val i j) =
      StepBounds.nonpositiveCoeffPairing (E u ∘ entryVals i) (choiceMap ((M.toSaturatedFiltration.map (ρ ((u : ℂ) ^ N))).f j))
    rw [← hMapPow u hu']
    exact hRhoEval i j

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
