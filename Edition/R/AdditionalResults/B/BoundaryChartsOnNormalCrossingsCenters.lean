/- Reading edition
Constructs affine Jacobian charts on opens of a normal crossings center where restricted
boundary ideals are units or distinct coordinate ideals whose generators vanish at the
chosen point.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem bind_filter_some_imp {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n}
    (h : o.bind (fun elem5 => if P elem5 then none else some elem5) = some j) : o = some j ∧ ¬ P j := by
  cases o with
  | none => simp at h
  | some elem5 =>
    by_cases hb : P elem5
    · simp [hb] at h
    · simp [hb] at h
      subst h
      exact ⟨rfl, hb⟩

private theorem pred_of_bind_filter_none {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n} (hg : o = some j)
    (h : o.bind (fun elem5 => if P elem5 then none else some elem5) = none) : P j := by
  subst hg
  by_contra hb
  simp [hb] at h

private theorem eq_top_of_affine_ideals_eq_top {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ W : X.affineOpens, I.ideal W = ⊤) : I = ⊤ := by
  have hIdealTop : I.ideal = (⊤ : X.IdealSheafData).ideal := by
    funext W
    have htop : (⊤ : X.IdealSheafData).ideal W = ⊤ := rfl
    rw [h W, htop]
  exact Scheme.IdealSheafData.ext hIdealTop

private theorem mem_support_iff_avoid_basic_opens {X : Scheme.{u}} (I : X.IdealSheafData)
    {x : ↥X} {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal ⟨U, hU⟩, x ∉ X.basicOpen f := by
  have h0 : x ∈ I.support ↔
      x ∈ X.zeroLocus (↑(I.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hx
  rw [h0, Scheme.mem_zeroLocus_iff]
  exact Iff.rfl

private theorem mem_basic_open_iff_not_mem_prime_ideal2 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (x : ↥U) :
    (x : ↥X) ∈ X.basicOpen f ↔ f ∉ (hU.primeIdealOf x).asIdeal := by
  have h2 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
      (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) = (x : ↥X) :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_primeIdealOf hU x
  have h1 : AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f
      = PrimeSpectrum.basicOpen f :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_basicOpen hU f
  constructor
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x
        ∈ AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f := by
      show (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f
      rw [h2]
      exact hx
    rw [h1] at hmem
    exact (PrimeSpectrum.mem_basicOpen f _).mp hmem
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hx
    rw [← h1] at hmem
    have h3 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f := hmem
    rw [h2] at h3
    exact h3

private theorem mem_support_of_not_mem_basic_open {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hg : x ∉ X.basicOpen g) : x ∈ I.support := by
  rw [mem_support_iff_avoid_basic_opens I hU hx]
  intro f hf
  rw [hI, Ideal.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  have hle : X.basicOpen (g * a) ≤ X.basicOpen g := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  exact fun hc => hg (hle hc)

private theorem generator_mem_prime_of_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hs : x ∈ I.support) :
    g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h := (mem_support_iff_avoid_basic_opens I hU hx).mp hs g
    (by rw [hI]; exact Ideal.mem_span_singleton_self g)
  by_contra hc
  exact h ((mem_basic_open_iff_not_mem_prime_ideal2 hU g ⟨x, hx⟩).mpr hc)

private theorem subscheme_image_mem_support {W : Scheme.{u}} (Z : W.IdealSheafData)
    (z : ↥Z.subscheme) : Z.subschemeι.base z ∈ Z.support := by
  have h : Z.subschemeι.base z ∈ Set.range Z.subschemeι.base := ⟨z, rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at h

private theorem restrict_eq_top_on_generator_open {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (I : X.IdealSheafData) (f : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {f}) {V : X.Opens} (hVLeBasic : V ≤ X.basicOpen f) :
    restrictIdeal2 I V = ⊤ := by
  have hBasicLe : X.basicOpen f ≤ U := X.basicOpen_le f
  have hVU : V ≤ U := hVLeBasic.trans hBasicLe
  rw [restrict_ideal_eq_comap]
  refine eq_top_of_affine_ideals_eq_top _ ?_
  intro subOpen
  have e : (subOpen : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ U := fun x _ => hVU x.2
  have e' : (subOpen : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ X.basicOpen f := fun x _ => hVLeBasic x.2
  rw [Scheme.IdealSheafData.comap_ideal_eq_span_image I V.ι ⟨U, hU⟩ subOpen e {f} hI,
    Set.image_singleton, Ideal.span_singleton_eq_top]
  have hfac : V.ι.appLE U (subOpen : (V.toScheme).Opens) e
      = X.presheaf.map (homOfLE hBasicLe).op ≫
        V.ι.appLE (X.basicOpen f) (subOpen : (V.toScheme).Opens) e' := by
    rw [Scheme.Hom.map_appLE]
  have hcp : ((X.presheaf.map (homOfLE hBasicLe).op ≫
        V.ι.appLE (X.basicOpen f) (subOpen : (V.toScheme).Opens) e').hom) f
      = (V.ι.appLE (X.basicOpen f) (subOpen : (V.toScheme).Opens) e').hom
          ((X.presheaf.map (homOfLE hBasicLe).op).hom f) := rfl
  rw [hfac, hcp]
  exact IsUnit.map _ (X.toRingedSpace.isUnit_res_basicOpen f)

private def complementIndexOption (m : ℕ) (S : Finset (Fin m)) (t : Fin m) : Option (Fin (m - S.card)) :=
  if h : t ∈ S then none else some (Classical.choose (exists_complement_index m S h))

private theorem complement_index_option_eq (m : ℕ) (S : Finset (Fin m)) (t : Fin m) :
    complementIndexOption m S t =
      if h : t ∈ S then none else some (Classical.choose (exists_complement_index m S h)) :=
  rfl

private theorem complement_index_option_eq_some_iff (m : ℕ) (S : Finset (Fin m)) {t : Fin m}
    {j : Fin (m - S.card)} : complementIndexOption m S t = some j ↔ complementIndex2 m S j = t := by
  constructor
  · intro h
    by_cases ht : t ∈ S
    · rw [complement_index_option_eq, dif_pos ht] at h
      simp at h
    · rw [complement_index_option_eq, dif_neg ht] at h
      have hj : Classical.choose (exists_complement_index m S ht) = j := Option.some.inj h
      have hspec := Classical.choose_spec (exists_complement_index m S ht)
      rw [hj] at hspec
      exact hspec
  · intro h
    have ht : t ∉ S := by
      rw [← h]
      exact complement_index_not_mem m S j
    rw [complement_index_option_eq, dif_neg ht]
    have hspec := Classical.choose_spec (exists_complement_index m S ht)
    have heq : Classical.choose (exists_complement_index m S ht) = j :=
      (complementIndex2 m S).injective (by rw [hspec, h])
    rw [heq]

private theorem eq_some_of_bind_complement_some (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (j : Fin (m - S.card)) (h : o.bind (complementIndexOption m S) = some j) :
    o = some (complementIndex2 m S j) := by
  cases o with
  | none => simp at h
  | some t =>
    have h' : complementIndexOption m S t = some j := h
    rw [(complement_index_option_eq_some_iff m S).mp h']

private theorem eq_none_of_bind_complement_none (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (hnot : ∀ t, o = some t → t ∉ S) (h : o.bind (complementIndexOption m S) = none) : o = none := by
  cases o with
  | none => rfl
  | some t =>
    exfalso
    have h' : complementIndexOption m S t = none := h
    rw [complement_index_option_eq, dif_neg (hnot t rfl)] at h'
    simp at h'

section Pullback

variable {Y Y' : Scheme.{u}} {k : Type u} [Field k] {p : Y ⟶ Spec (CommRingCat.of k)}
  {V : Y.Opens} {n : ℕ}

theorem restrict_chart_comp_projection (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (morphismRestrict f V ≫ c.map) ≫ affineSpaceProjection2 k n = (f ⁻¹ᵁ V).ι ≫ (f ≫ p) := by
  rw [Category.assoc, c.map_comp2, ← Category.assoc, morphismRestrict_ι, Category.assoc]

theorem etale_restrict_chart_map (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    Etale (morphismRestrict f V ≫ c.map) := by
  have h0 : IsOpenImmersion (morphismRestrict f V ≫ V.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  have h1 : IsOpenImmersion (morphismRestrict f V) :=
    IsOpenImmersion.of_comp (morphismRestrict f V) V.ι
  have h2 : Etale c.map := c.etale2
  have h3 : Etale (morphismRestrict f V) := inferInstance
  infer_instance

def EtaleCoordinateChart.restrictAlongOpenImmersion (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    EtaleCoordinateChart (f ≫ p) (f ⁻¹ᵁ V) n :=
  ⟨morphismRestrict f V ≫ c.map, restrict_chart_comp_projection c f,
    etale_restrict_chart_map c f⟩

theorem EtaleCoordinateChart.restrict_along_open_immersion_map (c : EtaleCoordinateChart p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (c.restrictAlongOpenImmersion f).map = morphismRestrict f V ≫ c.map :=
  rfl

private theorem restrict_comap_coordinate_ideal (c : EtaleCoordinateChart p V n)
    (f : Y' ⟶ Y) [IsOpenImmersion f] (D : Y.IdealSheafData) (S : Finset (Fin n))
    (h : restrictIdeal2 D V = c.coordinateIdeal S) :
    restrictIdeal2 (D.comap f) (f ⁻¹ᵁ V) = (c.restrictAlongOpenImmersion f).coordinateIdeal S := by
  have h1 : (c.restrictAlongOpenImmersion f).coordinateIdeal S
      = (c.coordinateIdeal S).comap (morphismRestrict f V) := by
    rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap,
      EtaleCoordinateChart.restrict_along_open_immersion_map, Scheme.IdealSheafData.comap_comp]
  rw [h1, ← h, restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]

end Pullback

theorem restrict_comap_eq_top {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (V : Y.Opens)
    (D : Y.IdealSheafData) (h : restrictIdeal2 D V = ⊤) :
    restrictIdeal2 (D.comap f) (f ⁻¹ᵁ V) = ⊤ := by
  have h1 : restrictIdeal2 (D.comap f) (f ⁻¹ᵁ V)
      = (restrictIdeal2 D V).comap (morphismRestrict f V) := by
    rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
      ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
  rw [h1, h, Scheme.IdealSheafData.comap_top]

theorem image_subset_of_irreducible_open {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {A O : Set α} {g : α → β} {C : Set β} (hA : IsIrreducible A)
    (hO : IsOpen O) (hNonempty17 : (A ∩ O).Nonempty) (hg : Continuous g) (hC : IsClosed C)
    (h : g '' (A ∩ O) ⊆ C) : g '' A ⊆ C := by
  have hsub : A ⊆ closure (A ∩ O) := by
    intro x hx
    rw [mem_closure_iff]
    intro u hu hxu
    obtain ⟨z, hz⟩ := hA.2 u O hu hO ⟨x, hx, hxu⟩ hNonempty17
    exact ⟨z, hz.2.1, hz.1, hz.2.2⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : g x ∈ g '' closure (A ∩ O) := ⟨x, hsub hx, rfl⟩
  exact closure_minimal h hC (image_closure_subset_closure_image hg h1)

section Normalize

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem exists_chart_with_vanishing_coords (F : List X.IdealSheafData) (y : ↥X) (U : X.Opens)
    (hU : IsAffineOpen U) (hyU : y ∈ U) {n : ℕ} (c : EtaleCoordinateChart p U n) (γ : ℕ → Option (Fin n))
    (hdesc : ∀ i, ∀ hi : i < F.length,
      (γ i = none → restrictIdeal2 (F[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → restrictIdeal2 (F[i]'hi) U = c.coordinateIdeal {j})
    (hinj : ∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') :
    ∃ (U' : X.Opens) (hU' : IsAffineOpen U') (hy' : y ∈ U') (n' : ℕ)
      (c' : EtaleCoordinateChart p U' n') (γ' : ℕ → Option (Fin n')),
      (∀ i, ∀ hi : i < F.length,
        (γ' i = none → restrictIdeal2 (F[i]'hi) U' = ⊤) ∧
          ∀ j, γ' i = some j → restrictIdeal2 (F[i]'hi) U' = c'.coordinateIdeal {j}) ∧
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ' i = some j → γ' i' = some j → i = i') ∧
      (∀ i, i < F.length → ∀ j, γ' i = some j →
        c'.coord2 j ∈ (hU'.primeIdealOf ⟨y, hy'⟩).asIdeal) := by
  classical
  set unitIndices : Finset (Fin n) :=
    Finset.univ.filter (fun j => c.coord2 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) with hRewrite22
  have hMemUnitIdx : ∀ j : Fin n, j ∈ unitIndices ↔ c.coord2 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro j
    rw [hRewrite22]
    simp
  set t : Γ(X, U) := ∏ j ∈ unitIndices, c.coord2 j with htDef2
  have ht : t ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    have hmem : ∀ j ∈ unitIndices, c.coord2 j ∈ Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      fun j hj => (hMemUnitIdx j).mp hj
    have hProdMem := Submonoid.prod_mem (Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) hmem
    rw [← htDef2] at hProdMem
    exact hProdMem
  have hUt : IsAffineOpen (X.basicOpen t) := hU.basicOpen t
  have hle : X.basicOpen t ≤ U := X.basicOpen_le t
  have hy' : y ∈ X.basicOpen t := (mem_basic_open_iff_not_mem_prime_ideal2 hU t ⟨y, hyU⟩).mpr ht
  have hBasicOpenMono : ∀ j ∈ unitIndices, X.basicOpen t ≤ X.basicOpen (c.coord2 j) := by
    intro j hj
    have hsplit : t = c.coord2 j * ∏ i ∈ unitIndices.erase j, c.coord2 i := by
      rw [htDef2]
      exact (Finset.mul_prod_erase unitIndices (fun i => c.coord2 i) hj).symm
    rw [hsplit, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨X.basicOpen t, hUt, hy', n, c.restrict2 hle,
    fun i => (γ i).bind (fun elem5 => if elem5 ∈ unitIndices then none else some elem5), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hA, hB⟩ := hdesc i hi
    constructor
    · intro hnone
      have hBindNone : (γ i).bind (fun elem5 => if elem5 ∈ unitIndices then none else some elem5) = none := hnone
      by_cases hg : γ i = none
      · exact restrict_ideal_top_of_le _ hle (hA hg)
      · obtain ⟨elem5, hj0⟩ := Option.ne_none_iff_exists'.mp hg
        have hb : elem5 ∈ unitIndices := pred_of_bind_filter_none (fun hJBound8 => hJBound8 ∈ unitIndices) hj0 hBindNone
        have hIdealSpan : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.coord2 elem5} := by
          rw [c.ideal_eq_span_coords hU _ _ (hB elem5 hj0), Finset.coe_singleton,
            Set.image_singleton]
        exact restrict_eq_top_on_generator_open hU _ (c.coord2 elem5) hIdealSpan (hBasicOpenMono elem5 hb)
    · intro j hj
      have hj' : (γ i).bind (fun elem5 => if elem5 ∈ unitIndices then none else some elem5) = some j := hj
      obtain ⟨hg, hb⟩ := bind_filter_some_imp (fun hJBound8 => hJBound8 ∈ unitIndices) hj'
      exact restrict_coordinate_ideal_of_le hle c _ _ (hB j hg)
  · intro i i' hi hi' j hj hj'
    have hBindSome : (γ i).bind (fun elem5 => if elem5 ∈ unitIndices then none else some elem5) = some j := hj
    have hJ6 : (γ i').bind (fun elem5 => if elem5 ∈ unitIndices then none else some elem5) = some j := hj'
    exact hinj i i' hi hi' j (bind_filter_some_imp (fun hJBound8 => hJBound8 ∈ unitIndices) hBindSome).1
      (bind_filter_some_imp (fun hJBound8 => hJBound8 ∈ unitIndices) hJ6).1
  · intro i hi j hj
    obtain ⟨_, hB⟩ := hdesc i hi
    have hj' : (γ i).bind (fun elem5 => if elem5 ∈ unitIndices then none else some elem5) = some j := hj
    obtain ⟨hg, hb⟩ := bind_filter_some_imp (fun hJBound8 => hJBound8 ∈ unitIndices) hj'
    have hCoordMem : c.coord2 j ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      by_contra hcon
      exact hb ((hMemUnitIdx j).mpr hcon)
    have hIdealEqSpan : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.coord2 j} := by
      rw [c.ideal_eq_span_coords hU _ _ (hB j hg), Finset.coe_singleton, Set.image_singleton]
    have hyNotMem : y ∉ X.basicOpen (c.coord2 j) := fun hc =>
      (mem_basic_open_iff_not_mem_prime_ideal2 hU (c.coord2 j) ⟨y, hyU⟩).mp hc hCoordMem
    have hyMemSupport : y ∈ (F[i]'hi).support :=
      mem_support_of_not_mem_basic_open _ hU hyU (c.coord2 j) hIdealEqSpan hyNotMem
    have hIdealBasicOpen : (F[i]'hi).ideal ⟨X.basicOpen t, hUt⟩
        = Ideal.span {(c.restrict2 hle).coord2 j} := by
      rw [(c.restrict2 hle).ideal_eq_span_coords hUt _ _
        (restrict_coordinate_ideal_of_le hle c _ _ (hB j hg)), Finset.coe_singleton,
        Set.image_singleton]
    exact generator_mem_prime_of_mem_support _ hUt hy' _ hIdealBasicOpen hyMemSupport

end Normalize

section LocalStructure2

variable {W : Scheme.{u}} {k : Type u} [Field k]

theorem exists_boundary_chart_on_center (q : W ⟶ Spec (CommRingCat.of k))
    (E : List W.IdealSheafData) (Z : W.IdealSheafData) (hDataZ : CenterHasNormalCrossings q Z E)
    (T : Z.subscheme.Opens)
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (_ : IsAffineOpen U) (_ : y ∈ U) (n : ℕ)
      (c : EtaleCoordinateChart (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → restrictIdeal2 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            restrictIdeal2 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.coordinateIdeal {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') := by
  classical
  have hbase : ∀ z : ↥T.toScheme,
      (T.ι ≫ Z.subschemeι).base z = Z.subschemeι.base (T.ι.base z) := fun _ => rfl
  have hcont : Continuous fun z : ↥T.toScheme => (T.ι ≫ Z.subschemeι).base z :=
    (T.ι ≫ Z.subschemeι).base.hom.continuous
  have hw : Z.subschemeι.base (T.ι.base y) ∈ Z.support := subscheme_image_mem_support Z _
  obtain ⟨U, hMemU, m, c, a, S, hainj, hTopNone, hSpanSome, hZU⟩ := hDataZ.exists_adapted_coordinates hw
  obtain ⟨U₀, hU0Affine, hxU0, hAffineU0⟩ := exists_isAffineOpen_mem_and_subset hMemU
  have hRestrictEq : restrictIdeal2 Z U₀ = (c.restrict2 hAffineU0).coordinateIdeal S :=
    restrict_coordinate_ideal_of_le hAffineU0 c Z S hZU
  have hNoneTop : ∀ (i : ℕ) (hi : i < E.length), a i = none →
      restrictIdeal2 (E[i]'hi) U₀ = ⊤ := fun i hi h =>
    restrict_ideal_top_of_le _ hAffineU0 (hTopNone i hi h)
  have hSomeSpan : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      restrictIdeal2 (E[i]'hi) U₀ = (c.restrict2 hAffineU0).coordinateIdeal {t} := fun i hi t h =>
    restrict_coordinate_ideal_of_le hAffineU0 c _ _ (hSpanSome i hi t h)
  have hSomeNotMem : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t → t ∉ S := by
    intro i hi t hat htS
    have hIdealLe : (E[i]'hi).ideal ⟨U₀, hU0Affine⟩ ≤ Z.ideal ⟨U₀, hU0Affine⟩ := by
      rw [(c.restrict2 hAffineU0).ideal_eq_span_coords hU0Affine _ _ (hSomeSpan i hi t hat),
        (c.restrict2 hAffineU0).ideal_eq_span_coords hU0Affine _ _ hRestrictEq,
        Finset.coe_singleton, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨t, Finset.mem_coe.mpr htS, rfl⟩
    refine hcomp (E[i]'hi) (List.getElem_mem hi) (irreducibleComponent y)
      (irreducibleComponent_mem_irreducibleComponents y) ?_
    refine image_subset_of_irreducible_open isIrreducible_irreducibleComponent
      (U₀.2.preimage hcont) ⟨y, mem_irreducibleComponent, ?_⟩ hcont
      (E[i]'hi).support.2 ?_
    · show (T.ι ≫ Z.subschemeι).base y ∈ (U₀ : Set ↥W)
      rw [hbase y]
      exact hxU0
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      have hzMemU0 : (T.ι ≫ Z.subschemeι).base z ∈ U₀ := hz
      have hzSupport : (T.ι ≫ Z.subschemeι).base z ∈ Z.support := by
        rw [hbase z]
        exact subscheme_image_mem_support Z _
      exact (mem_support_iff_avoid_basic_opens _ hU0Affine hzMemU0).mpr
        (fun f hf => (mem_support_iff_avoid_basic_opens Z hU0Affine hzMemU0).mp hzSupport f (hIdealLe hf))
  have hyV : y ∈ T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀) := hxU0
  obtain ⟨U₁, hU1Affine, hyU1, hU1Sub⟩ := exists_isAffineOpen_mem_and_subset hyV
  set d := (c.restrict2 hAffineU0).coordinateSubschemeChart hU0Affine Z S hRestrictEq with hd
  set d' := d.restrictAlongOpenImmersion T.ι with hd'
  refine ⟨U₁, hU1Affine, hyU1, m - S.card, d'.restrict2 hU1Sub,
    fun i => (a i).bind (complementIndexOption m S), ?_, ?_⟩
  · intro i hi
    constructor
    · intro hnone
      have hBindNone : (a i).bind (complementIndexOption m S) = none := hnone
      have ha : a i = none :=
        eq_none_of_bind_complement_none m S (a i) (fun t ht => hSomeNotMem i hi t ht) hBindNone
      have h1 := hNoneTop i hi ha
      have h2 : restrictIdeal2 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀) = ⊤ :=
        restrict_comap_subscheme_top Z U₀ _ h1
      have h3 : restrictIdeal2 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = ⊤ :=
        restrict_comap_eq_top T.ι _ _ h2
      have h4 := restrict_ideal_top_of_le _ hU1Sub h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
    · intro j hj
      have hj' : (a i).bind (complementIndexOption m S) = some j := hj
      have ha : a i = some (complementIndex2 m S j) := eq_some_of_bind_complement_some m S (a i) j hj'
      have h1 := hSomeSpan i hi _ ha
      have h2 : restrictIdeal2 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀)
          = d.coordinateIdeal {j} :=
        (c.restrict2 hAffineU0).restrict_remaining_coordinate_ideal hU0Affine Z S hRestrictEq j _ h1
      have h3 : restrictIdeal2 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = d'.coordinateIdeal {j} :=
        restrict_comap_coordinate_ideal d T.ι _ _ h2
      have h4 := restrict_coordinate_ideal_of_le hU1Sub d' _ _ h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
  · intro i i' hi hi' j hj hj'
    have hBindSome : (a i).bind (complementIndexOption m S) = some j := hj
    have hJ6 : (a i').bind (complementIndexOption m S) = some j := hj'
    exact hainj i hi i' hi' (complementIndex2 m S j) (eq_some_of_bind_complement_some m S (a i) j hBindSome)
      (eq_some_of_bind_complement_some m S (a i') j hJ6)

theorem exists_vanishing_chart_on_center (q : W ⟶ Spec (CommRingCat.of k)) [Smooth q]
    (E : List W.IdealSheafData) (hNormalCrossings : IsSimpleNormalCrossings q E) (Z : W.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings q Z E) (T : Z.subscheme.Opens)
    (hClosedT2 : IsClosed (T : Set ↥Z.subscheme))
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) (n : ℕ)
      (c : EtaleCoordinateChart (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → restrictIdeal2 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            restrictIdeal2 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.coordinateIdeal {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') ∧
      (∀ i, i < E.length → ∀ j, γ i = some j → c.coord2 j ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  classical
  obtain ⟨U, hU, hy, n, c, γ, hdesc, hinj⟩ :=
    exists_boundary_chart_on_center q E Z hDataZ T hcomp y
  have hlen : (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length
      = E.length := by
    simp
  have hMapGet : ∀ i, ∀ hi : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length,
      (γ i = none → restrictIdeal2 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → restrictIdeal2 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = c.coordinateIdeal {j} := by
    intro i hi
    have hi' : i < E.length := by rwa [hlen] at hi
    obtain ⟨hA, hB⟩ := hdesc i hi'
    simp only [List.getElem_map]
    exact ⟨hA, hB⟩
  have hPairwise : ∀ i i', i < (E.map fun D : W.IdealSheafData =>
      D.comap (T.ι ≫ Z.subschemeι)).length →
      i' < (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length →
      ∀ j, γ i = some j → γ i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    rw [hlen] at hi hi'
    exact hinj i i' hi hi' j h1 h2
  obtain ⟨U', hU', hy', n', c', γ', h1, h2, h3⟩ :=
    exists_chart_with_vanishing_coords
      (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)) y U hU hy c γ
      hMapGet hPairwise
  refine ⟨U', hU', hy', n', c', γ', ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length := by
      rw [hlen]; exact hi
    obtain ⟨hA, hB⟩ := h1 i hi'
    simp only [List.getElem_map] at hA hB
    exact ⟨hA, hB⟩
  · intro i i' hi hi' j hj hj'
    exact h2 i i' (by rw [hlen]; exact hi) (by rw [hlen]; exact hi') j hj hj'
  · intro i hi j hj
    exact h3 i (by rw [hlen]; exact hi) j hj

end LocalStructure2

end SchemeGeometry
