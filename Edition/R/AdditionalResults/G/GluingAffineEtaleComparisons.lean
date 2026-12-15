/- Reading edition
Defines pointed affine étale comparisons and combines finitely many local comparisons into
a quasi-compact common étale neighborhood covering the order locus.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

structure PointedAffineEtaleComparison (k : Type u) [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData)
    (H₁ H₂ : P.IdealSheafData) (pt : P) where
  W : Scheme.{u}
  f₁ : W ⟶ P
  f₂ : W ⟶ P
  w : W
  [instAffine : IsAffine W]
  [etale1 : Etale f₁]
  [etale2_2 : Etale f₂]
  [lftComp : LocallyOfFiniteType (f₁ ≫ p)]
  base1 : f₁.base w = pt
  base2_2 : f₂.base w = pt
  comapA : A.comap f₁ = A.comap f₂
  comapH : H₁.comap f₁ = H₂.comap f₂
  comapN : ∀ J ∈ N, J.comap f₁ = J.comap f₂
  comp_p : f₁ ≫ p = f₂ ≫ p
  subschemeComm :
    (@penultimateIdeal k _ _ W (f₁ ≫ p) lftComp (A.comap f₁) μ).subschemeι ≫ f₁ =
      (@penultimateIdeal k _ _ W (f₁ ≫ p) lftComp (A.comap f₁) μ).subschemeι ≫ f₂

private theorem ideal_eq_of_map_eq_of_left_inverse {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (τ : S →+* R) (hTauComp : τ.comp σ = RingHom.id R)
    {A B : Ideal R} (hMapEq12 : Ideal.map σ A = Ideal.map σ B) : A = B := by
  have h2 := congrArg (Ideal.map τ) hMapEq12
  rwa [Ideal.map_map, Ideal.map_map, hTauComp, Ideal.map_id, Ideal.map_id] at h2

theorem ideal_sheaf_ext_of_open_cover {X : Scheme.{u}} {ι : Type u} (Y : ι → Scheme.{u})
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : (⋃ i, Set.range ⇑(f i).base) = Set.univ)
    (I J : X.IdealSheafData) (h : ∀ i, I.comap (f i) = J.comap (f i)) : I = J := by
  have key : ∀ x : X, stalkIdeal I x = stalkIdeal J x := by
    intro x
    have hx : x ∈ (⋃ i, Set.range ⇑(f i).base) := by
      rw [hcov]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy⟩ := Set.mem_range.mp hi
    subst hy
    have hiso : IsIso ((f i).stalkMap y) := inferInstance
    have hinv : (inv ((f i).stalkMap y)).hom.comp ((f i).stalkMap y).hom
        = RingHom.id (X.presheaf.stalk ((f i).base y)) := by
      rw [← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id]
    have hMapEq12 : Ideal.map ((f i).stalkMap y).hom (stalkIdeal I ((f i).base y))
        = Ideal.map ((f i).stalkMap y).hom (stalkIdeal J ((f i).base y)) := by
      rw [← stalk_ideal_comap (f i) I y, ← stalk_ideal_comap (f i) J y, h i]
    exact ideal_eq_of_map_eq_of_left_inverse _ _ hinv hMapEq12
  refine le_antisymm ?_ ?_
  · exact (ideal_sheaf_le_iff_stalk_le I J).mpr fun x => le_of_eq (key x)
  · exact (ideal_sheaf_le_iff_stalk_le J I).mpr fun x => le_of_eq (key x).symm

private theorem comap_eq_ker_pullback_fst2 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    I.comap f = Scheme.Hom.ker (Limits.pullback.fst f I.subschemeι) := rfl

open CategoryTheory.Limits in
private theorem iUnion_range_sigma_inclusions {ι : Type u} (X : ι → Scheme.{u}) :
    (⋃ i, Set.range ⇑(Sigma.ι X i).base) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk X).surjective x
  have hx' : (Sigma.ι X i).base y = x := by simpa using hx
  exact Set.mem_iUnion.mpr ⟨i, ⟨y, hx'⟩⟩

private theorem iterated_deriv_ideal_congr (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p q : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (hpq : p = q) (r : ℕ)
    (I J : X.IdealSheafData) (hIJ : I = J) :
    iteratedDerivIdealSheaf k p r I = iteratedDerivIdealSheaf k q r J := by
  subst hpq
  subst hIJ
  rfl

private theorem hom_ext_of_covering_opens {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hcov : ∀ x : ↥X, ∃ i, x ∈ U i) {Q : Scheme.{u}} (a b : X ⟶ Q)
    (hab : ∀ i, (U i).ι ≫ a = (U i).ι ≫ b) : a = b := by
  have hc : ∀ x : ↥X, ∃ i, ∃ y : ↥((U i).toScheme), ((U i).ι).base y = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  exact Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers ι (fun i => (U i).toScheme) (fun i => (U i).ι) hc) a b
    (fun i => hab i)

open CategoryTheory.Limits in
private theorem subscheme_hom_ext_of_sigma {ι : Type u} (family11 : ι → Scheme.{u})
    {Q : Scheme.{u}} (M : (∐ family11).IdealSheafData) (a b : (∐ family11) ⟶ Q)
    (h : ∀ i, (M.comap (Sigma.ι family11 i)).subschemeι ≫ Sigma.ι family11 i ≫ a
            = (M.comap (Sigma.ι family11 i)).subschemeι ≫ Sigma.ι family11 i ≫ b) :
    M.subschemeι ≫ a = M.subschemeι ≫ b := by
  refine hom_ext_of_covering_opens
    (fun i => M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange) ?_ _ _ ?_
  · intro x
    have hx : M.subschemeι.base x ∈ (⋃ i, Set.range ⇑(Sigma.ι family11 i).base) := by
      rw [iUnion_range_sigma_inclusions]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  · intro i
    have hrange : Set.range ⇑((M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).ι
          ≫ M.subschemeι).base ⊆ Set.range ⇑(Sigma.ι family11 i).base := by
      rintro y ⟨z, rfl⟩
      exact z.2
    obtain ⟨α, hα⟩ : ∃ α : (M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).toScheme ⟶ family11 i,
        α ≫ Sigma.ι family11 i
          = (M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).ι ≫ M.subschemeι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩
    obtain ⟨β, hβ⟩ : ∃ β : (M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).toScheme
          ⟶ pullback (Sigma.ι family11 i) M.subschemeι,
        β ≫ pullback.fst (Sigma.ι family11 i) M.subschemeι = α :=
      ⟨pullback.lift α ((M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).ι) hα,
        pullback.lift_fst _ _ _⟩
    have hKerEq : Scheme.Hom.ker ((M.comap (Sigma.ι family11 i)).subschemeι)
        ≤ Scheme.Hom.ker (pullback.fst (Sigma.ι family11 i) M.subschemeι) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_of_eq (comap_eq_ker_pullback_fst2 (Sigma.ι family11 i) M)
    obtain ⟨u, hu⟩ : ∃ u : pullback (Sigma.ι family11 i) M.subschemeι
          ⟶ (M.comap (Sigma.ι family11 i)).subscheme,
        u ≫ (M.comap (Sigma.ι family11 i)).subschemeι
          = pullback.fst (Sigma.ι family11 i) M.subschemeι :=
      ⟨IsClosedImmersion.lift _ _ hKerEq, IsClosedImmersion.lift_fac _ _ hKerEq⟩
    have hCompEq : (M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).ι ≫ M.subschemeι
        = (β ≫ u) ≫ ((M.comap (Sigma.ι family11 i)).subschemeι ≫ Sigma.ι family11 i) := by
      simp only [Category.assoc]
      rw [← Category.assoc u, hu, ← Category.assoc, hβ, hα]
    have e1 : ((M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).ι ≫ M.subschemeι) ≫ a
        = ((M.subschemeι ⁻¹ᵁ (Sigma.ι family11 i).opensRange).ι ≫ M.subschemeι) ≫ b := by
      rw [hCompEq]
      simp only [Category.assoc]
      rw [h i]
    simpa only [Category.assoc] using e1

open CategoryTheory.Limits in
private theorem etale_comparison_of_finite_cover {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    {ι : Type u} [Finite ι] (points8 : ι → ↥P)
    (c : ∀ i, PointedAffineEtaleComparison k p A μ N H₁ H₂ (points8 i))
    (hcov : orderLocus A μ ⊆ ⋃ i, (Set.range ⇑(c i).f₁.base ∩ Set.range ⇑(c i).f₂.base)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (hLocallyFiniteType6 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      orderLocus A μ ⊆ Set.range ⇑g₁.base ∧
      orderLocus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@penultimateIdeal k _ _ V (g₁ ≫ p) hLocallyFiniteType6 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@penultimateIdeal k _ _ V (g₁ ≫ p) hLocallyFiniteType6 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hAffine : ∀ i, IsAffine (c i).W := fun i => (c i).instAffine
  have hEtaleF1 : ∀ i, Etale (c i).f₁ := fun i => (c i).etale1
  have hEtaleF2 : ∀ i, Etale (c i).f₂ := fun i => (c i).etale2_2
  have hLFTF1 : ∀ i, LocallyOfFiniteType ((c i).f₁ ≫ p) := fun i => (c i).lftComp
  have hOpenImm : ∀ i, IsOpenImmersion (Sigma.ι (fun j => (c j).W) i) := fun i => inferInstance
  have hCoprodAffine : IsAffine (∐ fun i => (c i).W) := inferInstance
  have he₁ : Etale (Sigma.desc fun i => (c i).f₁) :=
    etale_sigma_desc (fun i => (c i).f₁) fun i => (c i).etale1
  have he₂ : Etale (Sigma.desc fun i => (c i).f₂) :=
    etale_sigma_desc (fun i => (c i).f₂) fun i => (c i).etale2_2
  have hLocallyFiniteType6 : LocallyOfFiniteType ((Sigma.desc fun i => (c i).f₁) ≫ p) := inferInstance
  have hCompactW : CompactSpace ↥(∐ fun i => (c i).W) := inferInstance
  have hss : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hqc : QuasiCompact ((Sigma.desc fun i => (c i).f₁) ≫ p) := by
    apply AlgebraicGeometry.quasi_compact_of_compact_subsingleton
  refine ⟨∐ (fun i => (c i).W), Sigma.desc (fun i => (c i).f₁), Sigma.desc (fun i => (c i).f₂),
    he₁, he₂, hqc, hLocallyFiniteType6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    simp only [← Category.assoc, Sigma.ι_desc]
    exact (c i).comp_p
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.1
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₁).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.2
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₂).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · refine ideal_sheaf_ext_of_open_cover (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (iUnion_range_sigma_inclusions _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comapA
  · refine ideal_sheaf_ext_of_open_cover (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (iUnion_range_sigma_inclusions _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comapH
  · refine List.map_congr_left fun J hJMem => ?_
    refine ideal_sheaf_ext_of_open_cover (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (iUnion_range_sigma_inclusions _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).comapN J hJMem
  · have hPenultEq : ∀ i, (@penultimateIdeal k _ _ (∐ fun j => (c j).W)
          ((Sigma.desc fun j => (c j).f₁) ≫ p) hLocallyFiniteType6
          (A.comap (Sigma.desc fun j => (c j).f₁)) μ).comap (Sigma.ι (fun j => (c j).W) i)
        = @penultimateIdeal k _ _ (c i).W ((c i).f₁ ≫ p) (hLFTF1 i) (A.comap (c i).f₁) μ := by
      intro i
      rw [penultimateIdeal_eq_iterate, penultimateIdeal_eq_iterate,
        ← iterated_deriv_ideal_sheaf_smooth_comap k ((Sigma.desc fun j => (c j).f₁) ≫ p)
          (Sigma.ι (fun j => (c j).W) i) (μ - 1) (A.comap (Sigma.desc fun j => (c j).f₁))]
      refine iterated_deriv_ideal_congr k _ _ ?_ (μ - 1) _ _ ?_
      · rw [← Category.assoc, Sigma.ι_desc]
      · rw [← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    refine subscheme_hom_ext_of_sigma _ _ _ _ fun i => ?_
    rw [hPenultEq i, Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).subschemeComm

theorem etale_comparison_of_pointwise (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (A : P.IdealSheafData) (μ : ℕ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hloc : ∀ pt ∈ orderLocus A μ, Nonempty (PointedAffineEtaleComparison k p A μ N H₁ H₂ pt)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (hLocallyFiniteType6 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      orderLocus A μ ⊆ Set.range ⇑g₁.base ∧
      orderLocus A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@penultimateIdeal k _ _ V (g₁ ≫ p) hLocallyFiniteType6 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@penultimateIdeal k _ _ V (g₁ ≫ p) hLocallyFiniteType6 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hSpecCompact : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have hPCompact : CompactSpace ↥P := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  have hcomp : IsCompact (orderLocus A μ) := (is_closed_order_locus k p A μ).isCompact
  have c : ∀ x : ↥(orderLocus A μ), PointedAffineEtaleComparison k p A μ N H₁ H₂ x.1 :=
    fun x => Classical.choice (hloc x.1 x.2)
  have hopen : ∀ x : ↥(orderLocus A μ),
      IsOpen (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro x
    have := (c x).etale1
    have := (c x).etale2_2
    exact (c x).f₁.isOpenMap.isOpen_range.inter (c x).f₂.isOpenMap.isOpen_range
  have hLocusCover : orderLocus A μ ⊆ ⋃ x : ↥(orderLocus A μ),
      (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).base1⟩,
      ⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).base2_2⟩⟩⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ↥(orderLocus A μ) => Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base)
    hopen hLocusCover
  refine etale_comparison_of_finite_cover p A μ N H₁ H₂
    (fun i : {x : ↥(orderLocus A μ) // x ∈ T} => (i.1 : ↥P)) (fun i => c i.1) ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨hxMem, hmem⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x, hxMem⟩, hmem⟩

end SchemeGeometry
