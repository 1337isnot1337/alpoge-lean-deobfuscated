/- Reading edition
Uses a change of one coordinate and penultimate product containment to compare pulled-back
ideals and establish local agreement of chart projections on the penultimate subscheme.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EtaleChartOverlapComparison
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.T.TruncatedTaylorQuotientHom
import R.AdditionalResults.T.TaylorCongruencesAndStableIdeals
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.S.StalkIdealEqualitySpreadsLocally

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem sub_mem_maximalIdeal_of_map_eq {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    (f : R →+* K) (hK : IsField K) [IsLocalHom f] {a b : R} (h : f a = f b) :
    a - b ∈ IsLocalRing.maximalIdeal R := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (f (a - b)) := hu.map f
  rw [h0] at hu'
  exact zero_ne_one (isUnit_zero_iff.mp hu')

section AuxResults

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem topIso_chartCoord_eq_coord (c : EtaleCoordinateChart p U m) (j : Fin m) :
    U.topIso.hom.hom (c.chartCoord2 j) = c.coord2 j :=
  rfl

private theorem inclusion_app_le_eq_top_iso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel ..

private theorem open_germ_mem_maximalIdeal {X₁ : Scheme.{u}} (V : X₁.Opens) (y : ↥X₁)
    (hy : y ∈ V) (htop : toOpenPoint V y hy ∈ (⊤ : (V.toScheme).Opens)) (s : Γ(X₁, V))
    (hs : (X₁.presheaf.germ V y hy).hom s ∈ IsLocalRing.maximalIdeal ↑(X₁.presheaf.stalk y)) :
    (V.toScheme.presheaf.germ ⊤ (toOpenPoint V y hy) htop).hom (V.topIso.inv.hom s) ∈
      IsLocalRing.maximalIdeal ↑(V.toScheme.presheaf.stalk (toOpenPoint V y hy)) := by
  have e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have hy' : toOpenPoint V y hy ∈ V.ι ⁻¹ᵁ V := hy
  have hNotUnit : ¬ IsUnit ((X₁.presheaf.germ V y hy).hom s) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs
  have happ : V.topIso.inv = V.ι.app V ≫ V.toScheme.presheaf.map (homOfLE e).op :=
    (inclusion_app_le_eq_top_iso_inv V e).symm
  have h1 : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ (toOpenPoint V y hy) htop
      = V.ι.app V ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (toOpenPoint V y hy) hy' := by
    rw [happ, Category.assoc, TopCat.Presheaf.germ_res]
  have h2 : (V.toScheme.presheaf.germ ⊤ (toOpenPoint V y hy) htop).hom (V.topIso.inv.hom s)
      = (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (toOpenPoint V y hy) hy').hom
          ((V.ι.app V).hom s) := by
    have h := congrArg
      (fun f : Γ(X₁, V) ⟶ V.toScheme.presheaf.stalk (toOpenPoint V y hy) =>
        CommRingCat.Hom.hom f s) h1
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]
  intro hu
  apply hNotUnit
  have hmem : toOpenPoint V y hy ∈ V.ι ⁻¹ᵁ (X₁.basicOpen s) := by
    rw [Scheme.preimage_basicOpen]
    exact (V.toScheme.mem_basicOpen ((V.ι.app V).hom s) (toOpenPoint V y hy) hy').2 hu
  exact (X₁.mem_basicOpen s y hy).1 hmem

theorem charts_agree_of_one_coord_vanishing {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (x : X) (hx : x ∈ U)
    (hCoordEq31 : ∀ i : Fin n, i ≠ j → c₁.coord2 i = c₂.coord2 i)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x)) :
    ChartsAgreeAtResidue c₁ c₂ x hx := by
  refine charts_agree_of_coord_diff_maximal c₁ c₂ x hx ?_
  intro i
  by_cases hij : i = j
  · rw [hij]
    have e1 : U.topIso.inv.hom (c₁.coord2 j) = c₁.chartCoord2 j :=
      Iso.hom_inv_id_apply U.topIso (c₁.chartCoord2 j)
    have e2 : U.topIso.inv.hom (c₂.coord2 j) = c₂.chartCoord2 j :=
      Iso.hom_inv_id_apply U.topIso (c₂.chartCoord2 j)
    have h1 := open_germ_mem_maximalIdeal U x hx (by trivial) (c₁.coord2 j) hg₁
    have h2 := open_germ_mem_maximalIdeal U x hx (by trivial) (c₂.coord2 j) hg₂
    rw [e1] at h1
    rw [e2] at h2
    rw [map_sub]
    exact Submodule.sub_mem _ h1 h2
  · have hc := hCoordEq31 i hij
    have h' : U.topIso.inv.hom (U.topIso.hom.hom (c₁.chartCoord2 i))
        = U.topIso.inv.hom (U.topIso.hom.hom (c₂.chartCoord2 i)) :=
      congrArg (fun z => U.topIso.inv.hom z) hc
    have h'' : c₁.chartCoord2 i = c₂.chartCoord2 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.chartCoord2 i)).symm.trans
        (h'.trans (Iso.hom_inv_id_apply U.topIso (c₂.chartCoord2 i)))
    rw [h'', sub_self, map_zero]
    exact Submodule.zero_mem _

theorem coordinate_ideal_eq_of_coords_eq {n : ℕ} (hU : IsAffineOpen U) (c₁ c₂ : EtaleCoordinateChart p U n)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, c₁.coord2 i = c₂.coord2 i) :
    c₁.coordinateIdeal S = c₂.coordinateIdeal S := by
  have hUAffine : IsAffine U.toScheme := hU
  have hcf : ∀ i ∈ S,
      (c₁.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n)))
        = (c₂.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n))) := by
    intro i hi
    have h1 := congrArg (fun z : Γ(X, U) => U.topIso.inv.hom z) (h i hi)
    have key : c₁.chartCoord2 i = c₂.chartCoord2 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.chartCoord2 i)).symm.trans
        (h1.trans (Iso.hom_inv_id_apply U.topIso (c₂.chartCoord2 i)))
    exact key
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_subspace_ideal_eq,
    Scheme.IdealSheafData.comap_of_ideal_top, Scheme.IdealSheafData.comap_of_ideal_top,
    Ideal.map_span, Ideal.map_span]
  refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
  refine Set.image_congr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hcf i (Finset.mem_coe.mp hi)

end AuxResults

private theorem mem_maximalIdeal_of_map_eq_zero {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [Nontrivial C] (σ : A →+* C) {a : A} (ha : σ a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (σ a) := hu.map σ
  rw [ha] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

private theorem transported_stalk_map_congr {X W : Scheme.{u}} (f g : W ⟶ X) (hfg : f = g)
    (z : ↥W) (x : ↥X) (hf : f.base z = x) (hg : g.base z = x) :
    eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap z := by
  subst hfg
  rfl

private theorem map_stalk_ideal_eq_transport {X W : Scheme.{u}} (f : W ⟶ X) (I : X.IdealSheafData)
    (z : ↥W) (x : ↥X) (hfz : f.base z = x) :
    Ideal.map ((f.stalkMap z).hom) (stalkIdeal I (f.base z))
      = Ideal.map ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm)
          ≫ f.stalkMap z).hom) (stalkIdeal I x) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]

private theorem transported_stalk_map_germ {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W) (x : ↥X)
    (hfz : f.base z = x) (U : X.Opens) (hxU : x ∈ U) (V : W.Opens) (hzV : z ∈ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom
        ((X.presheaf.germ U x hxU).hom s)
      = (W.presheaf.germ V z hzV).hom ((f.appLE U V e).hom s) := by
  subst hfz
  have key : X.presheaf.germ U (f.base z) hxU ≫ f.stalkMap z
      = f.appLE U V e ≫ W.presheaf.germ V z hzV := by
    rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE e) z hzV]
    simp
  have h2 := congrArg (fun t : Γ(X, U) ⟶ W.presheaf.stalk z => CommRingCat.Hom.hom t s) key
  rw [eqToHom_refl, Category.id_comp]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private theorem transported_stalk_map_mem_maximal {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W)
    (x : ↥X) (hfz : f.base z = x) {a : ↥(X.presheaf.stalk x)}
    (ha : a ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk x)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom a
      ∈ IsLocalRing.maximalIdeal ↥(W.presheaf.stalk z) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha (isUnit_of_map_unit ((f.stalkMap z).hom) a hu)

private theorem appLE_topIso_of_factorization {X W : Scheme.{u}} (U : X.Opens) (f : W ⟶ X)
    (g : W ⟶ U.toScheme) (hfg : f = g ≫ U.ι) (e : (⊤ : W.Opens) ≤ f ⁻¹ᵁ U)
    (t : Γ(U.toScheme, ⊤)) :
    (f.appLE U ⊤ e).hom (U.topIso.hom.hom t) = (g.appTop).hom t := by
  subst hfg
  have e₀ : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have e' : (⊤ : W.Opens) ≤ g ⁻¹ᵁ (⊤ : (U.toScheme).Opens) := fun z _ => trivial
  have hcomp : (g ≫ U.ι).appLE U ⊤ e = U.ι.appLE U ⊤ e₀ ≫ g.appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_comp_appLE ..).symm
  have hMapEqId : W.presheaf.map (homOfLE e').op
      = W.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) :=
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel ..
  have hMapId : W.presheaf.map (homOfLE e').op = 𝟙 Γ(W, ⊤) := by
    rw [hMapEqId, CategoryTheory.Functor.map_id]
  have happ : g.appLE (⊤ : (U.toScheme).Opens) (⊤ : W.Opens) e' = g.appTop := by
    show g.app ⊤ ≫ W.presheaf.map (homOfLE e').op = g.appTop
    rw [hMapId]
    exact Category.comp_id _
  rw [hcomp, inclusion_app_le_eq_top_iso_inv U e₀, happ]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg ((g.appTop).hom) (Iso.hom_inv_id_apply U.topIso t)

private theorem etale_coord_shift_ideal_and_congruence (baseField13 : Type u) [Field baseField13] {ι : Type u} {R : Type u}
    [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    [Algebra baseField13 R] [Algebra (MvPolynomial ι baseField13) R] [IsScalarTower baseField13 (MvPolynomial ι baseField13) R]
    [Algebra.FormallyEtale (MvPolynomial ι baseField13) R]
    (φ φ' : R →+* B) (j : ι) (b : R)
    (hcong : ∀ f : R, φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ c : baseField13, φ (algebraMap (MvPolynomial ι baseField13) R (MvPolynomial.C c))
      = φ' (algebraMap (MvPolynomial ι baseField13) R (MvPolynomial.C c)))
    (hNonzero : ∀ i : ι, i ≠ j → φ (CoordinateDerivations2.coord2 baseField13 ι R i)
      = φ' (CoordinateDerivations2.coord2 baseField13 ι R i))
    (hj : φ (CoordinateDerivations2.coord2 baseField13 ι R j) + φ b
      = φ' (CoordinateDerivations2.coord2 baseField13 ι R j)) :
    (∀ M J : Ideal R, b ∈ M → M * derivIdeal baseField13 J ≤ J → Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ targetIdeal3 : Ideal B, φ b ∈ targetIdeal3 → ∀ f : R, φ f - φ' f ∈ targetIdeal3) := by
  classical
  have hD1 : (CoordinateDerivations2.partialDerivation2 baseField13 ι R j) (CoordinateDerivations2.coord2 baseField13 ι R j) = 1 :=
    CoordinateDerivations2.partial_derivation_coord_self baseField13 ι R j
  have hD0 : ∀ i : ι, i ≠ j →
      (CoordinateDerivations2.partialDerivation2 baseField13 ι R j) (CoordinateDerivations2.coord2 baseField13 ι R i) = 0 :=
    fun i hi => CoordinateDerivations2.partial_derivation_coord_of_ne baseField13 ι R j i (Ne.symm hi)
  have hDerivConst : ∀ c : baseField13, (CoordinateDerivations2.partialDerivation2 baseField13 ι R j)
      (algebraMap (MvPolynomial ι baseField13) R (MvPolynomial.C c)) = 0 := by
    intro c
    have hAlgMapC : algebraMap (MvPolynomial ι baseField13) R (MvPolynomial.C c) = algebraMap baseField13 R c := by
      rw [IsScalarTower.algebraMap_apply baseField13 (MvPolynomial ι baseField13) R c]
      simp [MvPolynomial.algebraMap_eq]
    rw [hAlgMapC]
    exact Derivation.map_algebraMap _ c
  have hOrderBound : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      DerivationLift.truncatedTaylor φ (CoordinateDerivations2.partialDerivation2 baseField13 ι R j) (φ b) N
          (algebraMap (MvPolynomial ι baseField13) R (MvPolynomial.X i)) -
        φ' (algebraMap (MvPolynomial ι baseField13) R (MvPolynomial.X i))
          ∈ IsLocalRing.maximalIdeal B ^ N := by
    intro i N hN
    have hAlgMapX : algebraMap (MvPolynomial ι baseField13) R (MvPolynomial.X i)
        = CoordinateDerivations2.coord2 baseField13 ι R i := rfl
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [hAlgMapX, truncated_taylor_one,   pow_one]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        have hsub : φ (CoordinateDerivations2.coord2 baseField13 ι R i)
            - φ' (CoordinateDerivations2.coord2 baseField13 ι R i) = -(φ b) := by
          rw [← hj]; ring
        rw [hsub]
        exact Submodule.neg_mem _ hβ
      · rw [hNonzero i hij, sub_self]
        exact Submodule.zero_mem _
    · rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [hAlgMapX, truncated_taylor_of_deriv_sq_zero φ _ (φ b) N h2 _
            (by rw [hD1]; simp), hD1, map_one, one_mul, hj, sub_self]
        exact Submodule.zero_mem _
      · rw [hAlgMapX, truncated_taylor_of_deriv_sq_zero φ _ (φ b) N h2 _
            (by rw [hD0 i hij]; simp), hD0 i hij, map_zero, zero_mul, add_zero,
          hNonzero i hij, sub_self]
        exact Submodule.zero_mem _
  have hrep := taylor_congruent_on_mvPolynomial (k := baseField13) (ι := ι) φ φ'
    (CoordinateDerivations2.partialDerivation2 baseField13 ι R j) (φ b) hβ hconst hDerivConst hOrderBound
  have : Algebra.FormallyUnramified (MvPolynomial ι baseField13) R := inferInstance
  refine ⟨fun M J hJProp hMulLe72 => ?_, fun targetIdeal3 hbMem24 f => ?_⟩
  · exact map_le_of_taylor_stable (MvPolynomial ι baseField13) φ φ'
      (CoordinateDerivations2.partialDerivation2 baseField13 ι R j) (φ b) b J hcong hβ hrep rfl
      (pow_mul_iterate_mem_of_deriv_le baseField13 M J (CoordinateDerivations2.partialDerivation2 baseField13 ι R j) b hMulLe72 hJProp)
  · exact sub_mem_of_taylor_congruence (MvPolynomial ι baseField13) φ φ'
      (CoordinateDerivations2.partialDerivation2 baseField13 ι R j) (φ b) hcong hβ hrep targetIdeal3 hbMem24 f

private theorem stalk_coord_shift_ideal_and_congruence (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j : Fin n)
    (x : X) (hx : x ∈ U) [Algebra k ↥(X.presheaf.stalk x)]
    (halg : ∀ a : k, algebraMap k ↥(X.presheaf.stalk x) a = stalkBaseRingHom k p x a)
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : ↥(X.presheaf.stalk x) →+* B) (b : ↥(X.presheaf.stalk x))
    (hcong : ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ a : k, φ (stalkBaseRingHom k p x a) = φ' (stalkBaseRingHom k p x a))
    (hNonzero : ∀ i : Fin n, i ≠ j → φ ((X.presheaf.germ U x hx).hom (c.coord2 i))
      = φ' ((X.presheaf.germ U x hx).hom (c.coord2 i)))
    (hj : φ ((X.presheaf.germ U x hx).hom (c.coord2 j)) + φ b
      = φ' ((X.presheaf.germ U x hx).hom (c.coord2 j))) :
    (∀ M J : Ideal ↥(X.presheaf.stalk x), b ∈ M → M * derivIdeal k J ≤ J →
        Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ targetIdeal3 : Ideal B, φ b ∈ targetIdeal3 → ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ targetIdeal3) := by
  classical
  let algStalk : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x) :=
    RingHom.toAlgebra ((X.presheaf.germ U x hx).hom.comp c.polynomialMap)
  have hScalarTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [MvPolynomial.algebraMap_eq, halg a]
    show stalkBaseRingHom k p x a
      = (X.presheaf.germ U x hx).hom (c.polynomialMap (MvPolynomial.C a))
    rw [EtaleCoordinateChart.polynomial_map_C, germ_base_ring_hom_apply]
  have hFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
    let germAlgebra : Algebra Γ(X, U) ↥(X.presheaf.stalk x) :=
      (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
        ↥(X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
      c.algebra_formally_etale hU
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    have : Algebra.FormallyEtale Γ(X, U) ↥(X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
      ↥(X.presheaf.stalk x)
  have hcd : ∀ i : Fin n,
      CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) (ULift.up i)
        = (X.presheaf.germ U x hx).hom (c.coord2 i) := by
    intro i
    show (X.presheaf.germ U x hx).hom (c.polynomialMap (MvPolynomial.X (ULift.up i))) = _
    rw [EtaleCoordinateChart.polynomial_map_X]
  have hconst' : ∀ a : k,
      φ (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a))
        = φ' (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a)) := by
    intro a
    have hA : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
        (MvPolynomial.C a) = stalkBaseRingHom k p x a := by
      show (X.presheaf.germ U x hx).hom (c.polynomialMap (MvPolynomial.C a)) = _
      rw [EtaleCoordinateChart.polynomial_map_C, germ_base_ring_hom_apply]
    rw [hA, hconst a]
  have hne' : ∀ i : ULift.{u} (Fin n), i ≠ ULift.up j →
      φ (CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i)
        = φ' (CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i) := by
    rintro ⟨i⟩ hi
    have hij : i ≠ j := fun hc => hi (by rw [hc])
    rw [hcd i]
    exact hNonzero i hij
  have hj' : φ (CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) + φ b
      = φ' (CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) := by
    rw [hcd j]
    exact hj
  exact etale_coord_shift_ideal_and_congruence k φ φ' (ULift.up j) b hcong hβ hconst' hne' hj'

private theorem overlap_stalk_map_relations (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (x : X) (hx : x ∈ U)
    (h : ChartsAgreeAtResidue c₁ c₂ x hx) :
    (∀ i : Fin n,
        (stalkMapFst c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.coord2 i))
          = (stalkMapSnd c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.coord2 i)))
      ∧ (∀ a : k, (stalkMapFst c₁ c₂ x hx h).hom (stalkBaseRingHom k p x a)
          = (stalkMapSnd c₁ c₂ x hx h).hom (stalkBaseRingHom k p x a))
      ∧ (∀ a : ↥(X.presheaf.stalk x),
          (stalkMapSnd c₁ c₂ x hx h).hom a - (stalkMapFst c₁ c₂ x hx h).hom a
            ∈ IsLocalRing.maximalIdeal
                ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h))) := by
  have hfb : (overlapFst c₁ c₂).base (overlapPointOver c₁ c₂ x hx h) = x :=
    overlap_fst_point_eq c₁ c₂ x hx h
  have hBaseEq11 : (overlapSnd c₁ c₂).base (overlapPointOver c₁ c₂ x hx h) = x :=
    overlap_snd_point_eq c₁ c₂ x hx h
  have e₁ : (⊤ : (chartOverlap c₁ c₂).Opens) ≤ (overlapFst c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.fst c₁.map c₂.map).base z).2
  have e₂ : (⊤ : (chartOverlap c₁ c₂).Opens) ≤ (overlapSnd c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.snd c₁.map c₂.map).base z).2
  have hCoordMap : ∀ i : Fin n,
      (stalkMapFst c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.coord2 i))
        = (stalkMapSnd c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord2 i)) := by
    intro i
    rw [stalk_map_fst_def, stalk_map_snd_def,
      transported_stalk_map_germ (overlapFst c₁ c₂) (overlapPointOver c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (c₁.coord2 i),
      transported_stalk_map_germ (overlapSnd c₁ c₂) (overlapPointOver c₁ c₂ x hx h) x hBaseEq11 U hx ⊤
        trivial e₂ (c₂.coord2 i)]
    have hc₁ : c₁.coord2 i = U.topIso.hom.hom (c₁.chartCoord2 i) := rfl
    have hc₂ : c₂.coord2 i = U.topIso.hom.hom (c₂.chartCoord2 i) := rfl
    rw [hc₁, hc₂,
      appLE_topIso_of_factorization U (overlapFst c₁ c₂) (pullback.fst c₁.map c₂.map) rfl e₁
        (c₁.chartCoord2 i),
      appLE_topIso_of_factorization U (overlapSnd c₁ c₂) (pullback.snd c₁.map c₂.map) rfl e₂
        (c₂.chartCoord2 i)]
    exact congrArg _ (overlap_coords_agree c₁ c₂ i)
  have hScalar5 : ∀ a : k,
      (stalkMapFst c₁ c₂ x hx h).hom (stalkBaseRingHom k p x a)
        = (stalkMapSnd c₁ c₂ x hx h).hom (stalkBaseRingHom k p x a) := by
    intro a
    rw [← germ_base_ring_hom_apply k p U x hx a, stalk_map_fst_def,
      stalk_map_snd_def,
      transported_stalk_map_germ (overlapFst c₁ c₂) (overlapPointOver c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (baseRingHom2 k p U a),
      transported_stalk_map_germ (overlapSnd c₁ c₂) (overlapPointOver c₁ c₂ x hx h) x hBaseEq11 U hx ⊤
        trivial e₂ (baseRingHom2 k p U a),
      app_le_base_ring_hom_apply k p (overlapFst c₁ c₂) U ⊤ e₁ a,
      app_le_base_ring_hom_apply k p (overlapSnd c₁ c₂) U ⊤ e₂ a,
      overlap_proj_compatible c₁ c₂]
  refine ⟨hCoordMap, hScalar5, ?_⟩
  have hCompatEq : residueToOverlap c₁ c₂ x hx h ≫ overlapFst c₁ c₂
      = residueToOverlap c₁ c₂ x hx h ≫ overlapSnd c₁ c₂ := by
    show residueToOverlap c₁ c₂ x hx h ≫ (pullback.fst c₁.map c₂.map ≫ U.ι)
      = residueToOverlap c₁ c₂ x hx h ≫ (pullback.snd c₁.map c₂.map ≫ U.ι)
    rw [residue_to_overlap_fst_comp, residue_to_overlap_snd_comp]
  have hbf : (residueToOverlap c₁ c₂ x hx h ≫ overlapFst c₁ c₂).base
      (residueSpecPoint (toOpenPoint U x hx)) = x := hfb
  have hbs : (residueToOverlap c₁ c₂ x hx h ≫ overlapSnd c₁ c₂).base
      (residueSpecPoint (toOpenPoint U x hx)) = x := hBaseEq11
  have hCompositeMap := transported_stalk_map_congr (residueToOverlap c₁ c₂ x hx h ≫ overlapFst c₁ c₂)
    (residueToOverlap c₁ c₂ x hx h ≫ overlapSnd c₁ c₂) hCompatEq
    (residueSpecPoint (toOpenPoint U x hx)) x hbf hbs
  obtain ⟨σ, hσ⟩ : ∃ σ : (chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h) ⟶
      (Spec (U.toScheme.residueField (toOpenPoint U x hx))).presheaf.stalk
        (residueSpecPoint (toOpenPoint U x hx)),
      σ = (residueToOverlap c₁ c₂ x hx h).stalkMap (residueSpecPoint (toOpenPoint U x hx)) :=
    ⟨_, rfl⟩
  have hCompositeStalkMap : (residueToOverlap c₁ c₂ x hx h ≫ overlapFst c₁ c₂).stalkMap
        (residueSpecPoint (toOpenPoint U x hx))
      = (overlapFst c₁ c₂).stalkMap (overlapPointOver c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have hStalkMap : (residueToOverlap c₁ c₂ x hx h ≫ overlapSnd c₁ c₂).stalkMap
        (residueSpecPoint (toOpenPoint U x hx))
      = (overlapSnd c₁ c₂).stalkMap (overlapPointOver c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have hSigmaEq : stalkMapFst c₁ c₂ x hx h ≫ σ
      = stalkMapSnd c₁ c₂ x hx h ≫ σ := by
    rw [stalk_map_fst_def, stalk_map_snd_def, Category.assoc, Category.assoc,
      ← hCompositeStalkMap, ← hStalkMap]
    exact hCompositeMap
  intro a
  have hc := congrArg CommRingCat.Hom.hom hSigmaEq
  have h0 : σ.hom ((stalkMapFst c₁ c₂ x hx h).hom a)
      = σ.hom ((stalkMapSnd c₁ c₂ x hx h).hom a) := DFunLike.congr_fun hc a
  refine mem_maximalIdeal_of_map_eq_zero σ.hom ?_
  rw [map_sub, ← h0, sub_self]

theorem overlap_comap_stalk_ideals_eq
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hinv : PenultimateProductContainment k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (hCoordEq31 : ∀ i : Fin n, i ≠ j → c₁.coord2 i = c₂.coord2 i)
    (x : X) (hx : x ∈ U)
    (hCoordMem17 : c₁.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩)
    (hSecondProp : c₂.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (chartOverlap c₁ c₂)]
    (h : ChartsAgreeAtResidue c₁ c₂ x hx) :
    stalkIdeal (I.comap (overlapFst c₁ c₂)) (overlapPointOver c₁ c₂ x hx h) =
      stalkIdeal (I.comap (overlapSnd c₁ c₂)) (overlapPointOver c₁ c₂ x hx h) := by
  classical
  obtain ⟨hCoordMap, hScalar5, hChartComparison⟩ := overlap_stalk_map_relations k p c₁ c₂ x hx h
  have hStalkMapDiff : ∀ a : ↥(X.presheaf.stalk x),
      (stalkMapFst c₁ c₂ x hx h).hom a - (stalkMapSnd c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (hChartComparison a)
    rwa [neg_sub] at hneg
  have hfb : (overlapFst c₁ c₂).base (overlapPointOver c₁ c₂ x hx h) = x :=
    overlap_fst_point_eq c₁ c₂ x hx h
  have hBaseEq11 : (overlapSnd c₁ c₂).base (overlapPointOver c₁ c₂ x hx h) = x :=
    overlap_snd_point_eq c₁ c₂ x hx h
  let stalkAlgebra2 : Algebra k ↥(X.presheaf.stalk x) := stalkAlgebra4 k p x
  have hStalkNoetherian : IsNoetherianRing
      ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) := inferInstance
  let rationalStalkAlgebra : Algebra ℚ ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((stalkBaseRingHom k (overlapFst c₁ c₂ ≫ p) (overlapPointOver c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hinv' : penultimateIdeal k p I m * derivIdealSheaf k p I ≤ I := hinv
  have hMulLe72 : stalkIdeal (penultimateIdeal k p I m) x * derivIdeal k (stalkIdeal I x)
      ≤ stalkIdeal I x := by
    have h0 := stalk_ideal_mono hinv' x
    rw [stalk_ideal_mul, stalk_deriv_ideal_sheaf k p I x] at h0
    exact h0
  have hM₁ : (X.presheaf.germ U x hx).hom (c₁.coord2 j)
      ∈ stalkIdeal (penultimateIdeal k p I m) x :=
    germ_mem_stalk_ideal (penultimateIdeal k p I m) x ⟨U, hU⟩ hx hCoordMem17
  have hM₂ : (X.presheaf.germ U x hx).hom (c₂.coord2 j)
      ∈ stalkIdeal (penultimateIdeal k p I m) x :=
    germ_mem_stalk_ideal (penultimateIdeal k p I m) x ⟨U, hU⟩ hx hSecondProp
  have hGermEq3 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.coord2 i) = (X.presheaf.germ U x hx).hom (c₂.coord2 i) :=
    fun i hi => congrArg _ (hCoordEq31 i hi)
  have h12 : Ideal.map (stalkMapFst c₁ c₂ x hx h).hom (stalkIdeal I x)
      ≤ Ideal.map (stalkMapSnd c₁ c₂ x hx h).hom (stalkIdeal I x) := by
    have hNonzero : ∀ i : Fin n, i ≠ j →
        (stalkMapSnd c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.coord2 i))
          = (stalkMapFst c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₁.coord2 i)) := by
      intro i hi
      rw [hGermEq3 i hi, ← hCoordMap i, hGermEq3 i hi]
    have hj' : (stalkMapSnd c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.coord2 j))
        + (stalkMapSnd c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord2 j)
              - (X.presheaf.germ U x hx).hom (c₁.coord2 j))
        = (stalkMapFst c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.coord2 j)) := by
      rw [map_sub, hCoordMap j]
      ring
    have hβ : (stalkMapSnd c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.coord2 j)
          - (X.presheaf.germ U x hx).hom (c₁.coord2 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) :=
      transported_stalk_map_mem_maximal (overlapSnd c₁ c₂) (overlapPointOver c₁ c₂ x hx h) x
        hBaseEq11 (Submodule.sub_mem _ hg₂ hg₁)
    exact (stalk_coord_shift_ideal_and_congruence k p hU c₁ j x hx (fun _ => rfl)
      (stalkMapSnd c₁ c₂ x hx h).hom (stalkMapFst c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.coord2 j) - (X.presheaf.germ U x hx).hom (c₁.coord2 j))
      hChartComparison hβ (fun a => (hScalar5 a).symm) hNonzero hj').1
      (stalkIdeal (penultimateIdeal k p I m) x) (stalkIdeal I x)
      (Submodule.sub_mem _ hM₂ hM₁) hMulLe72
  have h21 : Ideal.map (stalkMapSnd c₁ c₂ x hx h).hom (stalkIdeal I x)
      ≤ Ideal.map (stalkMapFst c₁ c₂ x hx h).hom (stalkIdeal I x) := by
    have hNonzero : ∀ i : Fin n, i ≠ j →
        (stalkMapFst c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.coord2 i))
          = (stalkMapSnd c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.coord2 i)) := by
      intro i hi
      rw [← hGermEq3 i hi, hCoordMap i, hGermEq3 i hi]
    have hj' : (stalkMapFst c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.coord2 j))
        + (stalkMapFst c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.coord2 j)
              - (X.presheaf.germ U x hx).hom (c₂.coord2 j))
        = (stalkMapSnd c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord2 j)) := by
      rw [map_sub, ← hCoordMap j]
      ring
    have hβ : (stalkMapFst c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₁.coord2 j)
          - (X.presheaf.germ U x hx).hom (c₂.coord2 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) :=
      transported_stalk_map_mem_maximal (overlapFst c₁ c₂) (overlapPointOver c₁ c₂ x hx h) x
        hfb (Submodule.sub_mem _ hg₁ hg₂)
    exact (stalk_coord_shift_ideal_and_congruence k p hU c₂ j x hx (fun _ => rfl)
      (stalkMapFst c₁ c₂ x hx h).hom (stalkMapSnd c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord2 j) - (X.presheaf.germ U x hx).hom (c₂.coord2 j))
      hStalkMapDiff hβ hScalar5 hNonzero hj').1
      (stalkIdeal (penultimateIdeal k p I m) x) (stalkIdeal I x)
      (Submodule.sub_mem _ hM₁ hM₂) hMulLe72
  have key : Ideal.map (stalkMapFst c₁ c₂ x hx h).hom (stalkIdeal I x)
      = Ideal.map (stalkMapSnd c₁ c₂ x hx h).hom (stalkIdeal I x) :=
    le_antisymm h12 h21
  rw [stalk_ideal_comap, stalk_ideal_comap,
    map_stalk_ideal_eq_transport (overlapFst c₁ c₂) I (overlapPointOver c₁ c₂ x hx h) x hfb,
    map_stalk_ideal_eq_transport (overlapSnd c₁ c₂) I (overlapPointOver c₁ c₂ x hx h) x hBaseEq11]
  exact key

private theorem fromSpecStalk_eq_of_transport {X Z : Scheme.{u}} (z : ↥Z) {x₁ x₂ : ↥X}
    (hx : x₁ = x₂) (α : X.presheaf.stalk x₁ ⟶ Z.presheaf.stalk z)
    (β : X.presheaf.stalk x₂ ⟶ Z.presheaf.stalk z)
    (hαβ : α = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hx) ≫ β) :
    Spec.map α ≫ X.fromSpecStalk x₁ = Spec.map β ≫ X.fromSpecStalk x₂ := by
  subst hx
  rw [hαβ, eqToHom_refl, Category.id_comp]

private theorem fromSpecStalk_comp_eq_of_stalk_eq {X Y Z : Scheme.{u}} (precomp3 : Z ⟶ Y) (f g : Y ⟶ X) (z : ↥Z)
    (w : ↥Y) (hw : precomp3.base z = w) (x : ↥X) (hf : f.base w = x) (hg : g.base w = x)
    (φ₁ φ₂ : X.presheaf.stalk x ⟶ Y.presheaf.stalk w)
    (hφ₁ : φ₁ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w)
    (hφ₂ : φ₂ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap w)
    (ρ : Y.presheaf.stalk w ⟶ Z.presheaf.stalk z)
    (hρ : ρ = eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm) ≫ precomp3.stalkMap z)
    (hStalkEq2 : ∀ a : ↥(X.presheaf.stalk x), ρ.hom (φ₁.hom a) = ρ.hom (φ₂.hom a)) :
    Z.fromSpecStalk z ≫ precomp3 ≫ f = Z.fromSpecStalk z ≫ precomp3 ≫ g := by
  subst hφ₁
  subst hφ₂
  subst hρ
  subst hw
  subst hf
  have hLocalProperty : f.stalkMap (precomp3.base z) ≫ precomp3.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm)
          ≫ (g.stalkMap (precomp3.base z) ≫ precomp3.stalkMap z) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have ha := hStalkEq2 a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToHom_refl,
      CommRingCat.hom_id, RingHom.id_apply] at ha ⊢
    exact ha
  have key := fromSpecStalk_eq_of_transport (X := X) z hg.symm
    (f.stalkMap (precomp3.base z) ≫ precomp3.stalkMap z) (g.stalkMap (precomp3.base z) ≫ precomp3.stalkMap z) hLocalProperty
  have L : ∀ u : Y ⟶ X, Z.fromSpecStalk z ≫ precomp3 ≫ u
      = Spec.map (u.stalkMap (precomp3.base z) ≫ precomp3.stalkMap z)
        ≫ X.fromSpecStalk (u.base (precomp3.base z)) := by
    intro u
    rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk precomp3 (x := z), Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := precomp3.base z), ← Category.assoc,
      ← Spec.map_comp]
  rw [L f, L g]
  exact key

private theorem subscheme_appLE_eq_zero_of_mem {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) {s : Γ(Y, V.1)} (hs : s ∈ J.ideal V) :
    (J.subschemeι.appLE V.1 (J.subschemeι ⁻¹ᵁ V.1) le_rfl).hom s = 0 := by
  have hStalkEq2 : J.subschemeι.ker = J := Scheme.IdealSheafData.ker_subschemeι ..
  have h2 : s ∈ (J.subschemeι.ker).ideal V := by rw [hStalkEq2]; exact hs
  have h3 : (J.subschemeι.app V.1).hom s = 0 :=
    RingHom.mem_ker.mp (J.subschemeι.ideal_ker_le V h2)
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]

private theorem comap_subscheme_germ_eq_zero {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.IdealSheafData)
    (z : ↥((M.comap f).subscheme)) (w : ↥Y)
    (hw : (M.comap f).subschemeι.base z = w)
    (x : ↥X) (hf : f.base w = x) (U : X.Opens) (hU : IsAffineOpen U) (hxU : x ∈ U)
    (V : Y.Opens) (hV : IsAffineOpen V) (hwV : w ∈ V) (hVLe9 : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (hs : s ∈ M.ideal ⟨U, hU⟩) :
    (eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm)
        ≫ (M.comap f).subschemeι.stalkMap z).hom
      ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w).hom
        ((X.presheaf.germ U x hxU).hom s)) = 0 := by
  rw [transported_stalk_map_germ f w x hf U hxU V hwV hVLe9 s]
  have hzV : z ∈ (M.comap f).subschemeι ⁻¹ᵁ V := by
    show (M.comap f).subschemeι.base z ∈ V
    rw [hw]
    exact hwV
  rw [transported_stalk_map_germ (M.comap f).subschemeι z w hw V hwV
      ((M.comap f).subschemeι ⁻¹ᵁ V) hzV le_rfl ((f.appLE U V hVLe9).hom s)]
  have h3 : (f.appLE U V hVLe9).hom s ∈ (M.comap f).ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.app_le_mem_comap_ideal M f ⟨U, hU⟩ ⟨V, hV⟩ hVLe9 hs
  rw [subscheme_appLE_eq_zero_of_mem (M.comap f) ⟨V, hV⟩ h3, map_zero]

private theorem overlap_stalk_eq_of_coords_killed
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (hCoordEq31 : ∀ i : Fin n, i ≠ j → c₁.coord2 i = c₂.coord2 i)
    (x : X) (hx : x ∈ U)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (chartOverlap c₁ c₂)]
    (h : ChartsAgreeAtResidue c₁ c₂ x hx)
    (C : CommRingCat.{u})
    (ρ : (chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h) ⟶ C)
    (hv₁ : ρ.hom ((stalkMapFst c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord2 j))) = 0)
    (hv₂ : ρ.hom ((stalkMapFst c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.coord2 j))) = 0) :
    ∀ a : ↥(X.presheaf.stalk x),
      ρ.hom ((stalkMapFst c₁ c₂ x hx h).hom a)
        = ρ.hom ((stalkMapSnd c₁ c₂ x hx h).hom a) := by
  classical
  obtain ⟨hCoordMap, hScalar5, hChartComparison⟩ := overlap_stalk_map_relations k p c₁ c₂ x hx h
  have hStalkMapDiff : ∀ a : ↥(X.presheaf.stalk x),
      (stalkMapFst c₁ c₂ x hx h).hom a - (stalkMapSnd c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (hChartComparison a)
    rwa [neg_sub] at hneg
  have hfb : (overlapFst c₁ c₂).base (overlapPointOver c₁ c₂ x hx h) = x :=
    overlap_fst_point_eq c₁ c₂ x hx h
  have hGermEq3 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.coord2 i) = (X.presheaf.germ U x hx).hom (c₂.coord2 i) :=
    fun i hi => congrArg _ (hCoordEq31 i hi)
  let stalkAlgebra2 : Algebra k ↥(X.presheaf.stalk x) := stalkAlgebra4 k p x
  have hStalkNoetherian : IsNoetherianRing
      ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) := inferInstance
  let rationalStalkAlgebra : Algebra ℚ ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((stalkBaseRingHom k (overlapFst c₁ c₂ ≫ p) (overlapPointOver c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hNonzero : ∀ i : Fin n, i ≠ j →
      (stalkMapFst c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.coord2 i))
        = (stalkMapSnd c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.coord2 i)) := by
    intro i hi
    rw [← hGermEq3 i hi, hCoordMap i, hGermEq3 i hi]
  have hj' : (stalkMapFst c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.coord2 j))
      + (stalkMapFst c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.coord2 j)
            - (X.presheaf.germ U x hx).hom (c₂.coord2 j))
      = (stalkMapSnd c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.coord2 j)) := by
    rw [map_sub, ← hCoordMap j]
    ring
  have hβ : (stalkMapFst c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord2 j)
        - (X.presheaf.germ U x hx).hom (c₂.coord2 j))
      ∈ IsLocalRing.maximalIdeal
          ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ x hx h)) :=
    transported_stalk_map_mem_maximal (overlapFst c₁ c₂) (overlapPointOver c₁ c₂ x hx h) x
      hfb (Submodule.sub_mem _ hg₁ hg₂)
  have hbMem24 : (stalkMapFst c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.coord2 j)
        - (X.presheaf.germ U x hx).hom (c₂.coord2 j)) ∈ RingHom.ker ρ.hom := by
    rw [RingHom.mem_ker, map_sub, map_sub, hv₁, hv₂, sub_zero]
  have hsub := (stalk_coord_shift_ideal_and_congruence k p hU c₂ j x hx (fun _ => rfl)
    (stalkMapFst c₁ c₂ x hx h).hom (stalkMapSnd c₁ c₂ x hx h).hom
    ((X.presheaf.germ U x hx).hom (c₁.coord2 j) - (X.presheaf.germ U x hx).hom (c₂.coord2 j))
    hStalkMapDiff hβ hScalar5 hNonzero hj').2 (RingHom.ker ρ.hom) hbMem24
  intro a
  have ha := hsub a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ha
  exact ha

theorem penultimate_overlap_spec_stalk_eq
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hCond18 : PenultimateProductContainment k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (hCoordEq31 : ∀ i : Fin n, i ≠ j → c₁.coord2 i = c₂.coord2 i)
    (x : X) (hx : x ∈ U)
    (hCoordMem17 : c₁.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩)
    (hSecondProp : c₂.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hxMemSupport2 : x ∈ (penultimateIdeal k p I m).support)
    [IsLocallyNoetherian (chartOverlap c₁ c₂)]
    [IsLocallyNoetherian ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subscheme]
    (h : ChartsAgreeAtResidue c₁ c₂ x hx)
    (z : ↥(((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subscheme))
    (hz : ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι.base z =
      overlapPointOver c₁ c₂ x hx h) :
    (((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ≫
          overlapFst c₁ c₂ =
      (((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ≫
          overlapSnd c₁ c₂ := by
  classical
  obtain ⟨V₀, hxMemVZero, hV0Prop⟩ :=
    AlgebraicGeometry.Scheme.exists_affine_open_mem2 (overlapPointOver c₁ c₂ x hx h)
  have hOverlapMem : overlapPointOver c₁ c₂ x hx h ∈ (overlapFst c₁ c₂) ⁻¹ᵁ U := by
    show (overlapFst c₁ c₂).base (overlapPointOver c₁ c₂ x hx h) ∈ U
    rw [overlap_fst_point_eq c₁ c₂ x hx h]
    exact hx
  obtain ⟨t, htMem, hwt⟩ := hV0Prop.exists_basicOpen_le
    (V := (V₀ ⊓ ((overlapFst c₁ c₂) ⁻¹ᵁ U) : (chartOverlap c₁ c₂).Opens))
    ⟨overlapPointOver c₁ c₂ x hx h, ⟨hxMemVZero, hOverlapMem⟩⟩ hxMemVZero
  have hBasicAffine : IsAffineOpen ((chartOverlap c₁ c₂).basicOpen t) := hV0Prop.basicOpen t
  have hBasicLe : ((chartOverlap c₁ c₂).basicOpen t) ≤ (overlapFst c₁ c₂) ⁻¹ᵁ U :=
    fun y hy => (htMem hy).2
  refine fromSpecStalk_comp_eq_of_stalk_eq
    ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι
    (overlapFst c₁ c₂) (overlapSnd c₁ c₂) z (overlapPointOver c₁ c₂ x hx h) hz x
    (overlap_fst_point_eq c₁ c₂ x hx h) (overlap_snd_point_eq c₁ c₂ x hx h)
    (stalkMapFst c₁ c₂ x hx h) (stalkMapSnd c₁ c₂ x hx h)
    (stalk_map_fst_def c₁ c₂ x hx h) (stalk_map_snd_def c₁ c₂ x hx h) _ rfl ?_
  refine overlap_stalk_eq_of_coords_killed k p hU c₁ c₂ j hCoordEq31 x hx hg₁ hg₂ h _ _ ?_ ?_
  · exact comap_subscheme_germ_eq_zero (overlapFst c₁ c₂) (penultimateIdeal k p I m) z
      (overlapPointOver c₁ c₂ x hx h) hz x (overlap_fst_point_eq c₁ c₂ x hx h) U hU hx
      ((chartOverlap c₁ c₂).basicOpen t) hBasicAffine hwt hBasicLe (c₁.coord2 j) hCoordMem17
  · exact comap_subscheme_germ_eq_zero (overlapFst c₁ c₂) (penultimateIdeal k p I m) z
      (overlapPointOver c₁ c₂ x hx h) hz x (overlap_fst_point_eq c₁ c₂ x hx h) U hU hx
      ((chartOverlap c₁ c₂).basicOpen t) hBasicAffine hwt hBasicLe (c₂.coord2 j) hSecondProp

private theorem exists_open_preimage_closed_immersion {Y Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f]
    (W : Z.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = W := by
  have hind := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing
  obtain ⟨t, ht, htEq⟩ := hind.isOpen_iff.mp W.2
  exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext htEq⟩

private theorem restrict_eq_of_le {Z Y : Scheme.{u}} {W₀ W' : Z.Opens} (hle : W₀ ≤ W')
    {f g : Z ⟶ Y} (hfg : W'.ι ≫ f = W'.ι ≫ g) : W₀.ι ≫ f = W₀.ι ≫ g := by
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc, hfg, Category.assoc]

theorem one_coord_overlap_compatibility
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m)
    (hinv : PenultimateProductContainment k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : EtaleCoordinateChart p U n) (j : Fin n)
    (hCoordEq31 : ∀ i : Fin n, i ≠ j → c₁.coord2 i = c₂.coord2 i)
    (x : X) (hx : x ∈ U)
    (hCoordMem17 : c₁.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩)
    (hSecondProp : c₂.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.coord2 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hsupp : x ∈ (penultimateIdeal k p I m).support)
    [IsLocallyNoetherian (chartOverlap c₁ c₂)]
    [IsLocallyNoetherian ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subscheme] :
    ∃ h : ChartsAgreeAtResidue c₁ c₂ x hx,
      ∃ W : (chartOverlap c₁ c₂).Opens, overlapPointOver c₁ c₂ x hx h ∈ W ∧
        (∀ y : ↥(chartOverlap c₁ c₂), y ∈ W →
            stalkIdeal (I.comap (overlapFst c₁ c₂)) y =
              stalkIdeal (I.comap (overlapSnd c₁ c₂)) y) ∧
        restrictIdeal2 (I.comap (overlapFst c₁ c₂)) W =
          restrictIdeal2 (I.comap (overlapSnd c₁ c₂)) W ∧
        ((((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ≫
                overlapFst c₁ c₂ =
            (((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ≫
                overlapSnd c₁ c₂) ∧
        ((c₁.coordinateIdeal {j}).comap (pullback.fst c₁.map c₂.map) =
          (c₂.coordinateIdeal {j}).comap (pullback.snd c₁.map c₂.map)) ∧
        ∀ S : Finset (Fin n), j ∉ S → c₁.coordinateIdeal S = c₂.coordinateIdeal S := by
  classical
  have hCompat : ChartsAgreeAtResidue c₁ c₂ x hx :=
    charts_agree_of_one_coord_vanishing c₁ c₂ j x hx hCoordEq31 hg₁ hg₂
  have hst : stalkIdeal (I.comap (overlapFst c₁ c₂)) (overlapPointOver c₁ c₂ x hx hCompat) =
      stalkIdeal (I.comap (overlapSnd c₁ c₂)) (overlapPointOver c₁ c₂ x hx hCompat) :=
    overlap_comap_stalk_ideals_eq k p I hm hinv hU c₁ c₂ j hCoordEq31 x hx hCoordMem17 hSecondProp hg₁ hg₂
      hCompat
  obtain ⟨W₁, hxMemWOne, hW₁⟩ :=
    stalk_ideal_eq_nhds (I.comap (overlapFst c₁ c₂)) (I.comap (overlapSnd c₁ c₂))
      (overlapPointOver c₁ c₂ x hx hCompat) hst
  have hSupportMem : overlapPointOver c₁ c₂ x hx hCompat ∈
      ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).support := by
    have hz : (overlapFst c₁ c₂).base (overlapPointOver c₁ c₂ x hx hCompat) ∈
        (penultimateIdeal k p I m).support := by
      rw [overlap_fst_point_eq c₁ c₂ x hx hCompat]
      exact hsupp
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  have hrange : overlapPointOver c₁ c₂ x hx hCompat ∈
      Set.range (((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hSupportMem
  obtain ⟨z, hz⟩ := hrange
  have hCompatEq := penultimate_overlap_spec_stalk_eq k p I hm hinv hU c₁ c₂ j hCoordEq31 x hx
    hCoordMem17 hSecondProp hg₁ hg₂ hsupp hCompat z hz
  obtain ⟨W', hxMemWPrime, hW'⟩ :=
    AlgebraicGeometry.spread_out_unique_of_isGermInjective'
      (((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ≫ overlapFst c₁ c₂)
      (((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ≫ overlapSnd c₁ c₂)
      hCompatEq
  obtain ⟨V, hV⟩ :=
    exists_open_preimage_closed_immersion ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι W'
  have hMemV : overlapPointOver c₁ c₂ x hx hCompat ∈ V := by
    have h1 : z ∈ ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ⁻¹ᵁ V := by
      rw [hV]
      exact hxMemWPrime
    have h2 : ((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι.base z ∈ V := h1
    rw [hz] at h2
    exact h2
  have hLocalProperty : ∀ y : ↥(chartOverlap c₁ c₂), y ∈ W₁ ⊓ V →
      stalkIdeal (I.comap (overlapFst c₁ c₂)) y =
        stalkIdeal (I.comap (overlapSnd c₁ c₂)) y := fun y hy => hW₁ y hy.1
  have hle : (((penultimateIdeal k p I m).comap (overlapFst c₁ c₂)).subschemeι ⁻¹ᵁ (W₁ ⊓ V))
      ≤ W' := by
    rw [← hV]
    intro w hw
    exact hw.2
  exact ⟨hCompat, W₁ ⊓ V, ⟨hxMemWOne, hMemV⟩, hLocalProperty,
    restrict_eq_of_stalk_eq _ _ (W₁ ⊓ V) hLocalProperty,
    restrict_eq_of_le hle hW',
    coordinate_ideal_comap_eq c₁ c₂ {j},
    fun S hS => coordinate_ideal_eq_of_coords_eq hU c₁ c₂ S (by
      intro i hi
      refine hCoordEq31 i ?_
      rintro rfl
      exact hS hi)⟩

end SchemeGeometry
