/- Reading edition
Glues weighted coefficient ideals of iterated derivative powers into an ideal sheaf,
checks compatibility with basic opens, and proves derivative step, top derivative and
absorption identities for this weighted ideal.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedCoefficientIdeals

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry

private theorem list_prod_ideal {X : Scheme.{u}} (g : ℕ → X.IdealSheafData) (l : List ℕ)
    (U : X.affineOpens) :
    ((l.map g).prod).ideal U = (l.map (fun j => (g j).ideal U)).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top,
        Scheme.IdealSheafData.ideal_top]
      exact Ideal.one_eq_top.symm
  | cons a t ih =>
      have hmul : ((g a) * (t.map g).prod).ideal U
          = (g a).ideal U * ((t.map g).prod).ideal U := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hmul, ih]

private theorem map_finset_prod {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ → Ideal R) (n : ℕ) :
    Ideal.map φ (∏ j ∈ Finset.range n, g j) = ∏ j ∈ Finset.range n, Ideal.map φ (g j) :=
  map_prod (Ideal.mapHom φ) g (Finset.range n)

private theorem map_monomialIdeal (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m : ℕ)
    (c : ℕ → ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (iteratedDerivIdeal k j J) = iteratedDerivIdeal k j (Ideal.map φ J)) :
    Ideal.map φ (monomialIdeal k J m c) = monomialIdeal k (Ideal.map φ J) m c := by
  rw [monomialIdeal_def, monomialIdeal_def, map_finset_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ideal.map_pow, h j]

private theorem map_coefficientIdeal (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m s : ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (iteratedDerivIdeal k j J) = iteratedDerivIdeal k j (Ideal.map φ J)) :
    Ideal.map φ (problemCoefficientIdeal k J m s) = problemCoefficientIdeal k (Ideal.map φ J) m s := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine (coefficientIdeal_le_iff k J m s _).mpr ?_
    intro c hc
    rw [← Ideal.map_le_iff_le_comap, map_monomialIdeal k φ J m c h]
    exact monomialIdeal_le_coefficientIdeal k (Ideal.map φ J) m s c hc
  · refine (coefficientIdeal_le_iff k (Ideal.map φ J) m s _).mpr ?_
    intro c hc
    rw [← map_monomialIdeal k φ J m c h]
    exact Ideal.map_mono (monomialIdeal_le_coefficientIdeal k J m s c hc)

private theorem derivPow_le_coefficientIdeal (k : Type u) [CommRing k] {S : Type u}
    [CommRing S] [Algebra k S] (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (iteratedDerivIdeal k (m - 1) J) ^ t ≤ problemCoefficientIdeal k J m t := by
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have hmono : monomialIdeal k J m (fun j => if j = m - 1 then t else 0)
      = (iteratedDerivIdeal k (m - 1) J) ^ t := by
    rw [monomialIdeal_def]
    refine (Finset.prod_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp
  have hw : weightedDegree3 m (fun j => if j = m - 1 then t else 0) = t := by
    rw [weightedDegree_def]
    refine (Finset.sum_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp [h1]
  rw [← hmono]
  exact monomialIdeal_le_coefficientIdeal k J m t _ (le_of_eq hw.symm)

private theorem monomialProd_ideal_eq (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (c : ℕ → ℕ) (U : X.affineOpens) :
    (((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c j))).prod).ideal U =
      @monomialIdeal k _ _ _ (sectionsAlgebra4 k p U.1) (I.ideal U) m c := by
  have hPowIdeal2 : ∀ (J : X.IdealSheafData) (n : ℕ), (J ^ n).ideal U = (J.ideal U) ^ n := by
    intro J n
    exact congrFun (show (J ^ n).ideal = J.ideal ^ n by
      rw [Scheme.IdealSheafData.ideal_pow]) U
  have key : ((List.range m).map
        (fun j =>
          (@iteratedDerivIdeal k _ Γ(X, U.1) _ (sectionsAlgebra4 k p U.1) j (I.ideal U)) ^ c j)).prod
      = @monomialIdeal k _ Γ(X, U.1) _ (sectionsAlgebra4 k p U.1) (I.ideal U) m c :=
    list_prod_map_range _ m
  simp only [list_prod_ideal, hPowIdeal2, iteratedDerivIdealSheaf_ideal]
  exact key

private theorem coefficientIdeal_map_basicOpen (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@problemCoefficientIdeal k _ _ _ (sectionsAlgebra4 k p U.1) (I.ideal U) m s) =
        @problemCoefficientIdeal k _ _ _ (sectionsAlgebra4 k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) m s := by
  intro U f
  let algK : Algebra k Γ(X, U.1) := sectionsAlgebra4 k p U.1
  let algBasic : Algebra k Γ(X, X.basicOpen f) := sectionsAlgebra4 k p (X.basicOpen f)
  have hI : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have hd : ∀ j : ℕ,
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@iteratedDerivIdeal k _ Γ(X, U.1) _ algK j (I.ideal U)) =
        @iteratedDerivIdeal k _ Γ(X, X.basicOpen f) _ algBasic j
          (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U)) := by
    intro j
    have h1 := (iteratedDerivIdealSheaf k p j I).map_ideal_basicOpen U f
    rw [iteratedDerivIdealSheaf_ideal, iteratedDerivIdealSheaf_ideal] at h1
    exact h1.trans (congrArg (@iteratedDerivIdeal k _ Γ(X, X.basicOpen f) _ algBasic j) hI.symm)
  have h2 := @map_coefficientIdeal k _ Γ(X, U.1) Γ(X, X.basicOpen f) _ _ algK algBasic
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) m s hd
  exact h2.trans (congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    @problemCoefficientIdeal k _ Γ(X, X.basicOpen f) _ algBasic J m s) hI)

private noncomputable def weightedDerivativeIdealData (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    X.IdealSheafData where
  ideal U := @problemCoefficientIdeal k _ _ _ (sectionsAlgebra4 k p U.1) (I.ideal U) m s
  map_ideal_basicOpen := coefficientIdeal_map_basicOpen k p I m s

@[simp] theorem weightedDerivativeIdeal_ideal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) (U : X.affineOpens) :
    (weightedDerivativeIdeal k p I m s).ideal U =
      @problemCoefficientIdeal k _ _ _ (sectionsAlgebra4 k p U.1) (I.ideal U) m s := by
  refine le_antisymm ?_ ?_
  · have hle : weightedDerivativeIdeal k p I m s ≤ weightedDerivativeIdealData k p I m s := by
      rw [weighted_derivative_ideal_def]
      refine iSup_le fun c => ?_
      have key : ∀ V : X.affineOpens,
          (((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c.1 j))).prod).ideal V ≤
            (weightedDerivativeIdealData k p I m s).ideal V := by
        intro V
        rw [monomialProd_ideal_eq k p I m c.1 V]
        exact @monomialIdeal_le_coefficientIdeal k _ Γ(X, V.1) _ (sectionsAlgebra4 k p V.1)
          (I.ideal V) m s c.1 c.2
      exact key
    exact hle U
  · refine (@coefficientIdeal_le_iff k _ Γ(X, U.1) _ (sectionsAlgebra4 k p U.1)
      (I.ideal U) m s _).mpr ?_
    intro c hc
    rw [← monomialProd_ideal_eq k p I m c U]
    have hmono : ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c j))).prod ≤
        weightedDerivativeIdeal k p I m s := by
      rw [weighted_derivative_ideal_def]
      exact le_iSup (fun d : {d : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * d j} =>
        ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (d.1 j))).prod) ⟨c, hc⟩
    exact hmono U

private theorem iteratedDeriv_pow_le_weighted (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (iteratedDerivIdealSheaf k p (m - 1) I) ^ t ≤ weightedDerivativeIdeal k p I m t := by
  have h : ∀ U : X.affineOpens,
      ((iteratedDerivIdealSheaf k p (m - 1) I) ^ t).ideal U ≤ (weightedDerivativeIdeal k p I m t).ideal U := by
    intro U
    have hPowIdeal2 : ((iteratedDerivIdealSheaf k p (m - 1) I) ^ t).ideal U
        = ((iteratedDerivIdealSheaf k p (m - 1) I).ideal U) ^ t :=
      congrFun (show ((iteratedDerivIdealSheaf k p (m - 1) I) ^ t).ideal
          = (iteratedDerivIdealSheaf k p (m - 1) I).ideal ^ t by
        rw [Scheme.IdealSheafData.ideal_pow]) U
    rw [hPowIdeal2, iteratedDerivIdealSheaf_ideal, weightedDerivativeIdeal_ideal]
    exact @derivPow_le_coefficientIdeal k _ Γ(X, U.1) _ (sectionsAlgebra4 k p U.1)
      (I.ideal U) m hm t
  exact h

private theorem weightedDerivativeIdeal_one (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    weightedDerivativeIdeal k p I m 1 = iteratedDerivIdealSheaf k p (m - 1) I := by
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (weightedDerivativeIdeal k p I m 1).ideal U ≤ (iteratedDerivIdealSheaf k p (m - 1) I).ideal U := by
      intro U
      rw [weightedDerivativeIdeal_ideal, iteratedDerivIdealSheaf_ideal]
      exact @coefficientIdeal_one_le k _ Γ(X, U.1) _ (sectionsAlgebra4 k p U.1) (I.ideal U) m hm
    exact h
  · have h := iteratedDeriv_pow_le_weighted k p I m hm 1
    rwa [pow_one] at h

theorem weighted_ideal_derivative_step : WeightedIdealDerivativeStep.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (derivIdealSheaf k p (weightedDerivativeIdeal k p I m (s + 1))).ideal U ≤
          (weightedDerivativeIdeal k p I m s).ideal U := by
      intro U
      rw [derivIdealSheaf_ideal, weightedDerivativeIdeal_ideal, weightedDerivativeIdeal_ideal]
      exact @derivIdeal_coefficientIdeal_succ_le k _ Γ(X, U.1) _ (sectionsAlgebra4 k p U.1)
        (I.ideal U) m s
    exact h
  · rw [ideal_sheaf_le_iff_stalk_le]
    intro x
    have hOrdLe : orderAt I x ≤ (m : ℕ∞) := hmax.order_bound x
    rcases eq_or_lt_of_le hOrdLe with heq | hlt
    · obtain ⟨U, hU, hxU, n, c, j, hjSpec, -⟩ := exists_vanishing_adapted_coordinate k p I hm x heq
      have hCoordMem : c.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩ :=
        (is_adapted_coordinate_iff_coord_mem k p I m hU c j).mp hjSpec
      rw [penultimateIdeal_on_affine] at hCoordMem
      have hle : @problemCoefficientIdeal k _ Γ(X, U) _ (sectionsAlgebra4 k p U) (I.ideal ⟨U, hU⟩) m s ≤
          @derivIdeal k _ Γ(X, U) _ (sectionsAlgebra4 k p U)
            (@problemCoefficientIdeal k _ Γ(X, U) _ (sectionsAlgebra4 k p U)
              (I.ideal ⟨U, hU⟩) m (s + 1)) := by
        let algK : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
        let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
        have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.is_scalar_tower
        have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
          c.algebra_formally_etale hU
        let ratAlgebra2 : Algebra ℚ Γ(X, U) :=
          RingHom.toAlgebra ((algebraMap k Γ(X, U)).comp (algebraMap ℚ k))
        have hδ : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)
            (c.coord2 j) = 1 := by
          rw [← EtaleCoordinateChart.algebra_coord_eq_chart_coord c j]
          exact CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin n)) Γ(X, U)
            (ULift.up j)
        exact coefficientIdeal_le_derivIdeal_succ k (I.ideal ⟨U, hU⟩) m hm hCoordMem
          (CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)) hδ s
      rw [stalk_ideal_eq_germ_map (weightedDerivativeIdeal k p I m s) x ⟨U, hU⟩ hxU,
        stalk_ideal_eq_germ_map (derivIdealSheaf k p (weightedDerivativeIdeal k p I m (s + 1))) x ⟨U, hU⟩ hxU]
      refine Ideal.map_mono ?_
      simp only [weightedDerivativeIdeal_ideal, derivIdealSheaf_ideal]
      exact hle
    · have hNotMemSupport2 : x ∉ (iteratedDerivIdealSheaf k p (m - 1) I).support := by
        intro hc
        have hmem : x ∈ orderLocus I m := by
          rw [← support_iterated_deriv_eq_order_locus k p I hm]
          exact hc
        exact absurd ((mem_order_locus_iff I m x).mp hmem) (not_le.mpr hlt)
      have htop : stalkIdeal (iteratedDerivIdealSheaf k p (m - 1) I) x = ⊤ :=
        not_not.mp fun hne2 => hNotMemSupport2 ((mem_support_iff_stalk_ne_top _ x).mpr hne2)
      have h1 : stalkIdeal ((iteratedDerivIdealSheaf k p (m - 1) I) ^ (s + 1)) x = ⊤ := by
        rw [stalk_ideal_pow, htop, ← Ideal.one_eq_top, one_pow]
      have h2 : stalkIdeal (weightedDerivativeIdeal k p I m (s + 1)) x ≤
          stalkIdeal (derivIdealSheaf k p (weightedDerivativeIdeal k p I m (s + 1))) x :=
        stalk_ideal_mono (le_derivIdealSheaf k p (weightedDerivativeIdeal k p I m (s + 1))) x
      have h3 : (⊤ : Ideal _) ≤
          stalkIdeal (derivIdealSheaf k p (weightedDerivativeIdeal k p I m (s + 1))) x := by
        rw [← h1]
        exact le_trans
          (stalk_ideal_mono (iteratedDeriv_pow_le_weighted k p I m hm (s + 1)) x) h2
      exact le_trans le_top h3

theorem weighted_ideal_top_derivative : WeightedIdealTopDerivative.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s hs
  have h3 : ∀ t : ℕ, derivIdealSheaf k p (weightedDerivativeIdeal k p I m (t + 1)) = weightedDerivativeIdeal k p I m t :=
    weighted_ideal_derivative_step k X p I m hm hmax
  have step : ∀ j t : ℕ, j ≤ t →
      iteratedDerivIdealSheaf k p j (weightedDerivativeIdeal k p I m t) = weightedDerivativeIdeal k p I m (t - j) := by
    intro j
    induction j with
    | zero =>
        intro t _
        rw [iteratedDerivIdealSheaf_zero, Nat.sub_zero]
    | succ n ih =>
        intro t ht
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hn : n ≤ t' := by omega
        have he : t' + 1 - (n + 1) = t' - n := by omega
        rw [he, iteratedDerivIdealSheaf_add k p n 1 (weightedDerivativeIdeal k p I m (t' + 1)),
          iteratedDerivIdealSheaf_one, h3 t', ih t' hn]
  have hStep := step (s - 1) s (by omega)
  have hSubOne : s - (s - 1) = 1 := by omega
  rw [hStep, hSubOne, weightedDerivativeIdeal_one k p I m hm]

theorem weighted_ideal_derivative_absorption :
    WeightedIdealDerivativeAbsorption.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s hs
  have key : ∀ U : X.affineOpens,
      ((iteratedDerivIdealSheaf k p (s - 1) (weightedDerivativeIdeal k p I m s)) *
          derivIdealSheaf k p (weightedDerivativeIdeal k p I m s)).ideal U ≤
        (weightedDerivativeIdeal k p I m s).ideal U := by
    intro U
    have hmul : ((iteratedDerivIdealSheaf k p (s - 1) (weightedDerivativeIdeal k p I m s)) *
          derivIdealSheaf k p (weightedDerivativeIdeal k p I m s)).ideal U =
        (iteratedDerivIdealSheaf k p (s - 1) (weightedDerivativeIdeal k p I m s)).ideal U *
          (derivIdealSheaf k p (weightedDerivativeIdeal k p I m s)).ideal U := by
      simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    rw [hmul, iteratedDerivIdealSheaf_ideal, derivIdealSheaf_ideal, weightedDerivativeIdeal_ideal]
    exact @iteratedDeriv_mul_deriv_le k _ Γ(X, U.1) _ (sectionsAlgebra4 k p U.1) (I.ideal U) m s hs
  exact key

end SchemeGeometry
