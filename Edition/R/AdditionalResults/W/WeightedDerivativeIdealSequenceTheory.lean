/- Reading edition
Uses order locus comparisons and controlled transform bounds to establish intermediate
ideal sequence equivalence and coefficient ideal properties, assembling the theory under
decreasing and multiplicative hypotheses.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealSheaf
import R.AdditionalResults.W.WeightedIdealLcmAndOrderProperties
import R.AdditionalResults.W.WeightedDerivativeIdealTransforms
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem exists_affine_open_mem3 {X : Scheme.{u}} (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1.1 := by
  have hx : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
    trivial
  obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨U, hU⟩

private theorem stalk_ideal_iSup_le {X : Scheme.{u}} {ι : Type}
    (F : ι → X.IdealSheafData) (x : X) (targetIdeal : Ideal (X.presheaf.stalk x))
    (h : ∀ i, stalkIdeal (F i) x ≤ targetIdeal) : stalkIdeal (iSup F) x ≤ targetIdeal := by
  obtain ⟨U, hU2⟩ := exists_affine_open_mem3 x
  have hxU : x ∈ U.1 := hU2
  have hIdealSup : (iSup F).ideal U = ⨆ i, (F i).ideal U := by
    simp only [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  rw [stalk_ideal_eq_germ_map _ x U hxU, hIdealSup, (Ideal.gc_map_comap _).l_iSup]
  refine iSup_le fun i => ?_
  rw [← stalk_ideal_eq_germ_map (F i) x U hxU]
  exact h i

private theorem list_range_sum_eq_finset_sum2 (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ j ∈ Finset.range n, w j := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

private theorem prod_pow_supported_at_zero {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) (s n : ℕ) :
    ((List.range (n + 1)).map (fun j => f j ^ (if j = 0 then s else 0))).prod = f 0 ^ s := by
  induction n with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp

private theorem mem_orderLocus_list_prod {X : Scheme.{u}} (x : X)
    (g : ℕ → X.IdealSheafData) (w : ℕ → ℕ) (h : ∀ j, x ∈ orderLocus (g j) (w j)) (l : List ℕ) :
    x ∈ orderLocus ((l.map g).prod) ((l.map w).sum) := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      rw [order_locus_zero]
      exact Set.mem_univ x
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact inter_order_locus_subset_mul _ _ _ _ ⟨h a, ih⟩

theorem orderLocus_subset_weighted (k : Type u) [Field k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : Y.IdealSheafData) (m n : ℕ) :
    orderLocus A m ⊆ orderLocus (weightedDerivativeIdeal k p A m n) n := by
  intro x hx
  rw [mem_order_locus_iff_stalk_le_pow, weighted_derivative_ideal_def]
  refine stalk_ideal_iSup_le _ x _ ?_
  rintro ⟨c, hc⟩
  refine (mem_order_locus_iff_stalk_le_pow _ n x).mp ?_
  have key := mem_orderLocus_list_prod x (fun j => iteratedDerivIdealSheaf k p j A ^ c j)
      (fun j => c j * (m - j))
      (fun j => order_locus_subset_pow _ _ _
        (order_locus_subset_iterated_deriv k p A j m hx)) (List.range m)
  have hn : n ≤ ((List.range m).map (fun j => c j * (m - j))).sum := by
    rw [list_range_sum_eq_finset_sum2]
    refine le_trans hc (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
  exact order_locus_antitone_threshold _ hn key

theorem orderLocus_pow_mul (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (A : X.IdealSheafData)
    (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    orderLocus (A ^ s) (m * s) = orderLocus A m := by
  rw [mul_comm]
  exact order_locus_pow_mul k p A hs m

theorem orderLocus_eq_of_intermediate (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m : ℕ)
    {s : ℕ} (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ weightedDerivativeIdeal k p I m (m * s)) :
    orderLocus J (m * s) = orderLocus I m := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← orderLocus_pow_mul k p I m hs]
    exact order_locus_antitone_ideal h1 (m * s)
  · exact fun x hx => order_locus_antitone_ideal h2 (m * s)
      (orderLocus_subset_weighted k p I m (m * s) hx)

theorem pow_le_weightedDerivativeIdeal (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    I ^ s ≤ weightedDerivativeIdeal k p I m (m * s) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsum : (m' + 1) * s ≤
      ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * (if j = 0 then s else 0) := by
    have h := Finset.sum_eq_single_of_mem (s := Finset.range (m' + 1))
      (f := fun j => (m' + 1 - j) * (if j = 0 then s else 0)) 0
      (Finset.mem_range.mpr (Nat.succ_pos m'))
      (fun b _ hb => by simp [hb])
    rw [h]
    simp
  have hle := le_iSup
    (fun c : {c : ℕ → ℕ // (m' + 1) * s ≤ ∑ j ∈ Finset.range (m' + 1), (m' + 1 - j) * c j} =>
      ((List.range (m' + 1)).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c.1 j))).prod)
    ⟨fun j => if j = 0 then s else 0, hsum⟩
  rw [weighted_derivative_ideal_def]
  refine le_trans (le_of_eq ?_) hle
  have := prod_pow_supported_at_zero (fun j => iteratedDerivIdealSheaf k p j I) s m'
  rw [this]
  simp

theorem coefficientWeight_factorizations {m : ℕ} (hm : 1 ≤ m) :
    ∃ r s : ℕ, m - 1 ≤ r ∧ coefficientWeight2 m = r * weightLcm m ∧ 1 ≤ s ∧ coefficientWeight2 m = m * s := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨1, 1, by omega, ?_, le_rfl, ?_⟩
    · rw [coefficient_weight_one, weight_lcm_one]
    · rw [coefficient_weight_one]
  · obtain ⟨t, ht⟩ := dvd_weight_lcm m m (by omega) le_rfl
    have htPos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at ht
        have hpos := weight_lcm_pos m
        omega
      · exact h0
    refine ⟨m - 1, (m - 1) * t, le_rfl, coefficient_weight_of_two_le h, ?_, ?_⟩
    · have : 0 < (m - 1) * t := Nat.mul_pos (by omega) htPos
      omega
    · rw [coefficient_weight_of_two_le h, ht]
      ring

private theorem smooth_stages_of_normal_crossings (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : BlowupSequenceData X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hNormalCrossings2 : ∀ i, i < d.length → CenterHasNormalCrossings (d.proj i ≫ p) (d.center i) (d.boundaryList2 E i)) :
    ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      have := hiso
      rw [BlowupSequenceData.proj_zero3]
      infer_instance
  | succ j ih =>
      intro hj
      have := ih (Nat.le_of_succ_le hj)
      have hb := smooth_blowup_of_normal_crossings (hNormalCrossings2 j hj) (d.stepSpec j hj)
      rw [BlowupSequenceData.proj_succ, Category.assoc]
      exact hb

private theorem finite_type_stages_of_normal_crossings (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (E : List X.IdealSheafData) (d : BlowupSequenceData X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hNormalCrossings2 : ∀ i, i < d.length → CenterHasNormalCrossings (d.proj i ≫ p) (d.center i) (d.boundaryList2 E i)) :
    ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p) := by
  intro i hi
  have := smooth_stages_of_normal_crossings k p E d hiso hNormalCrossings2 i hi
  infer_instance

private theorem intermediate_bounds_transform (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (π : P₁ ⟶ P)
    (p₁ : P₁ ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E)
    (hπ : isBlowup π Z) (m s : ℕ) (A B : P.IdealSheafData) (A' B' : P₁.IdealSheafData)
    (hA : A ≤ Z ^ m)
    (hA' : exceptionalIdeal π Z ^ m * A' = A.comap π)
    (hB' : exceptionalIdeal π Z ^ (m * s) * B' = B.comap π)
    (h1 : A ^ s ≤ B) (h2 : B ≤ weightedDerivativeIdeal k p A m (m * s)) :
    A' ^ s ≤ B' ∧ B' ≤ weightedDerivativeIdeal k p₁ A' m (m * s) := by
  have : IsLocallyNoetherian P₁ := LocallyOfFiniteType.isLocallyNoetherian p₁
  have : LocallyOfFiniteType (π ≫ p) := by
    rw [← hp₁]
    infer_instance
  have hF : isEffectiveCartierIdeal (exceptionalIdeal π Z) := exceptionalIdeal_isLocallyPrincipal hπ
  constructor
  · refine hF.le_of_pow_mul_le (m * s) ?_
    have hPowLe : (A.comap π) ^ s ≤ B.comap π := by
      rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono π h1
    calc exceptionalIdeal π Z ^ (m * s) * A' ^ s
        = (exceptionalIdeal π Z ^ m * A') ^ s := by rw [mul_pow, ← pow_mul]
      _ = (A.comap π) ^ s := by rw [hA']
      _ ≤ B.comap π := hPowLe
      _ = exceptionalIdeal π Z ^ (m * s) * B' := hB'.symm
  · refine hF.le_of_pow_mul_le (m * s) ?_
    have hct : A' = exceptionalPowerQuotient π Z A m hπ hA :=
      eq_exceptional_power_quotient π Z A m hπ hA A' hA'
    calc exceptionalIdeal π Z ^ (m * s) * B' = B.comap π := hB'
      _ ≤ (weightedDerivativeIdeal k p A m (m * s)).comap π := Scheme.IdealSheafData.comap_mono π h2
      _ ≤ exceptionalIdeal π Z ^ (m * s) *
            weightedDerivativeIdeal k p₁ (exceptionalPowerQuotient π Z A m hπ hA) m (m * s) :=
          weighted_deriv_ideal_comap_le_blowup k p π p₁ hp₁ Z E hDataZ hπ A m hA (m * s)
      _ = exceptionalIdeal π Z ^ (m * s) * weightedDerivativeIdeal k p₁ A' m (m * s) := by rw [hct]

private theorem intermediate_sequence_factorizations (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I J : X.IdealSheafData) (m s : ℕ)
    (hs : 1 ≤ s) (h1 : I ^ s ≤ J) (h2 : J ≤ weightedDerivativeIdeal k p I m (m * s))
    (E : List X.IdealSheafData) (d : BlowupSequenceData X)
    (hiso : AlgebraicGeometry.Smooth d.isoZero.hom)
    (hft : ∀ i, i ≤ d.length → LocallyOfFiniteType (d.proj i ≫ p))
    (hNormalCrossings2 : ∀ i, i < d.length → CenterHasNormalCrossings (d.proj i ≫ p) (d.center i) (d.boundaryList2 E i))
    (hSplit23 : ∀ i, i < d.length →
      orderLocus (d.controlledIdeal J (m * s) i) (m * s) = orderLocus (d.controlledIdeal I m i) m →
      ((d.center i).support : Set ↥(d.obj i)) ⊆ orderLocus (d.controlledIdeal I m i) m) :
    (∀ i, i ≤ d.length →
        orderLocus (d.controlledIdeal J (m * s) i) (m * s) = orderLocus (d.controlledIdeal I m i) m) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        exceptionalIdeal (d.map i) (d.center i) ^ m * B = (d.controlledIdeal I m i).comap (d.map i)) ∧
    (∀ i, i < d.length → ∃ B : (d.obj (i + 1)).IdealSheafData,
        exceptionalIdeal (d.map i) (d.center i) ^ (m * s) * B =
          (d.controlledIdeal J (m * s) i).comap (d.map i)) := by
  have hSmoothAll : ∀ i, i ≤ d.length → AlgebraicGeometry.Smooth (d.proj i ≫ p) :=
    smooth_stages_of_normal_crossings k p E d hiso hNormalCrossings2
  have key : ∀ i, i ≤ d.length →
      (d.controlledIdeal I m i) ^ s ≤ d.controlledIdeal J (m * s) i ∧
      ∀ [_hq : LocallyOfFiniteType (d.proj i ≫ p)],
        d.controlledIdeal J (m * s) i ≤
          weightedDerivativeIdeal k (d.proj i ≫ p) (d.controlledIdeal I m i) m (m * s) := by
    intro i
    induction i with
    | zero =>
        intro _
        constructor
        · simp only [BlowupSequenceData.controlledIdeal_zero]
          rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
          exact Scheme.IdealSheafData.comap_mono _ h1
        · intro hPrev2
          have := hPrev2
          have := hiso
          simp only [BlowupSequenceData.controlledIdeal_zero]
          have heq : (weightedDerivativeIdeal k p I m (m * s)).comap d.isoZero.hom
              = weightedDerivativeIdeal k (d.proj 0 ≫ p) (I.comap d.isoZero.hom) m (m * s) :=
            weighted_deriv_ideal_comap_smooth k p d.isoZero.hom (d.proj 0 ≫ p) rfl I m (m * s)
          rw [← heq]
          exact Scheme.IdealSheafData.comap_mono _ h2
    | succ j ih =>
        intro hj
        have hj' : j < d.length := hj
        have hjLe : j ≤ d.length := Nat.le_of_succ_le hj
        obtain ⟨ih1, ih2⟩ := ih hjLe
        have := hSmoothAll j hjLe
        have := hft j hjLe
        have := hft (j + 1) hj
        have hIteratedLocus : orderLocus (d.controlledIdeal J (m * s) j) (m * s)
            = orderLocus (d.controlledIdeal I m j) m :=
          orderLocus_eq_of_intermediate k (d.proj j ≫ p) _ _ m hs ih1 ih2
        have hPrev := hSplit23 j hj' hIteratedLocus
        have hCtrlLe : d.controlledIdeal I m j ≤ d.center j ^ m :=
          le_center_pow_of_order_locus (d.proj j ≫ p) (d.center j) _ (d.boundaryList2 E j) (hNormalCrossings2 j hj') m hPrev
        have hCtrlLeMul : d.controlledIdeal J (m * s) j ≤ d.center j ^ (m * s) := by
          refine le_center_pow_of_order_locus (d.proj j ≫ p) (d.center j) _ (d.boundaryList2 E j)
            (hNormalCrossings2 j hj') (m * s) ?_
          rw [hIteratedLocus]
          exact hPrev
        have : IsLocallyNoetherian (d.obj (j + 1)) :=
          LocallyOfFiniteType.isLocallyNoetherian (d.proj (j + 1) ≫ p)
        obtain ⟨A1, hA1, -⟩ := blowup_exists_unique_pow_quotient (d.map j) (d.center j)
          (d.controlledIdeal I m j) m (d.stepSpec j hj') hCtrlLe
        obtain ⟨hBase2, hB1, -⟩ := blowup_exists_unique_pow_quotient (d.map j) (d.center j)
          (d.controlledIdeal J (m * s) j) (m * s) (d.stepSpec j hj') hCtrlLeMul
        have hExcProd : exceptionalIdeal (d.map j) (d.center j) ^ m * d.controlledIdeal I m (j + 1)
            = (d.controlledIdeal I m j).comap (d.map j) :=
          d.exceptional_pow_mul_controlledIdeal_succ I m j ⟨A1, hA1⟩
        have hExcProdMul : exceptionalIdeal (d.map j) (d.center j) ^ (m * s) *
              d.controlledIdeal J (m * s) (j + 1)
            = (d.controlledIdeal J (m * s) j).comap (d.map j) :=
          d.exceptional_pow_mul_controlledIdeal_succ J (m * s) j ⟨hBase2, hB1⟩
        have hp1 : d.proj (j + 1) ≫ p = d.map j ≫ (d.proj j ≫ p) := by
          rw [BlowupSequenceData.proj_succ, Category.assoc]
        obtain ⟨r1, r2⟩ := intermediate_bounds_transform k (d.proj j ≫ p) (d.map j)
          (d.proj (j + 1) ≫ p) hp1
          (d.center j) (d.boundaryList2 E j) (hNormalCrossings2 j hj') (d.stepSpec j hj') m s
          (d.controlledIdeal I m j) (d.controlledIdeal J (m * s) j) (d.controlledIdeal I m (j + 1))
          (d.controlledIdeal J (m * s) (j + 1)) hCtrlLe hExcProd hExcProdMul ih1 ih2
        refine ⟨r1, ?_⟩
        intro _
        exact r2
  have hcos : ∀ i, i ≤ d.length →
      orderLocus (d.controlledIdeal J (m * s) i) (m * s) = orderLocus (d.controlledIdeal I m i) m := by
    intro i hi
    have := hSmoothAll i hi
    have := hft i hi
    exact orderLocus_eq_of_intermediate k (d.proj i ≫ p) _ _ m hs
      (key i hi).1 (key i hi).2
  have hCtrlAll : ∀ i, i < d.length →
      (d.controlledIdeal I m i ≤ d.center i ^ m) ∧
        (d.controlledIdeal J (m * s) i ≤ d.center i ^ (m * s)) := by
    intro i hi
    have := hSmoothAll i (Nat.le_of_succ_le hi)
    have hValAt := hSplit23 i hi (hcos i (Nat.le_of_succ_le hi))
    constructor
    · exact le_center_pow_of_order_locus (d.proj i ≫ p) (d.center i) _ (d.boundaryList2 E i) (hNormalCrossings2 i hi) m hValAt
    · refine le_center_pow_of_order_locus (d.proj i ≫ p) (d.center i) _ (d.boundaryList2 E i)
        (hNormalCrossings2 i hi) (m * s) ?_
      rw [hcos i (Nat.le_of_succ_le hi)]
      exact hValAt
  refine ⟨hcos, ?_, ?_⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := blowup_exists_unique_pow_quotient (d.map i) (d.center i)
      (d.controlledIdeal I m i) m (d.stepSpec i hi) (hCtrlAll i hi).1
    exact ⟨B, hB⟩
  · intro i hi
    have := hft (i + 1) hi
    have : IsLocallyNoetherian (d.obj (i + 1)) :=
      LocallyOfFiniteType.isLocallyNoetherian (d.proj (i + 1) ≫ p)
    obtain ⟨B, hB, -⟩ := blowup_exists_unique_pow_quotient (d.map i) (d.center i)
      (d.controlledIdeal J (m * s) i) (m * s) (d.stepSpec i hi) (hCtrlAll i hi).2
    exact ⟨B, hB⟩

theorem intermediate_ideal_sequence_equiv : IntermediateIdealSequenceEquivalence.{u} := by
  intro k hKPos11 hKLe23 hKNe2 X p hp1 hp2 I m _hm hIdeal7 s hs J h1 h2 E d
  have hiso : AlgebraicGeometry.Smooth d.isoZero.hom := inferInstance
  constructor
  · constructor
    · intro hI
      have hft := finite_type_stages_of_normal_crossings k p E d hiso hI.component_union_has_normal_crossings
      obtain ⟨hc, -, hFinal⟩ := intermediate_sequence_factorizations k p I J m s hs h1 h2 E d
        hiso hft hI.component_union_has_normal_crossings (fun i hi _ => hI.stepValid i hi)
      exact { factorization2 := hFinal
              stepValid := fun i hi => by
                rw [hc i (Nat.le_of_succ_le hi)]
                exact hI.stepValid i hi
              smooth_component_union_center := hI.smooth_component_union_center
              component_union_has_normal_crossings := hI.component_union_has_normal_crossings }
    · intro hIso
      have hft := finite_type_stages_of_normal_crossings k p E d hiso hIso.component_union_has_normal_crossings
      obtain ⟨hc, hComparison26, -⟩ := intermediate_sequence_factorizations k p I J m s hs h1 h2 E d
        hiso hft hIso.component_union_has_normal_crossings
        (fun i hi heq => by
          rw [← heq]
          exact hIso.stepValid i hi)
      exact { factorization2 := hComparison26
              stepValid := fun i hi => by
                rw [← hc i (Nat.le_of_succ_le hi)]
                exact hIso.stepValid i hi
              smooth_component_union_center := hIso.smooth_component_union_center
              component_union_has_normal_crossings := hIso.component_union_has_normal_crossings }
  · intro hI i hi
    have hft := finite_type_stages_of_normal_crossings k p E d hiso hI.component_union_has_normal_crossings
    obtain ⟨hc, -, -⟩ := intermediate_sequence_factorizations k p I J m s hs h1 h2 E d
      hiso hft hI.component_union_has_normal_crossings (fun i hi _ => hI.stepValid i hi)
    exact hc i hi

theorem coefficient_ideal_properties : CoefficientIdealProperties.{u} := by
  intro k hKPos11 hKLe23 hKNe2 X p hp1 hp2 I m hm hmax E d
  obtain ⟨r, s, hr, hsPos, hs, hms⟩ := coefficientWeight_factorizations hm
  have hCoeffEq : coefficientIdeal k p I m = weightedDerivativeIdeal k p I m (m * s) := by rw [coefficient_ideal_def, hms]
  have h1 : I ^ s ≤ coefficientIdeal k p I m := by
    rw [hCoeffEq]
    exact pow_le_weightedDerivativeIdeal k p I hm s
  have h2 : coefficientIdeal k p I m ≤ weightedDerivativeIdeal k p I m (m * s) := le_of_eq hCoeffEq
  have hMain := intermediate_ideal_sequence_equiv.{u} k X p I m hm hmax s hs
    (coefficientIdeal k p I m) h1 h2 E d
  rw [← hms] at hMain
  have he1 : 1 ≤ coefficientWeight2 m := by
    rw [hms]
    exact Nat.mul_pos hm hs
  refine ⟨hMain.1, hMain.2, ?_, ?_⟩
  · have h5 := weighted_ideal_derivative_absorption.{u} k X p I m hm hmax
      (coefficientWeight2 m) he1
    rw [coefficient_ideal_def]
    exact h5
  · have hBase := weighted_ideal_derivative_power_bound.{u} k X p I m hm hmax r hr
    rw [← hsPos] at hBase
    rw [coefficient_ideal_def]
    exact hBase

theorem weighted_derivative_ideal_theory (h1 : WeightedIdealDecreasing.{u}) (h2 : WeightedIdealMultiplicative.{u}) :
    WeightedDerivativeIdealTheory.{u} where
  coefficient_ideal_properties := coefficient_ideal_properties.{u}
  weighted_derivative_succ_le := h1
  weighted_derivative_mul_le := h2
  weighted_ideal_derivative_step := weighted_ideal_derivative_step.{u}
  weighted_ideal_top_derivative := weighted_ideal_top_derivative.{u}
  weighted_ideal_derivative_absorption :=
    weighted_ideal_derivative_absorption.{u}
  weighted_ideal_lcm_product_equality := weighted_ideal_lcm_product_equality.{u}
  weighted_ideal_lcm_power_equality := weighted_ideal_lcm_power_equality.{u}
  weighted_ideal_derivative_power_bound := weighted_ideal_derivative_power_bound.{u}
  weighted_ideal_order_properties := weighted_ideal_order_properties.{u}
  intermediate_ideal_sequence_equiv := intermediate_ideal_sequence_equiv.{u}

end SchemeGeometry
