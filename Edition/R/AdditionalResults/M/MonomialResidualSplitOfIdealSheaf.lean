/- Reading edition
Builds the monomial part of an ideal sheaf as a product of powers of vanishing ideals of
boundary components weighted by generic orders, proves it is locally principal, and splits
the ideal into monomial times residual factors.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSupportComponentsAndGenericOrders
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineOpenNeighborhoods
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem cancel_pow_of_cancel {R : Type*} [CommRing R] (g h : R)
    (hcan : ∀ (n : ℕ) (z : R), h * z ∈ Ideal.span ({g ^ n} : Set R) →
      z ∈ Ideal.span ({g ^ n} : Set R)) (n m : ℕ) :
    ∀ z : R, h ^ m * z ∈ Ideal.span ({g ^ n} : Set R) → z ∈ Ideal.span ({g ^ n} : Set R) := by
  induction m with
  | zero =>
      intro z hz
      simpa using hz
  | succ m ih =>
      intro z hz
      refine ih z (hcan n (h ^ m * z) ?_)
      have hmul : h * (h ^ m * z) = h ^ (m + 1) * z := by ring
      rw [hmul]
      exact hz

private theorem mem_span_prod_of_mem_each_aux {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → R) (a : ι → ℕ) :
    ∀ (L : List ι), L.Nodup →
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
        f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R)) →
      ∀ x : R, (∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) →
        x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) := by
  intro L
  induction L with
  | nil =>
      intro _ _ x _
      rw [List.map_nil, List.prod_nil]
      exact Ideal.mem_span_singleton.mpr (one_dvd x)
  | cons i L ih =>
      intro hL hBoxEq x hx
      have hiNotMem : i ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hx i (List.mem_cons.mpr (Or.inl rfl)))
      have hy' : ∀ j ∈ L, y ∈ Ideal.span ({f j ^ a j} : Set R) := by
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          exact hiNotMem hj
        have hxj : x ∈ Ideal.span ({f j ^ a j} : Set R) :=
          hx j (List.mem_cons.mpr (Or.inr hj))
        rw [hy] at hxj
        exact cancel_pow_of_cancel (f j) (f i)
          (hBoxEq j (List.mem_cons.mpr (Or.inr hj)) i (List.mem_cons.mpr (Or.inl rfl)) hji)
          (a j) (a i) y hxj
      have hyMem3 := ih hL'
        (fun p hp q hq hpq => hBoxEq p (List.mem_cons.mpr (Or.inr hp)) q
          (List.mem_cons.mpr (Or.inr hq)) hpq) y hy'
      have hdvd : (L.map (fun i => f i ^ a i)).prod ∣ y := Ideal.mem_span_singleton.mp hyMem3
      have hProdDvd : f i ^ a i * (L.map (fun i => f i ^ a i)).prod ∣ x := by
        rw [hy]
        exact mul_dvd_mul_left _ hdvd
      simp only [List.map_cons, List.prod_cons]
      exact Ideal.mem_span_singleton.mpr hProdDvd

theorem mem_span_prod_pow_of_cancel {R : Type*} [CommRing R] {ι : Type*} (f : ι → R)
    (a : ι → ℕ) (L : List ι) (hL : L.Nodup)
    (hBoxEq : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
      f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R))
    (x : R) (hx : ∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) :
    x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) :=
  mem_span_prod_of_mem_each_aux f a L hL hBoxEq x hx

variable {X : Scheme.{u}}

theorem stalkIdeal_one (x : X) : stalkIdeal (1 : X.IdealSheafData) x = ⊤ := by
  have h := stalk_ideal_mul (1 : X.IdealSheafData) (⊤ : X.IdealSheafData) x
  rw [one_mul, stalk_ideal_top] at h
  refine le_antisymm le_top ?_
  rw [h]
  exact Ideal.mul_le.mpr (fun r hr s _ => Ideal.mul_mem_right s _ hr)

theorem stalkIdeal_list_prod (L : List X.IdealSheafData) (x : X) :
    stalkIdeal L.prod x = (L.map (fun I => stalkIdeal I x)).prod := by
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil, stalkIdeal_one x, Ideal.one_eq_top]
  | cons J L ih =>
      rw [List.prod_cons, stalk_ideal_mul, ih, List.map_cons, List.prod_cons]

variable {k : Type u} [Field k]

@[reducible]
def IsLocallyCoordinateDivisor (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
    restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j}

theorem isLocallyCoordinateDivisor_of_snc (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    IsLocallyCoordinateDivisor p D := by
  obtain ⟨i, hi, hGetEq3⟩ := List.getElem_of_mem hD
  obtain ⟨-, hpos⟩ := (simple_normal_crossings_iff p E).mp hE
  intro x
  obtain ⟨U, hxU, m, c, a, -, hnone, hsome⟩ := HasNormalCrossingsAt.exists_adapted_coordinates (hpos x)
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none =>
      left
      have h := hnone i hi hai
      rwa [hGetEq3] at h
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h := hsome i hi t hai
      rwa [hGetEq3] at h

def genericOrder2 (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) : ℕ :=
  (orderAt I hC.genericPoint).toNat

theorem genericOrder_def (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) :
    genericOrder2 I hC = (orderAt I hC.genericPoint).toNat := rfl

theorem genericOrder_cast_eq [IsLocallyNoetherian X] {D I : X.IdealSheafData} {C : Set X}
    (hC : IsSupportComponent D C) (hI : SupportContainsNoComponent I) :
    (genericOrder2 I hC.isIrreducible : ℕ∞) = orderAt I hC.isIrreducible.genericPoint := by
  have h : orderAt I hC.isIrreducible.genericPoint ≠ ⊤ :=
    hC.orderAt_genericPoint_ne_top I hI
  rw [genericOrder_def, ENat.natCast_toNat h]

def componentPowerIdeal (I D : X.IdealSheafData) (C : Set X) : X.IdealSheafData :=
  letI : Decidable (IsSupportComponent D C) := Classical.propDecidable _
  if h : IsSupportComponent D C then
    Scheme.IdealSheafData.vanishingIdeal (⟨C, h.is_closed2⟩ : TopologicalSpace.Closeds ↥X) ^
      genericOrder2 I h.isIrreducible
  else ⊤

theorem componentPowerIdeal_of_not_component (I D : X.IdealSheafData) {C : Set X}
    (h : ¬ IsSupportComponent D C) : componentPowerIdeal I D C = ⊤ :=
  @dif_neg (IsSupportComponent D C) (Classical.propDecidable (IsSupportComponent D C)) h
    X.IdealSheafData _ _

theorem componentPowerIdeal_of_component (I D : X.IdealSheafData) {C : Set X}
    (h : IsSupportComponent D C) :
    componentPowerIdeal I D C =
      Scheme.IdealSheafData.vanishingIdeal (⟨C, h.is_closed2⟩ : TopologicalSpace.Closeds ↥X) ^
        genericOrder2 I h.isIrreducible := by
  unfold componentPowerIdeal
  exact dif_pos h

theorem stalk_componentPowerIdeal_of_not_mem (I D : X.IdealSheafData) (C : Set X) {x : X}
    (hx : x ∉ C) : stalkIdeal (componentPowerIdeal I D C) x = ⊤ := by
  by_cases hC : IsSupportComponent D C
  · have htop : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.is_closed2⟩ : TopologicalSpace.Closeds ↥X)) x = ⊤ := by
      by_contra h
      have hmem : x ∈ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed2⟩ : TopologicalSpace.Closeds ↥X)).support : Set ↥X) :=
        (mem_support_iff_stalk_ne_top _ x).mpr h
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
      exact hx hmem
    rw [componentPowerIdeal_of_component I D hC, stalk_ideal_pow, htop, ← Ideal.one_eq_top,
      one_pow]
  · rw [componentPowerIdeal_of_not_component I D hC, stalk_ideal_top]

theorem stalk_componentPowerIdeal_of_mem [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : IsLocallyCoordinateDivisor p D) {C : Set X} (hC : IsSupportComponent D C) {x : X}
    (hx : x ∈ C) :
    stalkIdeal (componentPowerIdeal I D C) x =
      stalkIdeal D x ^ genericOrder2 I hC.isIrreducible := by
  rw [componentPowerIdeal_of_component I D hC, stalk_ideal_pow,
    hC.vanishingIdeal_stalk_eq p hD x hx]

def componentFinset [TopologicalSpace.NoetherianSpace ↥X] (D : X.IdealSheafData) :
    Finset (Set X) :=
  (finite_supportComponents D).toFinset

def divisorMonomialPart [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    X.IdealSheafData :=
  (componentFinset D).inf (fun C => componentPowerIdeal I D C)

theorem divisorMonomialPart_def [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    divisorMonomialPart I D = (componentFinset D).inf (fun C => componentPowerIdeal I D C) := rfl

private theorem mul_le_left3 (a b : X.IdealSheafData) : a * b ≤ a := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [stalk_ideal_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

private theorem mul_le_right3 (a b : X.IdealSheafData) : a * b ≤ b := by
  rw [ideal_sheaf_le_iff_stalk_le]
  intro x
  rw [stalk_ideal_mul]
  exact Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs

private theorem stalk_inf_eq_top (a b : X.IdealSheafData) (x : X)
    (ha : stalkIdeal a x = ⊤) (hb : stalkIdeal b x = ⊤) :
    stalkIdeal (a ⊓ b) x = ⊤ := by
  refine le_antisymm le_top ?_
  have hmono := stalk_ideal_mono
    (le_inf (mul_le_left3 a b) (mul_le_right3 a b)) x
  rw [stalk_ideal_mul, ha, hb] at hmono
  have htop : (⊤ : Ideal (X.presheaf.stalk x)) * ⊤ = ⊤ := by
    rw [← Ideal.one_eq_top, one_mul]
  rwa [htop] at hmono

private theorem stalk_finsetInf_eq_top {β : Type u} (f : β → X.IdealSheafData) (x : X)
    (s : Finset β) : (∀ b ∈ s, stalkIdeal (f b) x = ⊤) → stalkIdeal (s.inf f) x = ⊤ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.inf_empty]
    exact stalk_ideal_top x
  · intro a t ha ih hs
    rw [Finset.inf_insert]
    exact stalk_inf_eq_top _ _ x (hs a (Finset.mem_insert_self a t))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

theorem stalk_divisorMonomialPart_of_not_mem [TopologicalSpace.NoetherianSpace ↥X]
    (I D : X.IdealSheafData) {x : X} (hx : x ∉ (D.support : Set X)) :
    stalkIdeal (divisorMonomialPart I D) x = ⊤ := by
  rw [divisorMonomialPart_def]
  refine stalk_finsetInf_eq_top (fun C => componentPowerIdeal I D C) x
    (componentFinset D) ?_
  intro C hC
  have hCompMem : IsSupportComponent D C :=
    (Set.Finite.mem_toFinset (finite_supportComponents D)).mp hC
  exact stalk_componentPowerIdeal_of_not_mem I D C (fun hxC => hx (hCompMem.subsetSupport hxC))

private theorem list_prod_le_of_mem :
    ∀ (L : List X.IdealSheafData) (a : X.IdealSheafData), a ∈ L → L.prod ≤ a := by
  intro L
  induction L with
  | nil =>
      intro a ha
      simp at ha
  | cons b L ih =>
      intro a ha
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · rw [h]
        exact mul_le_left3 _ _
      · exact le_trans (mul_le_right3 _ _) (ih a h)

private theorem list_map_prod_eq_one {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) (L : List α) (h : ∀ b ∈ L, g b = 1) : (L.map g).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

private theorem list_map_prod_eq_single {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) : ∀ (L : List α) (a : α), L.Nodup → a ∈ L →
      (∀ b ∈ L, b ≠ a → g b = 1) → (L.map g).prod = g a := by
  intro L
  induction L with
  | nil =>
      intro a _ ha _
      simp at ha
  | cons b L ih =>
      intro a hnd ha hShift26
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · have hL : (L.map g).prod = 1 := by
          refine list_map_prod_eq_one g L ?_
          intro c hc
          refine hShift26 c (List.mem_cons.mpr (Or.inr hc)) ?_
          intro hca
          exact absurd (show b ∈ L by rw [← h, ← hca]; exact hc) (List.nodup_cons.mp hnd).1
        rw [hL, mul_one, h]
      · have hb : g b = 1 := by
          refine hShift26 b (List.mem_cons.mpr (Or.inl rfl)) ?_
          intro hba
          exact absurd (show b ∈ L by rw [hba]; exact h) (List.nodup_cons.mp hnd).1
        rw [hb, one_mul]
        exact ih a (List.nodup_cons.mp hnd).2 h
          (fun c hc => hShift26 c (List.mem_cons.mpr (Or.inr hc)))

theorem stalk_divisorMonomialPart_of_mem [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : IsLocallyCoordinateDivisor p D) {C : Set X} (hC : IsSupportComponent D C) {x : X}
    (hx : x ∈ C) :
    stalkIdeal (divisorMonomialPart I D) x = stalkIdeal D x ^ genericOrder2 I hC.isIrreducible := by
  classical
  have hComponentIff : ∀ C' : Set X, C' ∈ componentFinset D ↔ IsSupportComponent D C' := by
    intro C'
    simp only [componentFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hCS : C ∈ componentFinset D := (hComponentIff C).mpr hC
  have hStalkEq : stalkIdeal (componentPowerIdeal I D C) x
      = stalkIdeal D x ^ genericOrder2 I hC.isIrreducible :=
    stalk_componentPowerIdeal_of_mem p I hD hC hx
  refine le_antisymm ?_ ?_
  · have h1 : divisorMonomialPart I D ≤ componentPowerIdeal I D C := by
      rw [divisorMonomialPart_def]
      exact Finset.inf_le hCS
    have h2 := stalk_ideal_mono h1 x
    rwa [hStalkEq] at h2
  · have hle : ((componentFinset D).toList.map (fun C' => componentPowerIdeal I D C')).prod
        ≤ divisorMonomialPart I D := by
      rw [divisorMonomialPart_def]
      refine Finset.le_inf ?_
      intro C' hC'
      exact list_prod_le_of_mem _ (componentPowerIdeal I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    have hStalkEq3 : stalkIdeal
        ((componentFinset D).toList.map (fun C' => componentPowerIdeal I D C')).prod x
        = stalkIdeal (componentPowerIdeal I D C) x := by
      rw [stalkIdeal_list_prod, List.map_map]
      refine list_map_prod_eq_single (fun C' => stalkIdeal (componentPowerIdeal I D C') x)
        ((componentFinset D).toList) C (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hCS) ?_
      intro C' hC' hNonzero
      show stalkIdeal (componentPowerIdeal I D C') x = 1
      have hSupportComp : IsSupportComponent D C' := (hComponentIff C').mp (Finset.mem_toList.mp hC')
      have hdisj : Disjoint C C' := hC.disjoint_of_ne_of_locally_coordinate hSupportComp p hD (Ne.symm hNonzero)
      have hxNotMemC : x ∉ C' := Set.disjoint_left.mp hdisj hx
      rw [stalk_componentPowerIdeal_of_not_mem I D C' hxNotMemC, Ideal.one_eq_top]
    have h3 := stalk_ideal_mono hle x
    rw [hStalkEq3, hStalkEq] at h3
    exact h3

def monomialPart [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) : X.IdealSheafData :=
  (E.map (fun D => divisorMonomialPart I D)).prod

theorem monomialPart_def [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) :
    monomialPart E I = (E.map (fun D => divisorMonomialPart I D)).prod := rfl

theorem stalk_monomialPart [TopologicalSpace.NoetherianSpace ↥X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (x : X) :
    stalkIdeal (monomialPart E I) x =
      (E.map (fun D => stalkIdeal (divisorMonomialPart I D) x)).prod := by
  have h : monomialPart E I = (E.map (fun D => divisorMonomialPart I D)).prod := rfl
  rw [h, stalkIdeal_list_prod, List.map_map]
  rfl

private theorem ideal_mul_apply (I J : X.IdealSheafData) (W : X.affineOpens) :
    (I * J).ideal W = I.ideal W * J.ideal W := rfl

private theorem ideal_top_apply (W : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal W = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (by simp)

private theorem ideal_one_apply (W : X.affineOpens) :
    (1 : X.IdealSheafData).ideal W = 1 := by
  rw [Ideal.one_eq_top]
  exact ideal_top_apply W

private theorem ideal_pow_apply (J : X.IdealSheafData) (n : ℕ)
    (W : X.affineOpens) : (J ^ n).ideal W = J.ideal W ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ideal_one_apply W
  | succ n ih => rw [pow_succ, pow_succ, ideal_mul_apply, ih]

private theorem ideal_list_prod_apply (L : List X.IdealSheafData) (W : X.affineOpens) :
    L.prod.ideal W = (L.map (fun J => J.ideal W)).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact ideal_one_apply W
  | cons J L ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ideal_mul_apply, ih]

private theorem vanishingIdeal_eq_top_of_disjoint (C : Set X) (hClosed31 : IsClosed C) (W : X.affineOpens)
    (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, hClosed31⟩ : TopologicalSpace.Closeds ↥X)).ideal W = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have hqMemC : (W.2.fromSpec).base q ∈ C := hq
  have hqMemW : (W.2.fromSpec).base q ∈ ((W : X.Opens) : Set ↥X) := by
    rw [← AlgebraicGeometry.IsAffineOpen.range_fromSpec W.2]
    exact Set.mem_range_self q
  have hmem : (W.2.fromSpec).base q ∈ (W : X.Opens) := hqMemW
  exact absurd hqMemC (h _ hmem)

private theorem componentPowerIdeal_eq_top_of_disjoint (I D : X.IdealSheafData) (C : Set X)
    (W : X.affineOpens) (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (componentPowerIdeal I D C).ideal W = ⊤ := by
  by_cases hC : IsSupportComponent D C
  · rw [componentPowerIdeal_of_component I D hC, ideal_pow_apply,
      vanishingIdeal_eq_top_of_disjoint C hC.is_closed2 W h, ← Ideal.one_eq_top, one_pow]
  · rw [componentPowerIdeal_of_not_component I D hC]
    exact ideal_top_apply W

private theorem divisorMonomialPart_locally_principal [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : IsLocallyCoordinateDivisor p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
        (divisorMonomialPart I D).ideal W = Ideal.span {g} := by
  classical
  have hComponentIff : ∀ C' : Set X, C' ∈ componentFinset D ↔ IsSupportComponent D C' := by
    intro C'
    simp only [componentFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hProdUpper : ∀ W : X.affineOpens,
      (((componentFinset D).toList.map (fun C => componentPowerIdeal I D C)).prod).ideal W
        ≤ (divisorMonomialPart I D).ideal W := by
    intro W
    have hle : ((componentFinset D).toList.map (fun C => componentPowerIdeal I D C)).prod
        ≤ divisorMonomialPart I D := by
      rw [divisorMonomialPart_def]
      refine Finset.le_inf ?_
      intro C' hC'
      exact list_prod_le_of_mem _ (componentPowerIdeal I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ componentFinset D, x ∈ C
  · obtain ⟨C₀, hC0Mem, hxC0⟩ := hx
    have hC₀ : IsSupportComponent D C₀ := (hComponentIff C₀).mp hC0Mem
    obtain ⟨V, hV, hxV, n, c, j, hRestrictV, hLocSubset, -, hIdealPow, -⟩ :=
      hC₀.exists_isolating_coordinate_chart p hD x hxC0
    refine ⟨V, hxV, ?_⟩
    intro W hWV
    refine ⟨(c.restrict2 hWV).coord2 j ^ genericOrder2 I hC₀.isIrreducible,
      pow_mem (coord_mem_non_zero_divisors W.2 (c.restrict2 hWV) j) _, ?_⟩
    have hres : restrictIdeal2 D (W : X.Opens) = (c.restrict2 hWV).coordinateIdeal {j} :=
      restrict_coordinate_ideal_of_le hWV c D {j} hRestrictV
    have hIdealEq17 : D.ideal W = Ideal.span {(c.restrict2 hWV).coord2 j} := by
      have h1 := EtaleCoordinateChart.ideal_eq_span_coords (c.restrict2 hWV) W.2 D {j} hres
      simpa using h1
    have hIdealSpan : (componentPowerIdeal I D C₀).ideal W
        = Ideal.span {(c.restrict2 hWV).coord2 j ^ genericOrder2 I hC₀.isIrreducible} := by
      rw [componentPowerIdeal_of_component I D hC₀, ideal_pow_apply,
        hIdealPow W hWV, hIdealEq17, Ideal.span_singleton_pow]
    have hOtherTop : ∀ C : Set X, C ∈ (componentFinset D).toList → C ≠ C₀ →
        (componentPowerIdeal I D C).ideal W = ⊤ := by
      intro C hCompMem hNonzero
      have hIsComponent : IsSupportComponent D C := (hComponentIff C).mp (Finset.mem_toList.mp hCompMem)
      refine componentPowerIdeal_eq_top_of_disjoint I D C W ?_
      intro y hy hYMem
      have hyV : y ∈ V := hWV hy
      have hySupport3 : y ∈ (D.support : Set X) := hIsComponent.subsetSupport hYMem
      have hyC0 : y ∈ C₀ := hLocSubset y hyV hySupport3
      have hdisj : Disjoint C C₀ := hIsComponent.disjoint_of_ne_of_locally_coordinate hC₀ p hD hNonzero
      exact (Set.disjoint_left.mp hdisj hYMem) hyC0
    have hProdEq9 : (((componentFinset D).toList.map
        (fun C => componentPowerIdeal I D C)).prod).ideal W = (componentPowerIdeal I D C₀).ideal W := by
      rw [ideal_list_prod_apply, List.map_map]
      refine list_map_prod_eq_single (fun C => (componentPowerIdeal I D C).ideal W)
        ((componentFinset D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hC0Mem) ?_
      intro C' hC' hNonzero
      show (componentPowerIdeal I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact hOtherTop C' hC' hNonzero
    refine le_antisymm ?_ ?_
    · rw [← hIdealSpan]
      have hle : divisorMonomialPart I D ≤ componentPowerIdeal I D C₀ := by
        rw [divisorMonomialPart_def]
        exact Finset.inf_le hC0Mem
      exact hle W
    · rw [← hIdealSpan, ← hProdEq9]
      exact hProdUpper W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (componentFinset D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (componentFinset D).finite_toSet ?_
      intro C hC
      exact ((hComponentIff C).mp (Finset.mem_coe.mp hC)).is_closed2
    refine ⟨⟨(⋃ C ∈ (componentFinset D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W hDeltaW2
      refine ⟨1, one_mem _, ?_⟩
      rw [Ideal.span_singleton_one]
      have hAllTop : ∀ C ∈ (componentFinset D).toList,
          (componentPowerIdeal I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine componentPowerIdeal_eq_top_of_disjoint I D C W ?_
        intro y hy hYMem
        have hyS : y ∈ (⋃ C' ∈ (componentFinset D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) hYMem
        exact absurd hyS (hDeltaW2 hy)
      have hProdTop : (((componentFinset D).toList.map
          (fun C => componentPowerIdeal I D C)).prod).ideal W = ⊤ := by
        rw [ideal_list_prod_apply, List.map_map, ← Ideal.one_eq_top]
        exact list_map_prod_eq_one (fun C => (componentPowerIdeal I D C).ideal W)
          ((componentFinset D).toList) hAllTop
      refine le_antisymm le_top ?_
      rw [← hProdTop]
      exact hProdUpper W

private theorem list_prod_locally_principal [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (x : X) :
    ∀ L : List X.IdealSheafData, (∀ D ∈ L, IsLocallyCoordinateDivisor p D) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
          ((L.map (fun D => divisorMonomialPart I D)).prod).ideal W = Ideal.span {g} := by
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, trivial, ?_⟩
      intro W _
      refine ⟨1, one_mem _, ?_⟩
      rw [List.map_nil, List.prod_nil, Ideal.span_singleton_one]
      exact ideal_top_apply W
  | cons D L ih =>
      intro hmem
      obtain ⟨Ω₁, hxOmegaHead, h₁⟩ := divisorMonomialPart_locally_principal p I D
        (hmem D (List.mem_cons.mpr (Or.inl rfl))) x
      obtain ⟨Ω₂, hxOmegaTail, h₂⟩ := ih (fun D' hD' => hmem D' (List.mem_cons.mpr (Or.inr hD')))
      refine ⟨Ω₁ ⊓ Ω₂, ⟨hxOmegaHead, hxOmegaTail⟩, ?_⟩
      intro W hW
      obtain ⟨g₁, hg₁, he₁⟩ := h₁ W (le_trans hW inf_le_left)
      obtain ⟨g₂, hg₂, he₂⟩ := h₂ W (le_trans hW inf_le_right)
      refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
      rw [List.map_cons, List.prod_cons, ideal_mul_apply, he₁, he₂,
        Ideal.span_singleton_mul_span_singleton]

theorem monomialPart_isLocallyPrincipal [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : IsSimpleNormalCrossings p E) : isEffectiveCartierIdeal (monomialPart E I) := by
  intro x
  obtain ⟨Ω, hNbhd2, hOmegaSpec⟩ := list_prod_locally_principal p I x E
    (fun D hD => isLocallyCoordinateDivisor_of_snc p E hE D hD)
  obtain ⟨U, hxU⟩ := Scheme.exists_affineOpen_mem x
  have hU : IsAffineOpen (U : X.Opens) := U.2
  obtain ⟨f, hBasicLe, hxf⟩ := hU.exists_basicOpen_le (⟨x, hNbhd2⟩ : ↥Ω) hxU
  obtain ⟨g, hg, hgSpec⟩ := hOmegaSpec (X.affineBasicOpen f) hBasicLe
  refine ⟨X.affineBasicOpen f, g, hxf, hg, ?_⟩
  rw [monomialPart_def]
  exact hgSpec

private theorem succ_le_of_not_le (n : ℕ) (b : ℕ∞) (h : ¬ b ≤ (n : ℕ∞)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ b := by
  rw [Nat.cast_succ]
  exact ENat.natCast_add_one_le_iff.2 (not_le.mp h)

private theorem list_map_prod_eq_get {α : Type*} {M : Type*} [CommMonoid M] (g : α → M) :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i → g L[j] = 1) → (L.map g).prod = g L[i] := by
  intro L
  induction L with
  | nil =>
      intro i hi
      exact absurd hi (by simp only [List.length_nil]; omega)
  | cons b L ih =>
      intro i hi hShift26
      cases i with
      | zero =>
          have h1 : (L.map g).prod = 1 := by
            refine list_map_prod_eq_one g L ?_
            intro y hy
            obtain ⟨j, hj, hGetEq2⟩ := List.getElem_of_mem hy
            have h2 := hShift26 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            rw [← hGetEq2]
            simpa using h2
          show (List.map g (b :: L)).prod = g b
          rw [List.map_cons, List.prod_cons, h1, mul_one]
      | succ i =>
          have hi' : i < L.length := by
            simp only [List.length_cons] at hi
            omega
          have hb : g b = 1 := by
            have h0 := hShift26 0 (by simp only [List.length_cons]; omega) (by omega)
            simpa using h0
          have hProdEq : (L.map g).prod = g L[i] := by
            refine ih i hi' ?_
            intro j hj hji
            have h2 := hShift26 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            simpa using h2
          show (List.map g (b :: L)).prod = g L[i]
          rw [List.map_cons, List.prod_cons, hb, one_mul]
          exact hProdEq

private theorem maximal_stalk_not_mem_other_divisor (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : EtaleCoordinateChart p V m)
    {D D' : X.IdealSheafData} {t s : Fin m} (hSomeEq3 : t ≠ s)
    (hRestrictV : restrictIdeal2 D V = c.coordinateIdeal {t})
    (hRestrictOther : restrictIdeal2 D' V = c.coordinateIdeal {s})
    {x : ↥X} (hx : x ∈ V)
    (hmax : stalkIdeal D x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (hMemSupport : x ∈ D'.support) : False := by
  classical
  have hStalkSpan2 : stalkIdeal D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 t)} : Set (X.presheaf.stalk x)) :=
    stalk_eq_span_coord_germ p hV c t D hRestrictV x hx
  have hStalkSpan : stalkIdeal D' x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 s)} : Set (X.presheaf.stalk x)) :=
    stalk_eq_span_coord_germ p hV c s D' hRestrictOther x hx
  have hle : stalkIdeal D' x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal D' x).mp hMemSupport
  have hmem : (X.presheaf.germ V x hx).hom (c.coord2 s) ∈ stalkIdeal D x := by
    rw [hmax]
    refine hle ?_
    rw [hStalkSpan]
    exact Ideal.mem_span_singleton_self _
  rw [hStalkSpan2, Ideal.mem_span_singleton'] at hmem
  obtain ⟨g, hg⟩ := hmem
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have hIsLoc : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  have halg : (algebraMap Γ(X, V) (X.presheaf.stalk x)) = (X.presheaf.germ V x hx).hom := rfl
  obtain ⟨w, hw⟩ := IsLocalization.surj
    (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) g
  have hw' : g * (X.presheaf.germ V x hx).hom (w.2 : Γ(X, V))
      = (X.presheaf.germ V x hx).hom w.1 := by
    rw [← halg]
    exact hw
  have heq : (algebraMap Γ(X, V) (X.presheaf.stalk x)) ((w.2 : Γ(X, V)) * c.coord2 s)
      = (algebraMap Γ(X, V) (X.presheaf.stalk x)) (w.1 * c.coord2 t) := by
    rw [map_mul, map_mul, halg, ← hg, ← hw']
    ring
  obtain ⟨v, hWitness⟩ : ∃ v : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
      (v : Γ(X, V)) * ((w.2 : Γ(X, V)) * c.coord2 s)
        = (v : Γ(X, V)) * (w.1 * c.coord2 t) :=
    (IsLocalization.eq_iff_exists (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x)).mp heq
  have hMemSpan : ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ∈ Ideal.span ({c.coord2 t} : Set Γ(X, V)) := by
    refine mem_span_coord_of_other_mul_mem hV c hSomeEq3 ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ?_
    have hmul : c.coord2 s * ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
        = ((v : Γ(X, V)) * w.1) * c.coord2 t := by linear_combination hWitness
    rw [hmul]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : Γ(X, V)) * w.1, rfl⟩
  have hunit : IsUnit ((X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))) := by
    rw [← halg, map_mul]
    exact (IsLocalization.map_units (X.presheaf.stalk x) v).mul
      (IsLocalization.map_units (X.presheaf.stalk x) w.2)
  have hfin : (X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hmax, hStalkSpan2]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hMemSpan
    refine Ideal.mem_span_singleton'.mpr ⟨(X.presheaf.germ V x hx).hom z, ?_⟩
    rw [← map_mul, hz]
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hfin)) hunit

private theorem stalk_monomialPart_at_genericPoint [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : IsSimpleNormalCrossings p E) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : IsSupportComponent D C) :
    stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint =
      stalkIdeal D hC.isIrreducible.genericPoint ^ genericOrder2 I hC.isIrreducible := by
  classical
  obtain ⟨i0, hi0Lt, hGetEq⟩ := List.getElem_of_mem hD
  have hloc : IsLocallyCoordinateDivisor p D := isLocallyCoordinateDivisor_of_snc p E hE D hD
  obtain ⟨-, hpos⟩ := (simple_normal_crossings_iff p E).mp hE
  obtain ⟨U, hGenU, m, c, a, hinj, hnone, hsome⟩ :=
    HasNormalCrossingsAt.exists_adapted_coordinates (hpos hC.isIrreducible.genericPoint)
  have hDAux19 : stalkIdeal D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    generic_stalk_eq_maximal_ideal p D hloc hC.isIrreducible hC.subsetSupport hC.maximal
  have hGenSupp : hC.isIrreducible.genericPoint ∈ D.support := hC.genericPoint_mem_support
  obtain ⟨t, hat⟩ : ∃ t : Fin m, a i0 = some t := by
    cases hai : a i0 with
    | none =>
        refine absurd hGenSupp (not_mem_support_of_restrict_top2 D U ?_ _ hGenU)
        rw [← hGetEq]
        exact hnone i0 hi0Lt hai
    | some t =>
        refine ⟨t, ?_⟩
        simp
  have hRestrictU : restrictIdeal2 D U = c.coordinateIdeal {t} := by
    rw [← hGetEq]
    exact hsome i0 hi0Lt t hat
  have hOtherTop : ∀ (j : ℕ) (hj : j < E.length), j ≠ i0 →
      hC.isIrreducible.genericPoint ∉ (E[j].support : Set ↥X) := by
    intro j hj hAj hmem
    cases haj : a j with
    | none =>
        exact not_mem_support_of_restrict_top2 E[j] U (hnone j hj haj) _ hGenU hmem
    | some s =>
        have hSomeEq3 : t ≠ s := by
          intro h
          exact hAj (hinj j hj i0 hi0Lt t (by rw [haj, h]) hat)
        have hGenSuppE : hC.isIrreducible.genericPoint ∈ E[j].support := hmem
        have hGenISup : hC.isIrreducible.genericPoint ∈ (⨆ W : X.affineOpens, (W : X.Opens)) := by
          rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
          trivial
        obtain ⟨W, hWMem⟩ := TopologicalSpace.Opens.mem_iSup.mp hGenISup
        obtain ⟨f, hfU, hGenBasic2⟩ :=
          W.2.exists_basicOpen_le (⟨hC.isIrreducible.genericPoint, hGenU⟩ : ↥U) hWMem
        have hGenBasic : hC.isIrreducible.genericPoint ∈ X.basicOpen f := hGenBasic2
        have hAffine5 : IsAffineOpen (X.basicOpen f) := W.2.basicOpen f
        exact maximal_stalk_not_mem_other_divisor p hAffine5 (c.restrict2 hfU) hSomeEq3
          (restrict_coordinate_ideal_of_le hfU c D {t} hRestrictU)
          (restrict_coordinate_ideal_of_le hfU c E[j] {s} (hsome j hj s haj))
          hGenBasic hDAux19 hGenSuppE
  have hStalkEq3 : (E.map (fun D' => stalkIdeal (divisorMonomialPart I D') hC.isIrreducible.genericPoint)).prod
      = stalkIdeal (divisorMonomialPart I E[i0]) hC.isIrreducible.genericPoint := by
    refine list_map_prod_eq_get
      (fun D' => stalkIdeal (divisorMonomialPart I D') hC.isIrreducible.genericPoint) E i0 hi0Lt ?_
    intro j hj hAj
    show stalkIdeal (divisorMonomialPart I E[j]) hC.isIrreducible.genericPoint = 1
    have h1 : stalkIdeal (divisorMonomialPart I E[j]) hC.isIrreducible.genericPoint = ⊤ :=
      stalk_divisorMonomialPart_of_not_mem I E[j] (hOtherTop j hj hAj)
    rw [h1, Ideal.one_eq_top]
  rw [stalk_monomialPart, hStalkEq3, hGetEq,
    stalk_divisorMonomialPart_of_mem p I hloc hC hC.generic_point_mem]

theorem orderAt_monomialPart_genericPoint [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (hI : SupportContainsNoComponent I) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : IsSupportComponent D C) :
    orderAt (monomialPart E I) hC.isIrreducible.genericPoint =
      (genericOrder2 I hC.isIrreducible : ℕ∞) := by
  classical
  have hloc : IsLocallyCoordinateDivisor p D := isLocallyCoordinateDivisor_of_snc p E hE D hD
  have hDAux19 : stalkIdeal D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    generic_stalk_eq_maximal_ideal p D hloc hC.isIrreducible hC.subsetSupport hC.maximal
  have hStalkMono : stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint
      = stalkIdeal D hC.isIrreducible.genericPoint ^ genericOrder2 I hC.isIrreducible :=
    stalk_monomialPart_at_genericPoint p E I hE hD hC
  have hmono : stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ genericOrder2 I hC.isIrreducible := by
    rw [hStalkMono, hDAux19]
  have hOrderGeneric : orderAt I hC.isIrreducible.genericPoint
      = ((genericOrder2 I hC.isIrreducible : ℕ) : ℕ∞) :=
    (genericOrder_cast_eq hC hI).symm
  have h3 : stalkIdeal I hC.isIrreducible.genericPoint
      ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ genericOrder2 I hC.isIrreducible := by
    rw [← hDAux19]
    exact stalk_le_divisor_pow_of_generic_order p D hloc hC.isIrreducible
      hC.subsetSupport hC.maximal I (genericOrder2 I hC.isIrreducible)
      (le_of_eq hOrderGeneric.symm) hC.isIrreducible.genericPoint hC.generic_point_mem
  refine le_antisymm ?_ ((le_order_at_iff_stalk_le_pow _ _ _).mpr (le_of_eq hmono))
  by_contra hcon
  have h2 : ((genericOrder2 I hC.isIrreducible + 1 : ℕ) : ℕ∞)
      ≤ orderAt (monomialPart E I) hC.isIrreducible.genericPoint :=
    succ_le_of_not_le (genericOrder2 I hC.isIrreducible) _ hcon
  rw [le_order_at_iff_stalk_le_pow, hmono] at h2
  exact generic_stalk_not_le_succ_pow p D hloc hC.isIrreducible hC.subsetSupport
    hC.maximal I (genericOrder2 I hC.isIrreducible) hOrderGeneric
    (by rw [hDAux19]; exact le_trans h3 h2)

def residualPart2 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  colonIdealSheaf I (monomialPart E I)

theorem residualPart_def [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    residualPart2 E I = colonIdealSheaf I (monomialPart E I) := rfl

private theorem mem_list_prod_of_cancel_principal {R : Type*} [CommRing R] {α : Type*}
    (F : α → Ideal R) :
    ∀ (L : List α) (g : ℕ → R),
      (∀ (i : ℕ) (h : i < L.length), F L[i] = Ideal.span ({g i} : Set R)) →
      (∀ (i : ℕ), i < L.length → ∀ (j : ℕ), j < L.length → i ≠ j →
        ∀ (n : ℕ) (w : R), g j * w ∈ Ideal.span ({g i ^ n} : Set R) →
          w ∈ Ideal.span ({g i ^ n} : Set R)) →
      ∀ z : R, (∀ (i : ℕ), i < L.length → z ∈ Ideal.span ({g i} : Set R)) →
        z ∈ (L.map F).prod := by
  intro L
  induction L with
  | nil =>
      intro g _ _ z _
      rw [List.map_nil, List.prod_nil, Ideal.one_eq_top]
      exact Submodule.mem_top
  | cons b L ih =>
      intro g hF hcan z hz
      have hFbSpan : F b = Ideal.span ({g 0} : Set R) := by
        have h := hF 0 (by simp only [List.length_cons]; omega)
        simpa using h
      have hzSpan : z ∈ Ideal.span ({g 0} : Set R) :=
        hz 0 (by simp only [List.length_cons]; omega)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hzSpan
      have hzy : z = g 0 * y := by rw [← hy]; ring
      have hyMem3 : y ∈ (L.map F).prod := by
        refine ih (fun i => g (i + 1)) ?_ ?_ y ?_
        · intro i h
          have h2 := hF (i + 1) (by simp only [List.length_cons]; omega)
          simpa using h2
        · intro i hi j hj hij n w hw
          exact hcan (i + 1) (by simp only [List.length_cons]; omega) (j + 1)
            (by simp only [List.length_cons]; omega) (by omega) n w hw
        · intro i h
          have hzi : z ∈ Ideal.span ({g (i + 1)} : Set R) :=
            hz (i + 1) (by simp only [List.length_cons]; omega)
          have hMulSpan : g 0 * y ∈ Ideal.span ({g (i + 1) ^ 1} : Set R) := by
            rw [pow_one, ← hzy]
            exact hzi
          have h3 := hcan (i + 1) (by simp only [List.length_cons]; omega) 0
            (by simp only [List.length_cons]; omega) (by omega) 1 y hMulSpan
          rwa [pow_one] at h3
      have hg0 : g 0 ∈ F b := by
        rw [hFbSpan]
        exact Ideal.mem_span_singleton_self _
      rw [List.map_cons, List.prod_cons, hzy]
      exact Ideal.mul_mem_mul hg0 hyMem3

private theorem cancel_in_localization {S : Type*} [CommRing S] {q : Submonoid S}
    {A : Type*} [CommRing A] [Algebra S A] [IsLocalization q A] (b d : S)
    (hcan : ∀ w : S, b * w ∈ Ideal.span ({d} : Set S) → w ∈ Ideal.span ({d} : Set S))
    (z : A) (hz : algebraMap S A b * z ∈ Ideal.span ({algebraMap S A d} : Set A)) :
    z ∈ Ideal.span ({algebraMap S A d} : Set A) := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨⟨z₀, w₁⟩, hz₁⟩ := IsLocalization.surj (M := q) (S := A) z
  obtain ⟨⟨u₀, w₂⟩, hu₁⟩ := IsLocalization.surj (M := q) (S := A) u
  have key : algebraMap S A (b * z₀ * (w₂ : S)) = algebraMap S A (d * u₀ * (w₁ : S)) := by
    simp only [map_mul]
    linear_combination (-(algebraMap S A b) * algebraMap S A (w₂ : S)) * hz₁ +
      (algebraMap S A d * algebraMap S A (w₁ : S)) * hu₁ +
      (-(algebraMap S A (w₁ : S)) * algebraMap S A (w₂ : S)) * hu
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists (M := q) (S := A)).mp key
  have hmem : b * (z₀ * (w₂ : S) * (cc : S)) ∈ Ideal.span ({d} : Set S) :=
    Ideal.mem_span_singleton'.mpr ⟨u₀ * (w₁ : S) * (cc : S), by linear_combination -hcc⟩
  obtain ⟨v, hWitness⟩ := Ideal.mem_span_singleton'.mp (hcan _ hmem)
  have hMulMem : z * algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S)) ∈
      Ideal.span ({algebraMap S A d} : Set A) := by
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S A v, ?_⟩
    have hAlgEq : algebraMap S A (z₀ * (w₂ : S) * (cc : S)) = algebraMap S A (v * d) := by rw [hWitness]
    simp only [map_mul] at hAlgEq ⊢
    linear_combination -hAlgEq - (algebraMap S A (w₂ : S) * algebraMap S A (cc : S)) * hz₁
  have hunit : IsUnit (algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S))) := by
    have h1 := IsLocalization.map_units (M := q) (S := A) w₁
    have h2 := IsLocalization.map_units (M := q) (S := A) w₂
    have h3 := IsLocalization.map_units (M := q) (S := A) cc
    rw [map_mul, map_mul]
    exact (h1.mul h2).mul h3
  obtain ⟨unitWitness, hUnitEq⟩ := hunit
  have h7 := (Ideal.span ({algebraMap S A d} : Set A)).mul_mem_right ((unitWitness⁻¹ : Aˣ) : A) hMulMem
  rw [mul_assoc, ← hUnitEq, Units.mul_inv, mul_one] at h7
  exact h7

private theorem coord_cancel_in_stalk (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : EtaleCoordinateChart p V m) {x : X} (hx : x ∈ V)
    {i j : Fin m} (hij : i ≠ j) (N : ℕ) (z : X.presheaf.stalk x)
    (hz : (X.presheaf.germ V x hx).hom (c.coord2 j) * z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 i) ^ N} : Set (X.presheaf.stalk x))) :
    z ∈ Ideal.span ({(X.presheaf.germ V x hx).hom (c.coord2 i) ^ N} :
      Set (X.presheaf.stalk x)) := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hAlgGerm : ∀ y : Γ(X, V), algebraMap Γ(X, V) (X.presheaf.stalk x) y =
      (X.presheaf.germ V x hx).hom y := fun _ => rfl
  have hAlgPow : algebraMap Γ(X, V) (X.presheaf.stalk x) (c.coord2 i ^ N) =
      (X.presheaf.germ V x hx).hom (c.coord2 i) ^ N := by
    rw [map_pow, hAlgGerm]
  have hLocal := cancel_in_localization
    (q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (c.coord2 j) (c.coord2 i ^ N)
    (fun w hw => mem_span_coord_pow_of_other_mul_mem hV c hij N w hw) z
    (by rw [hAlgPow, hAlgGerm]; exact hz)
  rwa [hAlgPow] at hLocal

theorem monomialPart_mul_residualPart [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    monomialPart E I * residualPart2 E I = I := by
  have hM : isEffectiveCartierIdeal (monomialPart E I) :=
    monomialPart_isLocallyPrincipal p E I hE
  have hIM : I ≤ monomialPart E I := by
    rw [ideal_sheaf_le_iff_stalk_le]
    intro x
    obtain ⟨-, hLocal21⟩ := (simple_normal_crossings_iff p E).mp hE
    obtain ⟨U, hxU, m, c, coordOf, hinj, hnone, hsome⟩ := HasNormalCrossingsAt.exists_adapted_coordinates (hLocal21 x)
    obtain ⟨V, hAffine5, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
    have hStalkExists : ∀ i : ℕ, ∃ generator6 : X.presheaf.stalk x, ∀ h : i < E.length,
        stalkIdeal (divisorMonomialPart I (E[i]'h)) x = Ideal.span ({generator6} : Set (X.presheaf.stalk x)) ∧
        stalkIdeal I x ≤ Ideal.span ({generator6} : Set (X.presheaf.stalk x)) ∧
        (generator6 = 1 ∨ ∃ (t : Fin m) (exponent28 : ℕ), coordOf i = some t ∧
          generator6 = (X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 t) ^ exponent28) := by
      intro i
      by_cases hi : i < E.length
      · by_cases hxs : x ∈ (((E[i]'hi)).support : Set ↥X)
        · have hLocCoord : IsLocallyCoordinateDivisor p (E[i]'hi) :=
            isLocallyCoordinateDivisor_of_snc p E hE (E[i]'hi) (List.getElem_mem hi)
          obtain ⟨C, hC, hxC⟩ := exists_supportComponent_of_mem (E[i]'hi) x hxs
          have hSomeExists : ∃ t : Fin m, coordOf i = some t := by
            by_contra hcon
            push Not at hcon
            have hNone : coordOf i = none := by
              cases hca : coordOf i with
              | none => rfl
              | some t => exact absurd hca (hcon t)
            exact absurd hxs (not_mem_support_of_restrict_top2 (E[i]'hi) U
              (hnone i hi hNone) x hxU)
          obtain ⟨t, htEq⟩ := hSomeExists
          have hRestrictU : restrictIdeal2 (E[i]'hi) U = c.coordinateIdeal {t} := hsome i hi t htEq
          have hRestrictV : restrictIdeal2 (E[i]'hi) V = (c.restrict2 hVU).coordinateIdeal {t} :=
            restrict_coordinate_ideal_of_le hVU c (E[i]'hi) {t} hRestrictU
          have hst : stalkIdeal (E[i]'hi) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 t)} :
                Set (X.presheaf.stalk x)) :=
            stalk_eq_span_coord_germ p hAffine5 (c.restrict2 hVU) t (E[i]'hi) hRestrictV x hxV
          have hA : stalkIdeal (divisorMonomialPart I (E[i]'hi)) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 t) ^
                genericOrder2 I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            rw [stalk_divisorMonomialPart_of_mem p I hLocCoord hC hxC, hst, Ideal.span_singleton_pow]
          have hB : stalkIdeal I x ≤
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 t) ^
                genericOrder2 I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            have hn : ((genericOrder2 I hC.isIrreducible : ℕ) : ℕ∞) ≤
                orderAt I hC.isIrreducible.genericPoint := by
              rw [genericOrder_def]
              exact ENat.natCast_toNat_le_self _
            have hle := stalk_le_divisor_pow_of_generic_order p (E[i]'hi) hLocCoord
              hC.isIrreducible hC.subsetSupport hC.maximal I
              (genericOrder2 I hC.isIrreducible) hn x hxC
            rwa [hst, Ideal.span_singleton_pow] at hle
          exact ⟨(X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 t) ^
            genericOrder2 I hC.isIrreducible,
            fun _ => ⟨hA, hB, Or.inr ⟨t, genericOrder2 I hC.isIrreducible, htEq, rfl⟩⟩⟩
        · have hA : stalkIdeal (divisorMonomialPart I (E[i]'hi)) x =
              Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [stalk_divisorMonomialPart_of_not_mem I (E[i]'hi) hxs,
              Ideal.span_singleton_one]
          have hB : stalkIdeal I x ≤ Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [Ideal.span_singleton_one]
            exact le_top
          exact ⟨1, fun _ => ⟨hA, hB, Or.inl rfl⟩⟩
      · exact ⟨1, fun h => absurd h hi⟩
    choose generator6 hee using hStalkExists
    have hcan : ∀ (i : ℕ), i < E.length → ∀ (j : ℕ), j < E.length → i ≠ j →
        ∀ (n : ℕ) (w : X.presheaf.stalk x),
          generator6 j * w ∈ Ideal.span ({generator6 i ^ n} : Set (X.presheaf.stalk x)) →
            w ∈ Ideal.span ({generator6 i ^ n} : Set (X.presheaf.stalk x)) := by
      intro i hi j hj hij n w hw
      rcases (hee i hi).2.2 with hi1 | ⟨tIdx, bi, hai, hGenEq8⟩
      · rw [hi1, one_pow, Ideal.span_singleton_one]
        exact Submodule.mem_top
      · rcases (hee j hj).2.2 with hj1 | ⟨sIdx, expJ, haj, hGenEqJ⟩
        · rw [hj1, one_mul] at hw
          exact hw
        · have htne : tIdx ≠ sIdx := by
            intro hEq
            refine hij ?_
            have hSomeEq2 : coordOf j = some tIdx := by rw [hEq]; exact haj
            exact hinj i hi j hj tIdx hai hSomeEq2
          have hGermMem : ∀ (N : ℕ) (stalkElem : X.presheaf.stalk x),
              (X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 sIdx) * stalkElem ∈
                Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 tIdx) ^ N} :
                  Set (X.presheaf.stalk x)) →
              stalkElem ∈ Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict2 hVU).coord2 tIdx) ^ N} :
                  Set (X.presheaf.stalk x)) :=
            fun N stalkElem hMem =>
              coord_cancel_in_stalk p hAffine5 (c.restrict2 hVU) hxV htne N stalkElem hMem
          rw [hGenEq8, hGenEqJ] at hw
          rw [hGenEq8]
          rw [← pow_mul] at hw ⊢
          exact cancel_pow_of_cancel _ _ hGermMem (bi * n) expJ w hw
    rw [stalk_monomialPart]
    intro z hz
    refine mem_list_prod_of_cancel_principal (fun D => stalkIdeal (divisorMonomialPart I D) x) E generator6 ?_
      hcan z ?_
    · intro i h
      exact (hee i h).1
    · intro i h
      exact (hee i h).2.1 hz
  rw [residualPart_def]
  exact hM.mul_colon_ideal_sheaf_of_le hIM

private theorem exists_affine_comap_opens_ideal (Ω : X.Opens)
    (V : Ω.toScheme.affineOpens) :
    ∃ (W : X.affineOpens) (e : (V : Ω.toScheme.Opens) ≤
        (TopologicalSpace.Opens.map Ω.ι.base).obj (W : X.Opens)),
      (W : X.Opens) ≤ Ω ∧ ∀ A : X.IdealSheafData,
        (A.comap Ω.ι).ideal V
          = Ideal.map (Ω.ι.appLE (W : X.Opens) (V : Ω.toScheme.Opens) e).hom (A.ideal W) := by
  have hImageAffine : IsAffineOpen (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) :=
    V.2.image_of_isOpenImmersion Ω.ι
  have he : (V : Ω.toScheme.Opens) ≤
      (TopologicalSpace.Opens.map Ω.ι.base).obj (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) := by
    intro y hy
    exact ⟨y, hy, rfl⟩
  have hle : (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) ≤ Ω := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  exact ⟨⟨_, hImageAffine⟩, he, hle, fun A =>
    Scheme.IdealSheafData.comap_ideal_eq_map A Ω.ι ⟨_, hImageAffine⟩ V he⟩

private theorem comap_opens_eq_of_ideal_eq (A B : X.IdealSheafData) (Ω : X.Opens)
    (h : ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω → A.ideal W = B.ideal W) :
    A.comap Ω.ι = B.comap Ω.ι := by
  refine le_antisymm ?_ ?_
  · intro V
    obtain ⟨W, e, hW, hComapEq11⟩ := exists_affine_comap_opens_ideal Ω V
    rw [hComapEq11 A, hComapEq11 B, h W hW]
  · intro V
    obtain ⟨W, e, hW, hComapEq11⟩ := exists_affine_comap_opens_ideal Ω V
    rw [hComapEq11 A, hComapEq11 B, h W hW]

private theorem comap_opens_one (Ω : X.Opens) :
    (1 : X.IdealSheafData).comap Ω.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact Scheme.IdealSheafData.comap_top _

private theorem comap_opens_finprod (Ω : X.Opens) :
    ∀ (n : ℕ) (J : Fin n → X.IdealSheafData),
      (∏ i, J i).comap Ω.ι = ∏ i, (J i).comap Ω.ι := by
  intro n
  induction n with
  | zero =>
      intro J
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact comap_opens_one Ω
  | succ n ih =>
      intro J
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.comap_mul, ih (fun i => J i.succ),
        Fin.prod_univ_succ]

private theorem divisorMonomialPart_locally_power [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : IsLocallyCoordinateDivisor p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      (divisorMonomialPart I D).ideal W = (D ^ a).ideal W := by
  classical
  have hComponentIff : ∀ C' : Set X, C' ∈ componentFinset D ↔ IsSupportComponent D C' := by
    intro C'
    simp only [componentFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hProdUpper : ∀ W : X.affineOpens,
      (((componentFinset D).toList.map (fun C => componentPowerIdeal I D C)).prod).ideal W
        ≤ (divisorMonomialPart I D).ideal W := by
    intro W
    have hle : ((componentFinset D).toList.map (fun C => componentPowerIdeal I D C)).prod
        ≤ divisorMonomialPart I D := by
      rw [divisorMonomialPart_def]
      refine Finset.le_inf ?_
      intro C' hC'
      exact list_prod_le_of_mem _ (componentPowerIdeal I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ componentFinset D, x ∈ C
  · obtain ⟨C₀, hC0Mem, hxC0⟩ := hx
    have hC₀ : IsSupportComponent D C₀ := (hComponentIff C₀).mp hC0Mem
    obtain ⟨V, hV, hxV, n, c, j, hRestrictV, hLocSubset, -, hIdealPow, -⟩ :=
      hC₀.exists_isolating_coordinate_chart p hD x hxC0
    refine ⟨V, hxV, genericOrder2 I hC₀.isIrreducible, ?_⟩
    intro W hWV
    have hres : restrictIdeal2 D (W : X.Opens) = (c.restrict2 hWV).coordinateIdeal {j} :=
      restrict_coordinate_ideal_of_le hWV c D {j} hRestrictV
    have hIdealEq17 : D.ideal W = Ideal.span {(c.restrict2 hWV).coord2 j} := by
      have h1 := EtaleCoordinateChart.ideal_eq_span_coords (c.restrict2 hWV) W.2 D {j} hres
      simpa using h1
    have hIdealSpan : (componentPowerIdeal I D C₀).ideal W
        = Ideal.span {(c.restrict2 hWV).coord2 j ^ genericOrder2 I hC₀.isIrreducible} := by
      rw [componentPowerIdeal_of_component I D hC₀, ideal_pow_apply,
        hIdealPow W hWV, hIdealEq17, Ideal.span_singleton_pow]
    have hPowIdeal : (D ^ genericOrder2 I hC₀.isIrreducible).ideal W
        = Ideal.span {(c.restrict2 hWV).coord2 j ^ genericOrder2 I hC₀.isIrreducible} := by
      rw [ideal_pow_apply, hIdealEq17, Ideal.span_singleton_pow]
    have hOtherTop : ∀ C : Set X, C ∈ (componentFinset D).toList → C ≠ C₀ →
        (componentPowerIdeal I D C).ideal W = ⊤ := by
      intro C hCompMem hNonzero
      have hIsComponent : IsSupportComponent D C := (hComponentIff C).mp (Finset.mem_toList.mp hCompMem)
      refine componentPowerIdeal_eq_top_of_disjoint I D C W ?_
      intro y hy hYMem
      have hyV : y ∈ V := hWV hy
      have hySupport3 : y ∈ (D.support : Set X) := hIsComponent.subsetSupport hYMem
      have hyC0 : y ∈ C₀ := hLocSubset y hyV hySupport3
      have hdisj : Disjoint C C₀ := hIsComponent.disjoint_of_ne_of_locally_coordinate hC₀ p hD hNonzero
      exact (Set.disjoint_left.mp hdisj hYMem) hyC0
    have hProdEq9 : (((componentFinset D).toList.map
        (fun C => componentPowerIdeal I D C)).prod).ideal W = (componentPowerIdeal I D C₀).ideal W := by
      rw [ideal_list_prod_apply, List.map_map]
      refine list_map_prod_eq_single (fun C => (componentPowerIdeal I D C).ideal W)
        ((componentFinset D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hC0Mem) ?_
      intro C' hC' hNonzero
      show (componentPowerIdeal I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact hOtherTop C' hC' hNonzero
    rw [hPowIdeal, ← hIdealSpan]
    refine le_antisymm ?_ ?_
    · have hle : divisorMonomialPart I D ≤ componentPowerIdeal I D C₀ := by
        rw [divisorMonomialPart_def]
        exact Finset.inf_le hC0Mem
      exact hle W
    · rw [← hProdEq9]
      exact hProdUpper W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (componentFinset D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (componentFinset D).finite_toSet ?_
      intro C hC
      exact ((hComponentIff C).mp (Finset.mem_coe.mp hC)).is_closed2
    refine ⟨⟨(⋃ C ∈ (componentFinset D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩,
      ?_, 0, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W hDeltaW2
      rw [pow_zero, ideal_one_apply, Ideal.one_eq_top]
      have hAllTop : ∀ C ∈ (componentFinset D).toList,
          (componentPowerIdeal I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine componentPowerIdeal_eq_top_of_disjoint I D C W ?_
        intro y hy hYMem
        have hyS : y ∈ (⋃ C' ∈ (componentFinset D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) hYMem
        exact absurd hyS (hDeltaW2 hy)
      have hProdTop : (((componentFinset D).toList.map
          (fun C => componentPowerIdeal I D C)).prod).ideal W = ⊤ := by
        rw [ideal_list_prod_apply, List.map_map, ← Ideal.one_eq_top]
        exact list_map_prod_eq_one (fun C => (componentPowerIdeal I D C).ideal W)
          ((componentFinset D).toList) hAllTop
      refine le_antisymm le_top ?_
      rw [← hProdTop]
      exact hProdUpper W

private theorem list_prod_locally_finprod_powers
    [TopologicalSpace.NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (x : X) :
    ∀ (n : ℕ) (g : Fin n → X.IdealSheafData), (∀ i, IsLocallyCoordinateDivisor p (g i)) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : Fin n → ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ((List.ofFn fun i => divisorMonomialPart I (g i)).prod).ideal W = (∏ i, g i ^ a i).ideal W := by
  intro n
  induction n with
  | zero =>
      intro g _
      refine ⟨⊤, trivial, Fin.elim0, ?_⟩
      intro W _
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      intro g hg
      obtain ⟨Ω₁, hxOmegaHead, a₀, h₁⟩ := divisorMonomialPart_locally_power p I (g 0) (hg 0) x
      obtain ⟨Ω₂, hxOmegaTail, a', h₂⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
      refine ⟨Ω₁ ⊓ Ω₂, ⟨hxOmegaHead, hxOmegaTail⟩, Fin.cons a₀ a', ?_⟩
      intro W hW
      have e1 := h₁ W (le_trans hW inf_le_left)
      have e2 := h₂ W (le_trans hW inf_le_right)
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      rw [ideal_mul_apply, ideal_mul_apply, e1, e2]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem exists_boundaryFactorization [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (E : List X.IdealSheafData)
    (hE : IsSimpleNormalCrossings p E) (I : X.IdealSheafData) (hI : SupportContainsNoComponent I) :
    ∃ M N : X.IdealSheafData, BoundaryFactorization E I M N := by
  classical
  have hLocCoordAll : ∀ i : Fin E.length, IsLocallyCoordinateDivisor p (E.get i) := by
    intro i
    refine isLocallyCoordinateDivisor_of_snc p E hE _ ?_
    simp
  refine ⟨monomialPart E I, residualPart2 E I, ?_, ?_, ?_, ?_⟩
  · exact (monomialPart_mul_residualPart p E I hE).symm
  · intro z hz
    by_contra hcon
    have hnot : ∀ D ∈ E, z ∉ (D.support : Set X) := by
      intro D hD hmem
      refine hcon ?_
      rw [Set.mem_iUnion₂]
      exact ⟨D, hD, hmem⟩
    have htop : stalkIdeal (monomialPart E I) z = ⊤ := by
      rw [stalk_monomialPart, ← Ideal.one_eq_top]
      refine list_map_prod_eq_one (fun D => stalkIdeal (divisorMonomialPart I D) z) E ?_
      intro D hD
      rw [stalk_divisorMonomialPart_of_not_mem I D (hnot D hD), Ideal.one_eq_top]
    have hz' : z ∈ (monomialPart E I).support := hz
    exact (mem_support_iff_stalk_ne_top (monomialPart E I) z).mp hz' htop
  · intro x
    obtain ⟨Ω, hNbhd2, a, ha⟩ :=
      list_prod_locally_finprod_powers p I x E.length E.get hLocCoordAll
    refine ⟨Ω, hNbhd2, a, ?_⟩
    have hlist : (List.ofFn fun i : Fin E.length => divisorMonomialPart I (E.get i))
        = E.map fun D => divisorMonomialPart I D := by
      refine List.ext_getElem (by simp) ?_
      intro i h1 h2
      simp
    have hComapEq : (monomialPart E I).comap Ω.ι
        = (∏ i : Fin E.length, E.get i ^ a i).comap Ω.ι := by
      refine comap_opens_eq_of_ideal_eq _ _ Ω ?_
      intro W hW
      have hW' := ha W hW
      rw [hlist] at hW'
      rw [monomialPart_def]
      exact hW'
    rw [hComapEq, comap_opens_finprod Ω E.length (fun i => E.get i ^ a i)]
    exact Finset.prod_congr rfl
      (fun i _ => Scheme.IdealSheafData.comap_pow (E.get i) Ω.ι (a i))
  · intro D hD C hCIrreducible hCSubset hCSpec hScaled
    have hC : IsSupportComponent D C :=
      { isIrreducible := hCIrreducible
        maximal := fun C' h1 h2 h3 => Set.Subset.antisymm (hCSpec C' h1 h3 h2) h2
        subsetSupport := hCSubset }
    have hloc : IsLocallyCoordinateDivisor p D := isLocallyCoordinateDivisor_of_snc p E hE D hD
    have hDAux19 : stalkIdeal D hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      generic_stalk_eq_maximal_ideal p D hloc hC.isIrreducible hC.subsetSupport
        hC.maximal
    have hStalkMono2 : stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ genericOrder2 I hC.isIrreducible := by
      rw [stalk_monomialPart_at_genericPoint p E I hE hD hC, hDAux19]
    have hN : stalkIdeal (residualPart2 E I) hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      (mem_support_iff_stalk_le_maximal _ _).mp (hScaled hC.generic_point_mem)
    have hStalkEq2 : stalkIdeal I hC.isIrreducible.genericPoint
        = stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint
          * stalkIdeal (residualPart2 E I) hC.isIrreducible.genericPoint := by
      rw [← stalk_ideal_mul, monomialPart_mul_residualPart p E I hE]
    have hle : stalkIdeal I hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ (genericOrder2 I hC.isIrreducible + 1) := by
      rw [hStalkEq2, hStalkMono2, pow_succ]
      exact Ideal.mul_mono le_rfl hN
    have h2 : ((genericOrder2 I hC.isIrreducible + 1 : ℕ) : ℕ∞)
        ≤ orderAt I hC.isIrreducible.genericPoint :=
      (le_order_at_iff_stalk_le_pow I _ _).mpr hle
    rw [← genericOrder_cast_eq hC hI] at h2
    have h3 : genericOrder2 I hC.isIrreducible + 1
        ≤ genericOrder2 I hC.isIrreducible := by exact_mod_cast h2
    omega

end SchemeGeometry

end
