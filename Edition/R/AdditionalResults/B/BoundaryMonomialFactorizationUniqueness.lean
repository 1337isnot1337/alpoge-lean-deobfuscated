/- Reading edition
Studies factorizations of an ideal into a monomial part in boundary divisors and a
residual part, identifying monomial exponents with generic orders along components and
proving such a factorization is unique.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSupportComponentsAndGenericOrders
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.A.AffineOpenNeighborhoods
import R.AdditionalResults.P.PrimeSpanProductRadicality
import R.AdditionalResults.M.MonomialResidualSplitOfIdealSheaf
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

variable {X : Scheme.{u}}

theorem orderAt_eq_of_stalk_eq_maxIdeal_pow [IsLocallyNoetherian X]
    (M : X.IdealSheafData) (η : X) (a : ℕ)
    (hM : stalkIdeal M η = IsLocalRing.maximalIdeal ↥(X.presheaf.stalk η) ^ a)
    (hfin : orderAt M η ≠ ⊤) :
    orderAt M η = (a : ℕ∞) := by
  have hNoetherianStalk : IsNoetherianRing (X.presheaf.stalk η) := inferInstance
  have hbot : stalkIdeal M η ≠ ⊥ := fun h => hfin ((order_at_eq_top_iff_stalk_eq_bot M η).mpr h)
  have hle : (a : ℕ∞) ≤ orderAt M η := (le_order_at_iff_stalk_le_pow M η a).mpr (le_of_eq hM)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have hOrdEq : orderAt M η = (n : ℕ∞) := hn.symm
  have han : a ≤ n := by
    rw [hOrdEq] at hle
    exact_mod_cast hle
  have hna : n ≤ a := by
    by_contra hc
    push Not at hc
    have hc' : a + 1 ≤ n := by omega
    have h1 : ((a + 1 : ℕ) : ℕ∞) ≤ orderAt M η := by
      rw [hOrdEq]
      exact_mod_cast hc'
    have h2 : stalkIdeal M η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) :=
      (le_order_at_iff_stalk_le_pow M η (a + 1)).mp h1
    have hps : IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        = IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) := by
      rw [Ideal.smul_eq_mul, pow_succ, mul_comm]
    have hMaxPowLe : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
          (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) := by
      rw [hps, ← hM]
      exact h2
    have hz : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        (IsNoetherian.noetherian _) hMaxPowLe
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact hbot (by rw [hM, hz])
  rw [hOrdEq]
  exact_mod_cast le_antisymm hna han

def IsLocalMonomial (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) : Prop :=
  restrictIdeal2 M U =
    ((List.finRange E.length).map (fun j => restrictIdeal2 (E.get j) U ^ a j)).prod

theorem isLocalMonomial_iff (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) :
    IsLocalMonomial E M U a ↔
      restrictIdeal2 M U =
        ((List.finRange E.length).map (fun j => restrictIdeal2 (E.get j) U ^ a j)).prod :=
  Iff.rfl

private theorem ideal_map_list_prod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Ideal R)) :
    Ideal.map f L.prod = (L.map (fun I => Ideal.map f I)).prod :=
  map_list_prod (Ideal.mapHom f) L

private theorem ideal_eq_of_map_eq_retraction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hgf : ∀ z, g (f z) = z) {A B : Ideal R}
    (hAB : Ideal.map f A = Ideal.map f B) : A = B := by
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have hA : Ideal.map g (Ideal.map f A) = A := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  have hB : Ideal.map g (Ideal.map f B) = B := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [← hA, ← hB, hAB]

private theorem commRingCat_comp_apply2 {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (z : A) : g.hom (f.hom z) = k.hom z := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

private theorem commRingCat_inv_apply_hom {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f]
    (z : A) : (inv f).hom (f.hom z) = z := by
  rw [commRingCat_comp_apply2 f (inv f) (𝟙 A) (IsIso.hom_inv_id f) z, CommRingCat.hom_id]
  rfl

theorem stalkIdeal_eq_prod_of_monomial (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (U : X.Opens) (a : Fin E.length → ℕ) (h : IsLocalMonomial E M U a) (x : X) (hx : x ∈ U) :
    stalkIdeal M x =
      ((List.finRange E.length).map (fun j => stalkIdeal (E.get j) x ^ a j)).prod := by
  have h' : restrictIdeal2 M U
      = ((List.finRange E.length).map (fun j => restrictIdeal2 (E.get j) U ^ a j)).prod := h
  have hxr : x ∈ Set.range (⇑U.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, hy⟩ := hxr
  subst hy
  have hgf : ∀ z, (inv (U.ι.stalkMap y)).hom ((U.ι.stalkMap y).hom z) = z :=
    fun z => commRingCat_inv_apply_hom (U.ι.stalkMap y) z
  refine ideal_eq_of_map_eq_retraction (U.ι.stalkMap y).hom (inv (U.ι.stalkMap y)).hom hgf ?_
  have hL : ((List.finRange E.length).map
        (fun j => stalkIdeal (E.get j) (U.ι.base y) ^ a j)).map
        (fun I => Ideal.map (U.ι.stalkMap y).hom I)
      = ((List.finRange E.length).map (fun j => restrictIdeal2 (E.get j) U ^ a j)).map
        (fun I => stalkIdeal I y) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro j _
    show Ideal.map (U.ι.stalkMap y).hom (stalkIdeal (E.get j) (U.ι.base y) ^ a j)
        = stalkIdeal (restrictIdeal2 (E.get j) U ^ a j) y
    rw [stalk_ideal_pow, restrict_ideal_eq_comap, stalk_ideal_comap, Ideal.map_pow]
  rw [ideal_map_list_prod, hL, ← stalkIdeal_list_prod, ← h', restrict_ideal_eq_comap,
    stalk_ideal_comap]

theorem monomialPart_order_eq_at_component {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hSnc6 : IsSimpleNormalCrossings p E) {I M N : X.IdealSheafData}
    (_hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N)
    {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X} (hC : IsSupportComponent D C) :
    orderAt M hC.isIrreducible.genericPoint = orderAt I hC.isIrreducible.genericPoint := by
  have hCMaximal : ∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C := by
    intro C' h1 h2 h3
    have he := hC.maximal C' h1 h3 h2
    intro y hy
    rw [he] at hy
    exact hy
  have hCNotSubN : ¬ C ⊆ (N.support : Set X) :=
    hsplit.minor2 D hD C hC.isIrreducible hC.subsetSupport hCMaximal
  have hGenNotMemN : hC.isIrreducible.genericPoint ∉ N.support := by
    intro h
    refine hCNotSubN ?_
    rw [← hC.closure_genericPoint_eq]
    exact (N.support.2).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  have h0 : orderAt N hC.isIrreducible.genericPoint = 0 :=
    (order_at_eq_zero_iff N hC.isIrreducible.genericPoint).mpr hGenNotMemN
  rw [hsplit.eq_mul, order_at_mul k p M N hC.isIrreducible.genericPoint, h0, add_zero]

theorem exponent_le_genericOrder {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hSnc6 : IsSimpleNormalCrossings p E) {I M N : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : IsLocalMonomial E M U a)
    (l : Fin E.length) {C' : Set X} (hC' : IsSupportComponent (E.get l) C')
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C') :
    a l ≤ genericOrder2 I hC'.isIrreducible := by
  have hxClosure : x ∈ closure ({hC'.isIrreducible.genericPoint} : Set X) := by
    rw [hC'.closure_genericPoint_eq]
    exact hxC
  have hGenericMem4 : hC'.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, hzMem, hz⟩ := mem_closure_iff.mp hxClosure (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact hzMem
  have hStalkEq3 : stalkIdeal M hC'.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun j => stalkIdeal (E.get j) hC'.isIrreducible.genericPoint ^ a j)).prod :=
    stalkIdeal_eq_prod_of_monomial E M U a ha hC'.isIrreducible.genericPoint hGenericMem4
  have hlen : (l : ℕ) <
      ((List.finRange E.length).map
        (fun j => stalkIdeal (E.get j) hC'.isIrreducible.genericPoint ^ a j)).length := by
    simp
  have hListGetElem : ((List.finRange E.length).map
        (fun j => stalkIdeal (E.get j) hC'.isIrreducible.genericPoint ^ a j))[(l : ℕ)]'hlen
      = stalkIdeal (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    simp
  have h1 : stalkIdeal M hC'.isIrreducible.genericPoint ≤
      stalkIdeal (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    rw [hStalkEq3, ← hListGetElem]
    exact Ideal.list_prod_le_get _ _ hlen
  have hle : stalkIdeal (E.get l) hC'.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC'.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal (E.get l)
      hC'.isIrreducible.genericPoint).mp hC'.genericPoint_mem_support
  have h2 : (a l : ℕ∞) ≤ orderAt M hC'.isIrreducible.genericPoint :=
    (le_order_at_iff_stalk_le_pow M hC'.isIrreducible.genericPoint (a l)).mpr
      (h1.trans (Ideal.pow_right_mono hle (a l)))
  have hIM : I ≤ M := by
    rw [hsplit.eq_mul]
    refine (ideal_sheaf_le_iff_stalk_le _ _).mpr (fun y => ?_)
    rw [stalk_ideal_mul]
    exact Ideal.mul_le_inf.trans inf_le_left
  have h3 : orderAt M hC'.isIrreducible.genericPoint ≤
      orderAt I hC'.isIrreducible.genericPoint :=
    order_at_antitone hIM hC'.isIrreducible.genericPoint
  have h4 : (a l : ℕ∞) ≤ (genericOrder2 I hC'.isIrreducible : ℕ∞) := by
    rw [genericOrder_cast_eq hC' hI]
    exact h2.trans h3
  exact_mod_cast h4

private theorem list_prod_le_mul_of_lt {R : Type*} [CommRing R] (L : List (Ideal R)) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  induction L with
  | nil =>
      intro i _ hi _ _
      simp at hi
  | cons A L ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j' =>
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              exact Ideal.mul_mono le_rfl (Ideal.list_prod_le_get L j' hj')
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              have hi' : i' < L.length := by simpa using hi
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_succ]
              exact le_trans (le_trans Ideal.mul_le_inf inf_le_right)
                (ih i' j' hi' hj' (by omega))

private theorem list_prod_le_mul_of_ne {R : Type*} [CommRing R] (L : List (Ideal R))
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact list_prod_le_mul_of_lt L i j hi hj h
  · rw [mul_comm]
    exact list_prod_le_mul_of_lt L j i hj hi h

private theorem list_prod_le_pow_add {R : Type*} [CommRing R] (m : Ideal R)
    (L : List (Ideal R)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    (b c : ℕ) (hiLePow : (L[i]'hi) ≤ m ^ b) (hcj : (L[j]'hj) ≤ m ^ c) :
    L.prod ≤ m ^ (b + c) := by
  refine le_trans (list_prod_le_mul_of_ne L i j hi hj hij) ?_
  rw [pow_add]
  exact Ideal.mul_mono hiLePow hcj

theorem genericOrder_eq_zero_at_other_component {k : Type u} [Field k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) {D D' : X.IdealSheafData} (hD : D ∈ E) (hD' : D' ∈ E)
    (hNonzero : D ≠ D') {C C' : Set X} (hC : IsSupportComponent D C)
    (hC' : IsSupportComponent D' C') (hmem : hC.isIrreducible.genericPoint ∈ C') :
    genericOrder2 I hC'.isIrreducible = 0 := by
  have hAdmD : IsLocallyCoordinateDivisor p D := isLocallyCoordinateDivisor_of_snc p E hE D hD
  have hAdmDPrime : IsLocallyCoordinateDivisor p D' := isLocallyCoordinateDivisor_of_snc p E hE D' hD'
  have hStalkMonomialD : stalkIdeal (divisorMonomialPart I D) hC.isIrreducible.genericPoint =
      stalkIdeal D hC.isIrreducible.genericPoint ^ genericOrder2 I hC.isIrreducible :=
    stalk_divisorMonomialPart_of_mem p I hAdmD hC hC.generic_point_mem
  have hOrdTransform : stalkIdeal (divisorMonomialPart I D') hC.isIrreducible.genericPoint =
      stalkIdeal D' hC.isIrreducible.genericPoint ^ genericOrder2 I hC'.isIrreducible :=
    stalk_divisorMonomialPart_of_mem p I hAdmDPrime hC' hmem
  have hStalkDLeMax : stalkIdeal D hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal D hC.isIrreducible.genericPoint).mp
      hC.genericPoint_mem_support
  have hStalkDPrimeLeMax : stalkIdeal D' hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal D' hC.isIrreducible.genericPoint).mp
      (hC'.subsetSupport hmem)
  have hStalkMonomialDLe : stalkIdeal (divisorMonomialPart I D) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        genericOrder2 I hC.isIrreducible := by
    rw [hStalkMonomialD]
    exact Ideal.pow_right_mono hStalkDLeMax _
  have hStalkMonomialDPrimeLe : stalkIdeal (divisorMonomialPart I D') hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        genericOrder2 I hC'.isIrreducible := by
    rw [hOrdTransform]
    exact Ideal.pow_right_mono hStalkDPrimeLeMax _
  obtain ⟨i, hi, hiEqD⟩ := List.mem_iff_getElem.mp hD
  obtain ⟨j, hj, hjEqDPrime⟩ := List.mem_iff_getElem.mp hD'
  have hij : i ≠ j := by
    intro h
    apply hNonzero
    subst h
    exact hiEqD.symm.trans hjEqDPrime
  have hiLtMapLen : i < (E.map (fun divisor2 => stalkIdeal (divisorMonomialPart I divisor2)
      hC.isIrreducible.genericPoint)).length := by simpa using hi
  have hBoundaryPos : j < (E.map (fun divisor2 => stalkIdeal (divisorMonomialPart I divisor2)
      hC.isIrreducible.genericPoint)).length := by simpa using hj
  have hgi : (E.map (fun divisor2 => stalkIdeal (divisorMonomialPart I divisor2)
      hC.isIrreducible.genericPoint))[i]'hiLtMapLen =
      stalkIdeal (divisorMonomialPart I D) hC.isIrreducible.genericPoint := by
    simp [hiEqD]
  have hGetEq3 : (E.map (fun divisor2 => stalkIdeal (divisorMonomialPart I divisor2)
      hC.isIrreducible.genericPoint))[j]'hBoundaryPos =
      stalkIdeal (divisorMonomialPart I D') hC.isIrreducible.genericPoint := by
    simp [hjEqDPrime]
  have hTransformLe2 : stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        (genericOrder2 I hC.isIrreducible + genericOrder2 I hC'.isIrreducible) := by
    rw [stalk_monomialPart E I hC.isIrreducible.genericPoint]
    refine list_prod_le_pow_add _ _ i j hiLtMapLen hBoundaryPos hij _ _ ?_ ?_
    · rw [hgi]
      exact hStalkMonomialDLe
    · rw [hGetEq3]
      exact hStalkMonomialDPrimeLe
  have hSplit23 : ((genericOrder2 I hC.isIrreducible +
        genericOrder2 I hC'.isIrreducible : ℕ) : ℕ∞) ≤
      orderAt (monomialPart E I) hC.isIrreducible.genericPoint :=
    (le_order_at_iff_stalk_le_pow (monomialPart E I) hC.isIrreducible.genericPoint
      (genericOrder2 I hC.isIrreducible + genericOrder2 I hC'.isIrreducible)).mpr hTransformLe2
  rw [orderAt_monomialPart_genericPoint p E I hE hI hD hC] at hSplit23
  have hSuccLe6 : genericOrder2 I hC.isIrreducible + genericOrder2 I hC'.isIrreducible ≤
      genericOrder2 I hC.isIrreducible := by exact_mod_cast hSplit23
  omega

private theorem finRange_prod_eq_single {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Ideal R) (j : Fin n) (h : ∀ l : Fin n, l ≠ j → f l = ⊤) :
    ((List.finRange n).map f).prod = f j := by
  rw [← Fin.prod_univ_def]
  refine Finset.prod_eq_single j (fun l _ hl => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
  rw [h l hl, Ideal.one_eq_top]

theorem exponent_eq_genericOrder {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I M N : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : IsLocalMonomial E M U a)
    (j : Fin E.length) {C : Set X} (hC : IsSupportComponent (E.get j) C)
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C) :
    a j = genericOrder2 I hC.isIrreducible := by
  have hD : E.get j ∈ E := by simp
  have hxClosure : x ∈ closure ({hC.isIrreducible.genericPoint} : Set X) := by
    rw [hC.closure_genericPoint_eq]
    exact hxC
  have hGenericMem4 : hC.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, hzMem, hz⟩ := mem_closure_iff.mp hxClosure (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact hzMem
  have hGenMemC : hC.isIrreducible.genericPoint ∈ C := hC.generic_point_mem
  have hAdmJ : IsLocallyCoordinateDivisor p (E.get j) :=
    isLocallyCoordinateDivisor_of_snc p E hE (E.get j) hD
  have hStalkEjLe : stalkIdeal (E.get j) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal (E.get j)
      hC.isIrreducible.genericPoint).mp hC.genericPoint_mem_support
  have hStalkMonomialEj : stalkIdeal (divisorMonomialPart I (E.get j)) hC.isIrreducible.genericPoint =
      stalkIdeal (E.get j) hC.isIrreducible.genericPoint ^
        genericOrder2 I hC.isIrreducible :=
    stalk_divisorMonomialPart_of_mem p I hAdmJ hC hGenMemC
  have hbj : stalkIdeal (divisorMonomialPart I (E.get j)) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        genericOrder2 I hC.isIrreducible := by
    rw [hStalkMonomialEj]
    exact Ideal.pow_right_mono hStalkEjLe _
  have hOrdSeq : stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint =
      (E.map (fun D => stalkIdeal (divisorMonomialPart I D) hC.isIrreducible.genericPoint)).prod :=
    stalk_monomialPart E I hC.isIrreducible.genericPoint
  have hStalkProdEq : orderAt (monomialPart E I) hC.isIrreducible.genericPoint =
      (genericOrder2 I hC.isIrreducible : ℕ∞) :=
    orderAt_monomialPart_genericPoint p E I hE hI hD hC
  have hOtherPowTop : ∀ l : Fin E.length, l ≠ j →
      stalkIdeal (E.get l) hC.isIrreducible.genericPoint ^ a l = ⊤ := by
    intro l hlj
    by_cases hs : hC.isIrreducible.genericPoint ∈ ((E.get l).support : Set X)
    · have haZero : a l = 0 := by
        obtain ⟨C', hC', hGenMemCPrime⟩ :=
          exists_supportComponent_of_mem (E.get l) hC.isIrreducible.genericPoint hs
        have hElMemE : E.get l ∈ E := by simp
        have hAdmL : IsLocallyCoordinateDivisor p (E.get l) :=
          isLocallyCoordinateDivisor_of_snc p E hE (E.get l) hElMemE
        have hle : a l ≤ genericOrder2 I hC'.isIrreducible :=
          exponent_le_genericOrder p E hE hI hsplit U a ha l hC'
            hC.isIrreducible.genericPoint hGenericMem4 hGenMemCPrime
        have hOrdTransL : stalkIdeal (divisorMonomialPart I (E.get l)) hC.isIrreducible.genericPoint =
            stalkIdeal (E.get l) hC.isIrreducible.genericPoint ^
              genericOrder2 I hC'.isIrreducible :=
          stalk_divisorMonomialPart_of_mem p I hAdmL hC' hGenMemCPrime
        have hStalkElLe : stalkIdeal (E.get l) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
          (mem_support_iff_stalk_le_maximal (E.get l)
            hC.isIrreducible.genericPoint).mp hs
        have hbl : stalkIdeal (divisorMonomialPart I (E.get l)) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^ a l := by
          rw [hOrdTransL]
          exact le_trans (Ideal.pow_right_mono hStalkElLe _) (Ideal.pow_le_pow_right hle)
        have hBoundaryPos : (j : ℕ) <
            (E.map (fun D => stalkIdeal (divisorMonomialPart I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have hlLt : (l : ℕ) <
            (E.map (fun D => stalkIdeal (divisorMonomialPart I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have hjNeLVal : (j : ℕ) ≠ (l : ℕ) := by
          intro hValEq2
          apply hlj
          ext
          exact hValEq2.symm
        have hGetEq3 : (E.map (fun D => stalkIdeal (divisorMonomialPart I D)
            hC.isIrreducible.genericPoint))[(j : ℕ)]'hBoundaryPos =
            stalkIdeal (divisorMonomialPart I (E.get j)) hC.isIrreducible.genericPoint := by
          simp
        have hgl : (E.map (fun D => stalkIdeal (divisorMonomialPart I D)
            hC.isIrreducible.genericPoint))[(l : ℕ)]'hlLt =
            stalkIdeal (divisorMonomialPart I (E.get l)) hC.isIrreducible.genericPoint := by
          simp
        have hTransformLe2 : stalkIdeal (monomialPart E I) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
              (genericOrder2 I hC.isIrreducible + a l) := by
          rw [hOrdSeq]
          refine list_prod_le_pow_add _ _ (j : ℕ) (l : ℕ) hBoundaryPos hlLt hjNeLVal _ _ ?_ ?_
          · rw [hGetEq3]
            exact hbj
          · rw [hgl]
            exact hbl
        have hSplit23 : ((genericOrder2 I hC.isIrreducible + a l : ℕ) : ℕ∞) ≤
            orderAt (monomialPart E I) hC.isIrreducible.genericPoint :=
          (le_order_at_iff_stalk_le_pow (monomialPart E I) hC.isIrreducible.genericPoint
            (genericOrder2 I hC.isIrreducible + a l)).mpr hTransformLe2
        rw [hStalkProdEq] at hSplit23
        have hSuccLe6 : genericOrder2 I hC.isIrreducible + a l ≤
            genericOrder2 I hC.isIrreducible := by exact_mod_cast hSplit23
        omega
      rw [haZero, pow_zero, Ideal.one_eq_top]
    · have hstop : stalkIdeal (E.get l) hC.isIrreducible.genericPoint = ⊤ := by
        by_contra hcon
        exact hs ((mem_support_iff_stalk_ne_top (E.get l)
          hC.isIrreducible.genericPoint).mpr hcon)
      rw [hstop, ← Ideal.one_eq_top, one_pow]
  have hStalkEq3 : stalkIdeal M hC.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun i => stalkIdeal (E.get i) hC.isIrreducible.genericPoint ^ a i)).prod :=
    stalkIdeal_eq_prod_of_monomial E M U a ha hC.isIrreducible.genericPoint hGenericMem4
  have hOrdM : stalkIdeal M hC.isIrreducible.genericPoint =
      stalkIdeal (E.get j) hC.isIrreducible.genericPoint ^ a j := by
    rw [hStalkEq3]
    exact finRange_prod_eq_single
      (fun i => stalkIdeal (E.get i) hC.isIrreducible.genericPoint ^ a i) j hOtherPowTop
  have hOrdJ : stalkIdeal (E.get j) hC.isIrreducible.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    generic_stalk_eq_maximal_ideal p (E.get j) hAdmJ hC.isIrreducible
      hC.subsetSupport hC.maximal
  have hMI : orderAt M hC.isIrreducible.genericPoint =
      orderAt I hC.isIrreducible.genericPoint :=
    monomialPart_order_eq_at_component p E hE hI hsplit hD hC
  have hfin : orderAt M hC.isIrreducible.genericPoint ≠ ⊤ := by
    rw [hMI]
    exact orderAt_ne_top_of_no_component I hI hC.isIrreducible.genericPoint
  have hMultEq : orderAt M hC.isIrreducible.genericPoint = (a j : ℕ∞) :=
    orderAt_eq_of_stalk_eq_maxIdeal_pow M hC.isIrreducible.genericPoint (a j)
      (by rw [hOrdM, hOrdJ]) hfin
  have hGenericOrderEq : (genericOrder2 I hC.isIrreducible : ℕ∞) =
      orderAt I hC.isIrreducible.genericPoint := genericOrder_cast_eq hC hI
  have hExponentEq : ((a j : ℕ) : ℕ∞) = ((genericOrder2 I hC.isIrreducible : ℕ) : ℕ∞) := by
    rw [← hMultEq, hMI, ← hGenericOrderEq]
  exact_mod_cast hExponentEq

private theorem finRange_map_get_eq_map {α : Type*} {β : Type*} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun j => g (l.get j)) = l.map g := by
  refine List.ext_getElem (by simp) ?_
  intro n h1 h2
  simp

theorem stalk_monomialPart_eq {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I M N : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N) (x : X) :
    stalkIdeal M x = stalkIdeal (monomialPart E I) x := by
  obtain ⟨U, hxU, a, haU⟩ := hsplit.monomial x
  have hRestrictCond : IsLocalMonomial E M U a := by
    show M.comap U.ι
        = ((List.finRange E.length).map (fun j => (E.get j).comap U.ι ^ a j)).prod
    rw [haU, Fin.prod_univ_def]
  have hStalkPow : ∀ j : Fin E.length,
      stalkIdeal (E.get j) x ^ a j = stalkIdeal (divisorMonomialPart I (E.get j)) x := by
    intro j
    have hmem : E.get j ∈ E := by simp
    by_cases hx : x ∈ ((E.get j).support : Set X)
    · obtain ⟨C, hC, hxC⟩ := exists_supportComponent_of_mem (E.get j) x hx
      have hloc : IsLocallyCoordinateDivisor p (E.get j) :=
        isLocallyCoordinateDivisor_of_snc p E hE (E.get j) hmem
      rw [stalk_divisorMonomialPart_of_mem p I hloc hC hxC,
        exponent_eq_genericOrder p E hE hI hsplit U a hRestrictCond j hC x hxU hxC]
    · have h1 : stalkIdeal (E.get j) x = ⊤ := by
        by_contra hNonzero
        exact hx ((mem_support_iff_stalk_ne_top (E.get j) x).mpr hNonzero)
      rw [stalk_divisorMonomialPart_of_not_mem I (E.get j) hx, h1,
        ← Ideal.one_eq_top, one_pow]
  have hlist : (List.finRange E.length).map (fun j => stalkIdeal (E.get j) x ^ a j)
      = E.map (fun D => stalkIdeal (divisorMonomialPart I D) x) := by
    rw [← finRange_map_get_eq_map E (fun D => stalkIdeal (divisorMonomialPart I D) x)]
    exact List.map_congr_left (fun j _ => hStalkPow j)
  rw [stalkIdeal_eq_prod_of_monomial E M U a hRestrictCond x hxU,
    stalk_monomialPart E I x, hlist]

theorem factorization_monomial_eq {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I M N : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N) :
    M = monomialPart E I := by
  have hStalkEq : ∀ x : X, stalkIdeal M x = stalkIdeal (monomialPart E I) x :=
    fun x => stalk_monomialPart_eq p E hE hI hsplit x
  refine le_antisymm ?_ ?_
  · exact (ideal_sheaf_le_iff_stalk_le M (monomialPart E I)).mpr
      (fun x => le_of_eq (hStalkEq x))
  · exact (ideal_sheaf_le_iff_stalk_le (monomialPart E I) M).mpr
      (fun x => le_of_eq (hStalkEq x).symm)

theorem monomial_factor_locallyPrincipal {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I M N : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N) :
    isEffectiveCartierIdeal M := by
  have h : M = monomialPart E I := factorization_monomial_eq p E hE hI hsplit
  rw [h]
  exact monomialPart_isLocallyPrincipal p E I hE

theorem factorization_residual_eq {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I M N : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N) :
    N = residualPart2 E I := by
  have hM : M = monomialPart E I := factorization_monomial_eq p E hE hI hsplit
  have hF : isEffectiveCartierIdeal (monomialPart E I) :=
    monomialPart_isLocallyPrincipal p E I hE
  have hIM : I ≤ monomialPart E I := by
    rw [← hM, hsplit.eq_mul]
    refine (ideal_sheaf_le_iff_stalk_le _ _).mpr (fun y => ?_)
    rw [stalk_ideal_mul]
    exact Ideal.mul_le_inf.trans inf_le_left
  have hmul : monomialPart E I * N
      = monomialPart E I * residualPart2 E I := by
    rw [residualPart_def, hF.mul_colon_ideal_sheaf_of_le hIM, ← hM]
    exact hsplit.eq_mul.symm
  exact hF.mul_left_cancel2 hmul

theorem boundary_factorization_unique {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I M N M' N' : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N)
    (hFilterSplit : BoundaryFactorization E I M' N') :
    M = M' ∧ N = N' :=
  ⟨(factorization_monomial_eq p E hE hI hsplit).trans
      (factorization_monomial_eq p E hE hI hFilterSplit).symm,
    (factorization_residual_eq p E hE hI hsplit).trans
      (factorization_residual_eq p E hE hI hFilterSplit).symm⟩

theorem boundary_factorization_pair_unique {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) {I M N M' N' : X.IdealSheafData}
    (hI : SupportContainsNoComponent I) (hsplit : BoundaryFactorization E I M N)
    (hFilterSplit : BoundaryFactorization E I M' N') :
    ((M, N) : X.IdealSheafData × X.IdealSheafData) = (M', N') := by
  have hM : M = monomialPart E I := factorization_monomial_eq p E hE hI hsplit
  have hM' : M' = monomialPart E I := factorization_monomial_eq p E hE hI hFilterSplit
  have hN : N = residualPart2 E I := factorization_residual_eq p E hE hI hsplit
  have hN' : N' = residualPart2 E I := factorization_residual_eq p E hE hI hFilterSplit
  rw [hM, hM', hN, hN']

end SchemeGeometry

end
