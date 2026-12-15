/- Reading edition
Proves that over an étale algebra on affine space, coordinate images are injective and
products of coordinates generate radical ideals, by checking linear independence in
cotangent spaces at local rings.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinateIdealsAndRegularParameters
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.R.RegularLocalRingsAndParameterProducts
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

namespace SchemeGeometry

private theorem algebra_map_injective_etale (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    [Nontrivial S] : Function.Injective (algebraMap (affineCoordinateRing k m) S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
    (mem_nonZeroDivisors_of_ne_zero h)
  have h1 : (1 : S) = 0 := by
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [smul_zero, Algebra.smul_def, ha, zero_mul]
  exact one_ne_zero h1

private theorem span_radical_of_local_radical {S : Type u} [CommRing S] (a : S)
    (h : ∀ (Q : Ideal S) [Q.IsPrime],
      (Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S))).IsRadical) :
    (Ideal.span ({a} : Set S)).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  by_contra hxI
  obtain ⟨K, hKMem⟩ : ∃ K : Ideal S, ∀ b : S, b ∈ K ↔ b * x ∈ Ideal.span ({a} : Set S) :=
    ⟨{ carrier := {s : S | s * x ∈ Ideal.span ({a} : Set S)}
       zero_mem' := by
         show (0 : S) * x ∈ Ideal.span ({a} : Set S)
         rw [zero_mul]
         exact Ideal.zero_mem _
       add_mem' := by
         intro b c hb hc
         show (b + c) * x ∈ Ideal.span ({a} : Set S)
         rw [add_mul]
         exact Ideal.add_mem _ hb hc
       smul_mem' := by
         intro c b hb
         show (c • b) * x ∈ Ideal.span ({a} : Set S)
         rw [smul_eq_mul, mul_assoc]
         exact Ideal.mul_mem_left _ c hb },
     fun b => Iff.rfl⟩
  have hKNeTop : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ K := by rw [htop]; exact Submodule.mem_top
    have h2 := (hKMem 1).mp h1
    rw [one_mul] at h2
    exact hxI h2
  obtain ⟨Q, hQMax, hKLeQ⟩ := Ideal.exists_le_maximal K hKNeTop
  have hQp : Q.IsPrime := hQMax.isPrime
  have hLocalQ := h Q
  have hPowMem : (algebraMap S (Localization.AtPrime Q) x) ^ n ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hn
  have hxMemLocal : algebraMap S (Localization.AtPrime Q) x ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) :=
    hLocalQ (Ideal.mem_radical_iff.mpr ⟨n, hPowMem⟩)
  rw [Ideal.map_span, Set.image_singleton] at hxMemLocal
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxMemLocal
  obtain ⟨⟨y, s⟩, hcEq⟩ := IsLocalization.surj (M := Q.primeCompl) c
  have key : algebraMap S (Localization.AtPrime Q) (x * (s : S)) =
      algebraMap S (Localization.AtPrime Q) (a * y) := by
    have h1 : algebraMap S (Localization.AtPrime Q) (x * (s : S))
        = (c * algebraMap S (Localization.AtPrime Q) (s : S)) *
            algebraMap S (Localization.AtPrime Q) a := by
      rw [map_mul, ← hc]; ring
    rw [h1, hcEq, map_mul]; ring
  obtain ⟨denomWitness, hd⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp key
  have hProdMulMem : ((denomWitness : S) * (s : S)) * x ∈ Ideal.span ({a} : Set S) := by
    have heq : ((denomWitness : S) * (s : S)) * x = (denomWitness : S) * (x * (s : S)) := by ring
    rw [heq, hd]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self a))
  have hmem : ((denomWitness : S) * (s : S)) ∈ K := (hKMem _).mpr hProdMulMem
  have hProdMemQ : ((denomWitness : S) * (s : S)) ∈ Q := hKLeQ hmem
  rcases hQp.mem_or_mem hProdMemQ with hMemQ2 | hMemQ2
  · exact denomWitness.2 hMemQ2
  · exact s.2 hMemQ2

theorem coordinate_image_injective (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    [Nontrivial S] : Function.Injective (coordinateImage k m S) := by
  have hinj := algebra_map_injective_etale k m S
  intro i j hij
  have h : (MvPolynomial.X (ULift.up i) : affineCoordinateRing k m)
      = MvPolynomial.X (ULift.up j) := by
    apply hinj
    rw [← coordinate_image_def, ← coordinate_image_def]
    exact hij
  exact congrArg ULift.down (MvPolynomial.X_injective h)

theorem coordinates_cotangent_lin_indep (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (hIndexJ : ∀ j ∈ J, coordinateImage k m S j ∈ q)
    (hCoordMem18 : ∀ j ∈ J, algebraMap S A (coordinateImage k m S j) ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j : { x : Fin m // x ∈ J } =>
          (IsLocalRing.maximalIdeal A).toCotangent
            ⟨algebraMap S A (coordinateImage k m S (j : Fin m)), hCoordMem18 (j : Fin m) j.2⟩ :
        { x : Fin m // x ∈ J } → IsLocalRing.CotangentSpace A) := by
  classical
  have hreg : IsRegularLocalRing A := regular_local_etale_localization k m S q A
  have hnt : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with hs | hs
    · exfalso
      have := hs
      have hOneEqZero : (1 : S) = (0 : S) := Subsingleton.elim _ _
      have hA : (1 : A) = 0 := by
        calc (1 : A) = algebraMap S A 1 := (map_one _).symm
          _ = algebraMap S A 0 := by rw [hOneEqZero]
          _ = 0 := map_zero _
      exact one_ne_zero hA
    · exact hs
  obtain ⟨d, w, hwq, hExtends, hSpanMax, hdim⟩ :=
    exists_parameters_extending_coords k m S q A J hIndexJ
  have hwMaxIdeal : ∀ i, algebraMap S A (w i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← hSpanMax]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin d → IsLocalRing.CotangentSpace A,
      ∀ i, y i = (IsLocalRing.maximalIdeal A).toCotangent ⟨algebraMap S A (w i), hwMaxIdeal i⟩ :=
    ⟨_, fun i => rfl⟩
  have key : ∀ (b : A), b ∈ Ideal.span (Set.range fun i => algebraMap S A (w i)) →
      ∀ (hb : b ∈ IsLocalRing.maximalIdeal A),
        (IsLocalRing.maximalIdeal A).toCotangent ⟨b, hb⟩ ∈
          Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro b hbSpan
    have hb' : b ∈ Submodule.span A (Set.range fun i => algebraMap S A (w i)) := hbSpan
    clear hbSpan
    induction hb' using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        intro hz'
        exact Submodule.subset_span ⟨i, by rw [hy i]⟩
    | zero =>
        intro hz'
        have h0 : (⟨(0 : A), hz'⟩ : IsLocalRing.maximalIdeal A) = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add z z' hz hz' ihz hSpanMem9 =>
        intro hSumMem16
        have hzMem20 : z ∈ IsLocalRing.maximalIdeal A := by rw [← hSpanMax]; exact hz
        have hzMax : z' ∈ IsLocalRing.maximalIdeal A := by rw [← hSpanMax]; exact hz'
        have hsum : (⟨z + z', hSumMem16⟩ : IsLocalRing.maximalIdeal A) = ⟨z, hzMem20⟩ + ⟨z', hzMax⟩ := rfl
        rw [hsum, map_add]
        exact Submodule.add_mem _ (ihz hzMem20) (hSpanMem9 hzMax)
    | smul c z hz ih =>
        intro hSumMem16
        have hzMem20 : z ∈ IsLocalRing.maximalIdeal A := by rw [← hSpanMax]; exact hz
        have hSmulEq : (⟨c • z, hSumMem16⟩ : IsLocalRing.maximalIdeal A) = c • ⟨z, hzMem20⟩ := rfl
        rw [hSmulEq, map_smul, ← IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField A) c]
        exact Submodule.smul_mem _ _ (ih hzMem20)
  have hSpanTop3 : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro v _
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective (IsLocalRing.maximalIdeal A) v
    exact key b (by rw [hSpanMax]; exact hb) hb
  have hcard0 : ((d : ℕ) : WithBot ℕ∞) =
      ((Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) : ℕ) :
        WithBot ℕ∞) :=
    hdim.trans ((IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›).symm
  have hcard : Fintype.card (Fin d) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) := by
    rw [Fintype.card_fin]
    exact_mod_cast hcard0
  have hLinIndep9 : LinearIndependent (IsLocalRing.ResidueField A) y :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hSpanTop3 hcard
  have hIdxExists : ∀ j : { x : Fin m // x ∈ J },
      ∃ i : Fin d, w i = coordinateImage k m S (j : Fin m) := fun j => hExtends (j : Fin m) j.2
  choose f hf using hIdxExists
  have hfinj : Function.Injective f := by
    intro j₁ j₂ hImgEq
    have h1 : coordinateImage k m S (j₁ : Fin m) = coordinateImage k m S (j₂ : Fin m) := by
      rw [← hf j₁, ← hf j₂, hImgEq]
    exact Subtype.ext (coordinate_image_injective k m S h1)
  have hcomp := hLinIndep9.comp f hfinj
  have heq : y ∘ f = fun j : { x : Fin m // x ∈ J } =>
      (IsLocalRing.maximalIdeal A).toCotangent
        ⟨algebraMap S A (coordinateImage k m S (j : Fin m)), hCoordMem18 (j : Fin m) j.2⟩ := by
    funext j
    have h1 : (⟨algebraMap S A (w (f j)), hwMaxIdeal (f j)⟩ : IsLocalRing.maximalIdeal A)
        = ⟨algebraMap S A (coordinateImage k m S (j : Fin m)), hCoordMem18 (j : Fin m) j.2⟩ :=
      Subtype.ext (congrArg (algebraMap S A) (hf j))
    show y (f j) = _
    rw [hy (f j)]
    exact congrArg _ h1
  rw [← heq]
  exact hcomp

theorem local_coordinate_product_radical (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (hIndexJ : ∀ j ∈ J, coordinateImage k m S j ∈ q) :
    (Ideal.span ({∏ j ∈ J, algebraMap S A (coordinateImage k m S j)} : Set A)).IsRadical := by
  classical
  have hreg : IsRegularLocalRing A := regular_local_etale_localization k m S q A
  have hCoordMem18 : ∀ j ∈ J, algebraMap S A (coordinateImage k m S j) ∈ IsLocalRing.maximalIdeal A := by
    intro j hj
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q
      (coordinateImage k m S j)).mpr (hIndexJ j hj)
  have hli := coordinates_cotangent_lin_indep k m S q A J hIndexJ hCoordMem18
  have hRegular := _root_.IsRegularLocalRing.span_prod_is_radical
    (fun j : { x : Fin m // x ∈ J } => algebraMap S A (coordinateImage k m S (j : Fin m)))
    (fun j => hCoordMem18 (j : Fin m) j.2) hli
  rw [← Finset.prod_coe_sort J (fun j => algebraMap S A (coordinateImage k m S j))]
  exact hRegular

theorem map_coordinate_product_radical (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (T : Finset (Fin m)) :
    (Ideal.map (algebraMap S A)
      (Ideal.span ({∏ j ∈ T, coordinateImage k m S j} : Set S))).IsRadical := by
  classical
  obtain ⟨J, hJDef⟩ : ∃ J : Finset (Fin m),
      J = T.filter (fun j => coordinateImage k m S j ∈ q) := ⟨_, rfl⟩
  have hJSub : J ⊆ T := by rw [hJDef]; exact Finset.filter_subset _ _
  have hIndexJ : ∀ j ∈ J, coordinateImage k m S j ∈ q := by
    intro j hj
    rw [hJDef] at hj
    exact (Finset.mem_filter.mp hj).2
  have hunit : IsUnit (∏ j ∈ T \ J, algebraMap S A (coordinateImage k m S j)) := by
    refine Finset.prod_induction _ _ (fun u v hu hv => hu.mul hv) isUnit_one ?_
    intro j hj
    have h1 := Finset.mem_sdiff.mp hj
    have hj' : coordinateImage k m S j ∉ q := by
      intro hmem
      exact h1.2 (by rw [hJDef]; exact Finset.mem_filter.mpr ⟨h1.1, hmem⟩)
    exact IsLocalization.map_units A (⟨coordinateImage k m S j, hj'⟩ : q.primeCompl)
  have hsplit : ∏ j ∈ T, algebraMap S A (coordinateImage k m S j)
      = (∏ j ∈ T \ J, algebraMap S A (coordinateImage k m S j)) *
        ∏ j ∈ J, algebraMap S A (coordinateImage k m S j) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hJSub]
  rw [Ideal.map_span, Set.image_singleton, map_prod, hsplit,
    Ideal.span_singleton_mul_left_unit hunit _]
  exact local_coordinate_product_radical k m S q A J hIndexJ

theorem coordinate_product_span_radical (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (T : Finset (Fin m)) :
    (Ideal.span ({∏ j ∈ T, coordinateImage k m S j} : Set S)).IsRadical := by
  refine span_radical_of_local_radical (∏ j ∈ T, coordinateImage k m S j) ?_
  intro Q hQ
  have : Q.IsPrime := hQ
  exact map_coordinate_product_radical k m S Q (Localization.AtPrime Q) T

theorem quotient_coordinate_product_reduced (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (T : Finset (Fin m)) :
    IsReduced (S ⧸ Ideal.span ({∏ j ∈ T, coordinateImage k m S j} : Set S)) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (coordinate_product_span_radical k m S T)

end SchemeGeometry
