/- Reading edition
Bounds absolute values of sums, products and multiples under archimedean and ultrametric
places, converts torsion abscissa bounds into local bounds on the isogeny invariants, and
combines them into logarithmic height bounds.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.V.HeightBoundAssembly3

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma eval_legendre_cubic (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma eval_derivative_legendre2 (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * alpha_vanishes_on_grade_two l * x + l := by
  simp [f, alpha_vanishes_on_grade_two, derivative_mul]
  ring

lemma ncard_nonzero_le_card (l : F) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    (nonzeroSubgroupPoints l C).ncard ≤ ord2 l C := by
  unfold ord2
  calc (nonzeroSubgroupPoints l C).ncard ≤ (C : Set (CellSide l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma nonzeroPoints_finite (l : F) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    (nonzeroSubgroupPoints l C).Finite :=
  (Set.toFinite (C : Set (CellSide l).toAffine.Point)).sdiff

lemma valuation_order_prime_pos (l : F) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] : 0 < ord2 l C :=
  Nat.card_pos

lemma card_smul_eq_zero (l : F) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C]
    {T : (CellSide l).toAffine.Point} (hT : T ∈ C) : ord2 l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma abv_finsum_le_card_mul (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma abv_finsum_le_of_ultrametric (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma abv_add_le_of_ultrametric (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma abv_sub_le_of_ultrametric (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact abv_add_le_of_ultrametric w hna ha (by rwa [AbsoluteValue.map_neg])

lemma abv_mul_le_mul (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma abs_pow_le_max_pow_one (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma abv_ofNat_mul_le (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma abv_natCast_mul_le (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def TorsionXValuationBound : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation SampleDomain Γ₀) (l : SampleDomain), l ≠ 0 → l ≠ 1 →
    ∀ (T : (CellSide l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (xc T) * v (n : SampleDomain) ^ 2 ≤ max 1 (v l)

def TorsionXComplexNormBound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (CellSide l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖xc T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section PrimeUnder

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def finitePlaceValuation (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma finitePlaceValuation_apply (w : FinitePlace F) (x : F) : ((finitePlaceValuation w x : NNReal) : ℝ) = w x := rfl

lemma finitePlace_torsion_x_bound (hC : TorsionXValuationBound) (w : FinitePlace F) {l : F} (hLowerBound : l ≠ 0) (hLamBound2 : l ≠ 1)
    {T : (CellSide l).toAffine.Point} {n : ℕ} (hn : 0 < n) (hnScale : n • T = 0) (hT : T ≠ 0) :
    w (xc T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (finitePlaceValuation w) l hLowerBound hLamBound2 T n hn hnScale hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, finitePlaceValuation_apply] at h
  exact h

lemma approximable_of_good_approx {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, xc T' = xc T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma point_x_map_self (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (CellSide l).toAffine.Point) : xc (quarterMin l L T) = algebraMap F L (xc T) := by
  cases T with
  | zero => simp [xc, quarterMin]; rfl
  | some x y h => rfl

lemma baseChange_ne_zero (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (CellSide l).toAffine.Point} (hT : T ≠ 0) : quarterMin l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma infinitePlace_torsion_x_bound (hC : TorsionXComplexNormBound) (w : InfinitePlace F) {l : F} (hLowerBound : l ≠ 0) (hLamBound2 : l ≠ 1)
    {T : (CellSide l).toAffine.Point} {n : ℕ} (hn : 0 < n) (hnScale : n • T = 0) (hT : T ≠ 0) :
    w (xc T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (CellSide l).baseChange ℂ = CellSide (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, CellSide, alpha_vanishes_on_grade_two,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := approximable_of_good_approx hE (quarterMin l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr hLowerBound
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply hLamBound2
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • quarterMin l ℂ T = 0 := by rw [← map_nsmul, hnScale, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (baseChange_ne_zero l ℂ hT))
  rw [hx', point_x_map_self, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end PrimeUnder

section matchesCoords

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (CellSide l).toAffine.Point)

lemma projection_eq_smul_translate_theta (hn : (ord2 l C : F) ≠ 0) :
    P l C = (alpha_vanishes_on_grade_two l - 3 * hStab2 l C) * (3 * (ord2 l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma exists_smul_translate_theta (hn : (ord2 l C : F) ≠ 0) :
    Q l C = (alpha_vanishes_on_grade_two l ^ 2 - 3 * (l - 5 * zilber_pink_main l C)) * ((3 * (ord2 l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma radius_eq (hn : (ord2 l C : F) ≠ 0) :
    R l C = (2 * alpha_vanishes_on_grade_two l ^ 3 - 9 * (alpha_vanishes_on_grade_two l * (l - 5 * zilber_pink_main l C)) -
        27 * (4 * (alpha_vanishes_on_grade_two l * zilber_pink_main l C) + 7 * special_closure_of_analytic_curve l C)) * (6 * (ord2 l C : F))⁻¹ *
        ((3 * (ord2 l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end matchesCoords

section PeriodBounds2

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma ultrametric_bounds_PQR (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ nonzeroSubgroupPoints l C, w (xc T) ≤ X)
    (hTriple5 : w ((3 * (ord2 l C : F))⁻¹) ≤ ι) (hNormSixLe : w ((6 * (ord2 l C : F))⁻¹) ≤ ι)
    (hnNonneg : (ord2 l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have hXZero : 0 ≤ X := by linarith
  have hWidthBound : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have haAux6 : w (alpha_vanishes_on_grade_two l) ≤ X := by
    unfold alpha_vanishes_on_grade_two
    rw [AbsoluteValue.map_neg]
    exact abv_add_le_of_ultrametric w hna hWidthBound hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ nonzeroSubgroupPoints l C, w ((derivative (f l)).eval (xc T)) ≤ X ^ 2 := by
    intro T hT
    have hxScale := hx T hT
    rw [eval_derivative_legendre2]
    refine abv_add_le_of_ultrametric w hna (abv_add_le_of_ultrametric w hna ?_ ?_) (hl.trans hX2)
    · exact abv_ofNat_mul_le w hint 3 (abs_pow_le_max_pow_one w hxScale 2)
    · exact (abv_mul_le_mul w (abv_ofNat_mul_le w hint 2 haAux6) hxScale hXZero).trans_eq (by ring)
  have hf : ∀ T ∈ nonzeroSubgroupPoints l C, w ((f l).eval (xc T)) ≤ X ^ 3 := by
    intro T hT
    have hxScale := hx T hT
    rw [eval_legendre_cubic]
    exact (abv_mul_le_mul w (abv_mul_le_mul w hxScale (abv_sub_le_of_ultrametric w hna hxScale hWidthBound) hXZero) (abv_sub_le_of_ultrametric w hna hxScale hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ nonzeroSubgroupPoints l C,
      w (2 * (f l).eval (xc T) + xc T * (derivative (f l)).eval (xc T)) ≤ X ^ 3 := by
    intro T hT
    refine abv_add_le_of_ultrametric w hna (abv_ofNat_mul_le w hint 2 (hf T hT)) ?_
    exact (abv_mul_le_mul w (hx T hT) (hf' T hT) hXZero).trans_eq (by ring)
  have hsx : w (hStab2 l C) ≤ X := abv_finsum_le_of_ultrametric w hna (nonzeroPoints_finite l C) _ X hXZero hx
  have htLower : w (zilber_pink_main l C) ≤ X ^ 2 :=
    abv_finsum_le_of_ultrametric w hna (nonzeroPoints_finite l C) _ _ (by positivity) hf'
  have hSq : w (special_closure_of_analytic_curve l C) ≤ X ^ 3 :=
    abv_finsum_le_of_ultrametric w hna (nonzeroPoints_finite l C) _ _ (by positivity) ht
  have hLogBound10 : w (l - 5 * zilber_pink_main l C) ≤ X ^ 2 := abv_sub_le_of_ultrametric w hna (hl.trans hX2) (abv_ofNat_mul_le w hint 5 htLower)
  refine ⟨?_, ?_, ?_⟩
  · rw [projection_eq_smul_translate_theta l C hnNonneg]
    refine abv_add_le_of_ultrametric w hna (abv_mul_le_mul w (abv_sub_le_of_ultrametric w hna haAux6 (abv_ofNat_mul_le w hint 3 hsx)) hTriple5 hXZero) ?_
    exact hl.trans (le_mul_of_one_le_right hXZero hι)
  · rw [exists_smul_translate_theta l C hnNonneg]
    exact abv_mul_le_mul w (abv_sub_le_of_ultrametric w hna (abs_pow_le_max_pow_one w haAux6 2) (abv_ofNat_mul_le w hint 3 hLogBound10))
      (abs_pow_le_max_pow_one w hTriple5 2) (by positivity)
  · rw [radius_eq l C hnNonneg]
    have e1 : w (2 * alpha_vanishes_on_grade_two l ^ 3) ≤ X ^ 3 := abv_ofNat_mul_le w hint 2 (abs_pow_le_max_pow_one w haAux6 3)
    have e2 : w (9 * (alpha_vanishes_on_grade_two l * (l - 5 * zilber_pink_main l C))) ≤ X ^ 3 :=
      abv_ofNat_mul_le w hint 9 ((abv_mul_le_mul w haAux6 hLogBound10 hXZero).trans_eq (by ring))
    have e3 : w (27 * (4 * (alpha_vanishes_on_grade_two l * zilber_pink_main l C) + 7 * special_closure_of_analytic_curve l C)) ≤ X ^ 3 :=
      abv_ofNat_mul_le w hint 27 (abv_add_le_of_ultrametric w hna (abv_ofNat_mul_le w hint 4
        ((abv_mul_le_mul w haAux6 htLower hXZero).trans_eq (by ring))) (abv_ofNat_mul_le w hint 7 hSq))
    have hA := abv_sub_le_of_ultrametric w hna (abv_sub_le_of_ultrametric w hna e1 e2) e3
    exact (abv_mul_le_mul w (abv_mul_le_mul w hA hNormSixLe (by positivity)) (abs_pow_le_max_pow_one w hTriple5 2)
      (by positivity)).trans_eq (by ring)

end PeriodBounds2

section PowerEstimates2

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma abv_ofNat_mul_eq (w : AbsoluteValue F ℝ) (hEstimate20 : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, hEstimate20]

lemma abv_sub_le_add (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma archimedean_bounds_PQR (w : AbsoluteValue F ℝ) (hEstimate20 : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ nonzeroSubgroupPoints l C, w (xc T) ≤ X) (hnNonneg : (ord2 l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (ord2 l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (valuation_order_prime_pos l C)
  have hXZero : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hCubeMono : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hXSqLeMul : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have hXCubeLeMul : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have hNSetAux : w (ord2 l C : F) = N := hEstimate20 _
  have hcard : ((nonzeroSubgroupPoints l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_nonzero_le_card l C
  have hsum : ∀ (g : (CellSide l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ nonzeroSubgroupPoints l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g T) ≤ N * B := fun g B hB h =>
    (abv_finsum_le_card_mul w (nonzeroPoints_finite l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have haAux6 : w (alpha_vanishes_on_grade_two l) ≤ 2 * X := by
    unfold alpha_vanishes_on_grade_two
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ nonzeroSubgroupPoints l C, w ((derivative (f l)).eval (xc T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have hxScale := hx T hT
    rw [eval_derivative_legendre2]
    have e1 := w.add_le (3 * xc T ^ 2 + 2 * alpha_vanishes_on_grade_two l * xc T) l
    have e2 := w.add_le (3 * xc T ^ 2) (2 * alpha_vanishes_on_grade_two l * xc T)
    rw [abv_ofNat_mul_eq w hEstimate20 3, map_mul, abv_ofNat_mul_eq w hEstimate20 2, map_pow] at e2
    have p1 : w (xc T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxScale 2
    have p2 : w (alpha_vanishes_on_grade_two l) * w (xc T) ≤ (2 * X) * X := mul_le_mul haAux6 hxScale (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ nonzeroSubgroupPoints l C, w ((f l).eval (xc T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have hxScale := hx T hT
    rw [eval_legendre_cubic]
    have hFirstProduct : w (xc T - 1) ≤ 2 * X := by
      have := abv_sub_le_add w (xc T) 1
      rw [map_one] at this
      linarith
    have hSecondProduct : w (xc T - l) ≤ 2 * X := by
      have := abv_sub_le_add w (xc T) l
      linarith
    exact (abv_mul_le_mul w (abv_mul_le_mul w hxScale hFirstProduct hXZero) hSecondProduct (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ nonzeroSubgroupPoints l C,
      w (2 * (f l).eval (xc T) + xc T * (derivative (f l)).eval (xc T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (xc T)) (xc T * (derivative (f l)).eval (xc T))
    rw [abv_ofNat_mul_eq w hEstimate20 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) hXZero
    have := hf T hT
    nlinarith
  have hsx : w (hStab2 l C) ≤ N * X := hsum _ X hXZero hx
  have htLower : w (zilber_pink_main l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have hSq : w (special_closure_of_analytic_curve l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (ord2 l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, abv_ofNat_mul_eq w hEstimate20 3, hNSetAux]
  have h6 : w ((6 * (ord2 l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, abv_ofNat_mul_eq w hEstimate20 6, hNSetAux]
  have hLogBound10 : w (l - 5 * zilber_pink_main l C) ≤ X + 40 * N * X ^ 2 := by
    have := abv_sub_le_add w l (5 * zilber_pink_main l C)
    rw [abv_ofNat_mul_eq w hEstimate20 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [projection_eq_smul_translate_theta l C hnNonneg]
    have e1 := w.add_le ((alpha_vanishes_on_grade_two l - 3 * hStab2 l C) * (3 * (ord2 l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := abv_sub_le_add w (alpha_vanishes_on_grade_two l) (3 * hStab2 l C)
    rw [abv_ofNat_mul_eq w hEstimate20 3] at e2
    have e3 : w (alpha_vanishes_on_grade_two l - 3 * hStab2 l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [exists_smul_translate_theta l C hnNonneg, map_mul, map_pow, h3]
    have e1 := abv_sub_le_add w (alpha_vanishes_on_grade_two l ^ 2) (3 * (l - 5 * zilber_pink_main l C))
    rw [abv_ofNat_mul_eq w hEstimate20 3, map_pow] at e1
    have p1 : w (alpha_vanishes_on_grade_two l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) haAux6 2
    have e2 : w (alpha_vanishes_on_grade_two l ^ 2 - 3 * (l - 5 * zilber_pink_main l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have e3 : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := e3
  · rw [radius_eq l C hnNonneg, map_mul, map_mul, map_pow, h3, h6]
    have e1 := abv_sub_le_add w (2 * alpha_vanishes_on_grade_two l ^ 3 - 9 * (alpha_vanishes_on_grade_two l * (l - 5 * zilber_pink_main l C)))
      (27 * (4 * (alpha_vanishes_on_grade_two l * zilber_pink_main l C) + 7 * special_closure_of_analytic_curve l C))
    have e2 := abv_sub_le_add w (2 * alpha_vanishes_on_grade_two l ^ 3) (9 * (alpha_vanishes_on_grade_two l * (l - 5 * zilber_pink_main l C)))
    have e3 := w.add_le (4 * (alpha_vanishes_on_grade_two l * zilber_pink_main l C)) (7 * special_closure_of_analytic_curve l C)
    rw [abv_ofNat_mul_eq w hEstimate20 27] at e1
    rw [abv_ofNat_mul_eq w hEstimate20 2, abv_ofNat_mul_eq w hEstimate20 9, map_pow, map_mul] at e2
    rw [abv_ofNat_mul_eq w hEstimate20 4, abv_ofNat_mul_eq w hEstimate20 7, map_mul] at e3
    have p1 : w (alpha_vanishes_on_grade_two l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) haAux6 3
    have p2 : w (alpha_vanishes_on_grade_two l) * w (l - 5 * zilber_pink_main l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul haAux6 hLogBound10 (w.nonneg _) (by positivity)
    have hStep16 : w (alpha_vanishes_on_grade_two l) * w (zilber_pink_main l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul haAux6 htLower (w.nonneg _) (by positivity)
    have hEstimate12 : w (2 * alpha_vanishes_on_grade_two l ^ 3 - 9 * (alpha_vanishes_on_grade_two l * (l - 5 * zilber_pink_main l C)) -
        27 * (4 * (alpha_vanishes_on_grade_two l * zilber_pink_main l C) + 7 * special_closure_of_analytic_curve l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have hRelBound : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := hRelBound

end PowerEstimates2

section ValuationBounds2

lemma half_log_two_add_four_log_six_le (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (hKBound5 : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hSixteenLe : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [hSixteenLe]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul hKBound5 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma log_mul_pow_le_sixteen_log_two_mul (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (hKBound5 : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hSixteenLe : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [hSixteenLe]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul hKBound5 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma finitePlace_natCast_le_one2 (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using CyclicIsogenyBounds.G.HeightEstimates12.finitePlace_intCast_le_one v (k : ℤ)

lemma logHeight_a_le (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have hLogFour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hLogFour]
  linarith

theorem coordinate_height_of_torsion_bounds (hStd : TorsionXValuationBound) (hCAux : TorsionXComplexNormBound) : SubgroupCoordinateHeightBound := by
  intro F _ _ _ l hLowerBound hLamBound2 C _
  have hn : 0 < ord2 l C := valuation_order_prime_pos l C
  have hnNonneg : (ord2 l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (ord2 l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (ord2 l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (ord2 l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * ord2 l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * ord2 l C : ℕ) : F) = 6 * (ord2 l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (ord2 l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (ord2 l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) hnNonneg)
    have hnpos : 0 < v (ord2 l C : F) := FinitePlace.pos_iff.mpr hnNonneg
    have hValPos9 : 0 < v (3 * (ord2 l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) hnNonneg)
    have hOneLeInv : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := finitePlace_natCast_le_one2 v (6 * ord2 l C)
      push_cast at this
      exact this
    have hValSixLeThree : v (6 * (ord2 l C : F)) ≤ v (3 * (ord2 l C : F)) := by
      rw [show (6 : F) * (ord2 l C : F) = 2 * (3 * (ord2 l C : F)) by ring, map_mul]
      have := finitePlace_natCast_le_one2 v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (ord2 l C : F))]
    have hValSixLe : v (6 * (ord2 l C : F)) ≤ v (ord2 l C : F) := by
      rw [map_mul]
      have := finitePlace_natCast_le_one2 v 6
      push_cast at this
      nlinarith [v.val.nonneg (ord2 l C : F)]
    have hTriple5 : v ((3 * (ord2 l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos hValSixLeThree
    have hNormSixLe : v ((6 * (ord2 l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have hNatInv : (v (ord2 l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos hValSixLe
    have hx : ∀ T ∈ nonzeroSubgroupPoints l C, v (xc T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := finitePlace_torsion_x_bound hStd v hLowerBound hLamBound2 hn (card_smul_eq_zero l C hT.1) hT.2
      have h2 : v (xc T) ≤ m * ((v (ord2 l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hNatInv 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hOneLeInv)
    obtain ⟨hP, hQ, hR⟩ := ultrametric_bounds_PQR v.val (fun x y => v.add_le x y) (finitePlace_natCast_le_one2 v) l C (m * ι ^ 2) ι
      hX hOneLeInv (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeInv))) hx hTriple5 hNormSixLe hnNonneg
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ hOneLeInv hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (ord2 l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with hdStep
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hdStep]; nlinarith
    have hx : ∀ T ∈ nonzeroSubgroupPoints l C, v (xc T) ≤ X := fun T hT =>
      infinitePlace_torsion_x_bound hCAux v hLowerBound hLamBound2 hn (card_smul_eq_zero l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := archimedean_bounds_PQR v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [hdStep]; nlinarith)) hx hnNonneg
    have hNLe4 : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have hCubeLe : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have hExpFactor : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab hbSq
      rw [hc]
      have h1 := hNLe4 a hab
      have h2 := hCubeLe b hbSq
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (hExpFactor 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (hExpFactor 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [hdStep]; ring).trans
        (hExpFactor 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [hdStep]; ring).trans
        (hExpFactor 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [hdStep]; ring).trans
        (hExpFactor 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := CyclicIsogenyBounds.G.height_bound_from_local_estimates2 F (Fin 5) y l 3 9 (6 * ord2 l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set hWidth : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with hOrderWSixP
  have e1 : subgroupHeightCoordinates l C = u * hWidth := by
    funext i; fin_cases i <;> simp [subgroupHeightCoordinates, hu, hOrderWSixP]
  have e2 : hWidth = CyclicIsogenyBounds.G.prependOne y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [hOrderWSixP, hy, CyclicIsogenyBounds.G.prependOne, finSuccEquiv] <;> rfl
  have e3 : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (subgroupHeightCoordinates l C) ≤ logHeight₁ (a l) + logHeight (CyclicIsogenyBounds.G.prependOne y) := by
    rw [e1]
    refine (logHeight_mul_le u hWidth).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [e3, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := logHeight_a_le l
  have hb1 := CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hPowDvdPow : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (ord2 l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact half_log_two_add_four_log_six_le (ord2 l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * ord2 l C : ℕ) : ℝ)) = 6 * (ord2 l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ hPowDvdPow]
  have hm := mul_le_mul_of_nonneg_left hL hPowDvdPow.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end ValuationBounds2

def TorusConjugateFormula : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [CharZero SampleDomain] [DecidableEq SampleDomain] (l : SampleDomain) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C], falseTaggedIndex l hl ∉ C →
      indicatorWeight l C = (ord2 l C : SampleDomain) * l +
        ∑ᶠ T ∈ nonzeroSubgroupPoints l C, (2 * alpha_vanishes_on_grade_two l * xc (T + falseTaggedIndex l hl) + 3 * xc (T + falseTaggedIndex l hl) ^ 2)

section IndexRelations

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma twoTorsion_add_self (l : F) (hl : l ≠ 0) : falseTaggedIndex l hl + falseTaggedIndex l hl = 0 := by
  unfold falseTaggedIndex
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, CellSide])

theorem product_height_of_torsion_bounds (hStd : TorsionXValuationBound) (hCAux : TorsionXComplexNormBound) (hSixLe : TorusConjugateFormula) : SubgroupProductHeightBound := by
  intro F _ _ _ l hl hLamBound2 C _ he0
  have hn : 0 < ord2 l C := valuation_order_prime_pos l C
  have hnNonneg : (ord2 l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (ord2 l C : ℝ) := Nat.one_le_cast.mpr hn
  have hExpMul := twoTorsion_add_self l hl
  have hNegEqSelf : -falseTaggedIndex l hl = falseTaggedIndex l hl := neg_eq_of_add_eq_zero_right hExpMul
  have hS : ∀ T ∈ nonzeroSubgroupPoints l C, (2 * ord2 l C) • (T + falseTaggedIndex l hl) = 0 ∧ T + falseTaggedIndex l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, card_smul_eq_zero l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, hExpMul, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [hNegEqSelf] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * ord2 l C := by omega
  have hZeroOff := hSixLe F l hl hLamBound2 C he0
  set y : Fin 1 → F := ![indicatorWeight l C] with hy
  set c : ℝ := 28800 * (ord2 l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (ord2 l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * ord2 l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * ord2 l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * ord2 l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have hOneLeInv : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact finitePlace_natCast_le_one2 v _
    have hXZero : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hOneLeInv)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have hLogX2 : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeInv))
    have hx : ∀ T ∈ nonzeroSubgroupPoints l C, v (xc (T + falseTaggedIndex l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := finitePlace_torsion_x_bound hStd v hl hLamBound2 h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have hWidthBound : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have haAux6 : v.val (alpha_vanishes_on_grade_two l) ≤ m * ι ^ 2 := by
      unfold alpha_vanishes_on_grade_two
      rw [AbsoluteValue.map_neg]
      exact abv_add_le_of_ultrametric v.val hna hWidthBound hLogX2
    fin_cases i
    show v (indicatorWeight l C) ≤ _
    rw [hZeroOff]
    refine (abv_add_le_of_ultrametric v.val hna (abv_natCast_mul_le v.val (finitePlace_natCast_le_one2 v) _ (hLogX2.trans hX2))
      (abv_finsum_le_of_ultrametric v.val hna (nonzeroPoints_finite l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact abv_add_le_of_ultrametric v.val hna ((abv_mul_le_mul v.val (abv_ofNat_mul_le v.val (finitePlace_natCast_le_one2 v) 2 haAux6) (hx T hT)
      hXZero).trans_eq (by ring)) (abv_ofNat_mul_le v.val (finitePlace_natCast_le_one2 v) 3 (abs_pow_le_max_pow_one v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (ord2 l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with hdStep
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hdStep]; nlinarith
    have hXZero : 0 ≤ X := by linarith
    have hLogX2 : v l ≤ X := hlm.trans (by rw [hdStep]; nlinarith)
    have hx : ∀ T ∈ nonzeroSubgroupPoints l C, v (xc (T + falseTaggedIndex l hl)) ≤ X := by
      intro T hT
      have h := infinitePlace_torsion_x_bound hCAux v hl hLamBound2 h2n (hS T hT).1 (hS T hT).2
      rw [hdStep, hN]
      push_cast at h
      linarith
    have hEstimate20 : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have haAux6 : v.val (alpha_vanishes_on_grade_two l) ≤ 2 * X := by
      unfold alpha_vanishes_on_grade_two
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := hLogX2
      linarith
    have hPointwise : ∀ T ∈ nonzeroSubgroupPoints l C,
        v.val (2 * alpha_vanishes_on_grade_two l * xc (T + falseTaggedIndex l hl) + 3 * xc (T + falseTaggedIndex l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * alpha_vanishes_on_grade_two l * xc (T + falseTaggedIndex l hl)) (3 * xc (T + falseTaggedIndex l hl) ^ 2)
      rw [map_mul, abv_ofNat_mul_eq v.val hEstimate20 2, abv_ofNat_mul_eq v.val hEstimate20 3, map_pow] at e
      have hxScale : v.val (xc (T + falseTaggedIndex l hl)) ≤ X := hx T hT
      have p1 : v.val (xc (T + falseTaggedIndex l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) hxScale 2
      have p2 : v.val (alpha_vanishes_on_grade_two l) * v.val (xc (T + falseTaggedIndex l hl)) ≤ 2 * X * X :=
        mul_le_mul haAux6 hxScale (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((nonzeroSubgroupPoints l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_nonzero_le_card l C
    have hsum := (abv_finsum_le_card_mul v.val (nonzeroPoints_finite l C) _ _ hPointwise).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (indicatorWeight l C) ≤ _
    rw [hZeroOff]
    have e := v.val.add_le ((ord2 l C : F) * l)
      (∑ᶠ T ∈ nonzeroSubgroupPoints l C, (2 * alpha_vanishes_on_grade_two l * xc (T + falseTaggedIndex l hl) + 3 * xc (T + falseTaggedIndex l hl) ^ 2))
    rw [map_mul, hEstimate20] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left hLogX2 (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have hStep16 : 8 * N * X ^ 2 = c * m ^ 2 := by rw [hdStep, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := CyclicIsogenyBounds.G.height_bound_from_local_estimates2 F (Fin 1) y l 2 4 (2 * ord2 l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (indicatorWeight l C) ≤ logHeight (CyclicIsogenyBounds.G.prependOne y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![indicatorWeight l C, 1] = CyclicIsogenyBounds.G.prependOne y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine F (indicatorWeight l C)
  have hbl := CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hPowDvdPow : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (ord2 l C : ℝ)) := by
    rw [hc]
    exact log_mul_pow_le_sixteen_log_two_mul (ord2 l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * ord2 l C : ℕ) : ℝ)) = 2 * (ord2 l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL hPowDvdPow.le
  apply le_of_mul_le_mul_left _ hPowDvdPow
  nlinarith [h1, hG, hm]

end IndexRelations

end

end CyclicIsogenyBounds.V.HeightBoundAssembly3
