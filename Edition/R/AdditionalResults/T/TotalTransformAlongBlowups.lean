/- Reading edition
Defines the iterated total transform of an ideal sheaf along a blowup sequence and shows
that, when centers avoid it, strict transforms of products factor and smooth divisor
conditions persist.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.D.DisjointDivisorsAndStrictTransforms
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace TotalTransform

def totalTransform {X : Scheme.{u}} (d : BlowupSequenceData X) (B : (d.obj 0).IdealSheafData) (t : ℕ) :
    (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) B
    (fun n ih => ih.comap (d.map n)) t

@[simp]
theorem totalTransform_zero {X : Scheme.{u}} (d : BlowupSequenceData X) (B : (d.obj 0).IdealSheafData) :
    totalTransform d B 0 = B := rfl

@[simp]
theorem totalTransform_succ {X : Scheme.{u}} (d : BlowupSequenceData X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) : totalTransform d B (t + 1) = (totalTransform d B t).comap (d.map t) := rfl

theorem strictTransform_support_subset_preimage {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (π : Y' ⟶ Y) (Z D : Y.IdealSheafData) :
    ((strictTransformIdeal π Z D).support : Set Y') ⊆ ⇑π.base ⁻¹' (D.support : Set Y) := by
  have h2 : (((D.comap π).support : Closeds Y') : Set Y') = ⇑π.base ⁻¹' (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hClosed : IsClosed (((D.comap π).support : Closeds Y') : Set Y') :=
    (D.comap π).support.2
  rw [strict_support_eq_closure_diff π Z D, ← h2]
  exact closure_minimal Set.sdiff_subset hClosed

theorem totalTransform_smooth_divisor_of_disjoint {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : BlowupSequenceData X) (L : ℕ) (hL : L ≤ d.length)
    (hSmooth31 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (BlowupSequenceData.proj d t ≫ p))
    (B₀ : (d.obj 0).IdealSheafData)
    (hB₀ : IsSmoothEffectiveCartierDivisor (BlowupSequenceData.proj d 0 ≫ p) B₀)
    (hDisjoint27 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((totalTransform d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → IsSmoothEffectiveCartierDivisor (BlowupSequenceData.proj d t ≫ p) (totalTransform d B₀ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hB₀
  | succ n ih =>
    intro hn
    have hnLt2 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt hnLt2
    have h1 : AlgebraicGeometry.Smooth (BlowupSequenceData.proj d n ≫ p) := hSmooth31 n hnle
    have hcomp : BlowupSequenceData.proj d (n + 1) ≫ p = d.map n ≫ BlowupSequenceData.proj d n ≫ p := by
      rw [BlowupSequenceData.proj_succ, Category.assoc]
    have h2 : AlgebraicGeometry.Smooth (d.map n ≫ BlowupSequenceData.proj d n ≫ p) := by
      rw [← hcomp]
      exact hSmooth31 (n + 1) hn
    have hbl : isBlowup (d.map n) (d.center n) := d.stepSpec n (lt_of_lt_of_le hnLt2 hL)
    have hres := smooth_cartier_comap_of_disjoint (BlowupSequenceData.proj d n ≫ p) (d.map n)
      (d.center n) (totalTransform d B₀ n) hbl (ih hnle) (hDisjoint27 n hnLt2)
    rw [totalTransform_succ, hcomp]
    exact hres

theorem strict_eq_mul_total_and_disjoint {X : Scheme.{u}} (d : BlowupSequenceData X) (L : ℕ)
    (hNoetherian : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (hKAux10 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (hAAux9 : ∀ t, t < L → K (t + 1) = strictTransformIdeal (d.map t) (d.center t) (K t))
    (hBAux13 : ∀ t, t < L → A (t + 1) = strictTransformIdeal (d.map t) (d.center t) (A t))
    (hDisjoint27 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((totalTransform d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L →
      K t = A t * totalTransform d B₀ t ∧
        Disjoint ((A t).support : Set (d.obj t))
          ((totalTransform d B₀ t).support : Set (d.obj t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hK0, hKAux10⟩
  | succ n ih =>
    intro hn
    have hnLt2 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt hnLt2
    obtain ⟨hNoetherian2, hdn⟩ := ih hnle
    have hNoetherianSucc : IsLocallyNoetherian (d.obj (n + 1)) := hNoetherian (n + 1) hn
    have hmul : K (n + 1) = A (n + 1) * totalTransform d B₀ (n + 1) := by
      rw [hAAux9 n hnLt2, hNoetherian2, strict_transform_mul_of_disjoint (d.map n) (d.center n)
        (A n) (totalTransform d B₀ n) (hDisjoint27 n hnLt2).symm, hBAux13 n hnLt2, totalTransform_succ]
    refine ⟨hmul, ?_⟩
    have hSupportSub : ((A (n + 1)).support : Set (d.obj (n + 1))) ⊆
        ⇑(d.map n).base ⁻¹' ((A n).support : Set (d.obj n)) := by
      rw [hBAux13 n hnLt2]
      exact strictTransform_support_subset_preimage (d.map n) (d.center n) (A n)
    have hSupportComap : ((((totalTransform d B₀ n).comap (d.map n)).support : Closeds (d.obj (n + 1))) :
          Set (d.obj (n + 1))) =
        ⇑(d.map n).base ⁻¹' ((totalTransform d B₀ n).support : Set (d.obj n)) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [totalTransform_succ, hSupportComap]
    rw [Set.disjoint_left] at hdn ⊢
    intro x hx hx'
    exact hdn (hSupportSub hx) hx'

theorem product_smooth_divisor_of_disjoint {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : BlowupSequenceData X) (L : ℕ) (hL : L ≤ d.length)
    (hNoetherian : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (hSmooth31 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (BlowupSequenceData.proj d t ≫ p))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (hKAux10 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (hAAux9 : ∀ t, t < L → K (t + 1) = strictTransformIdeal (d.map t) (d.center t) (K t))
    (hBAux13 : ∀ t, t < L → A (t + 1) = strictTransformIdeal (d.map t) (d.center t) (A t))
    (hB₀ : IsSmoothEffectiveCartierDivisor (BlowupSequenceData.proj d 0 ≫ p) B₀)
    (hA : ∀ t, t ≤ L → IsSmoothEffectiveCartierDivisor (BlowupSequenceData.proj d t ≫ p) (A t))
    (hDisjoint27 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((totalTransform d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → IsSmoothEffectiveCartierDivisor (BlowupSequenceData.proj d t ≫ p) (K t) := by
  intro t ht
  have hst : AlgebraicGeometry.Smooth (BlowupSequenceData.proj d t ≫ p) := hSmooth31 t ht
  have hf := strict_eq_mul_total_and_disjoint d L hNoetherian K A B₀ hK0 hKAux10 hAAux9 hBAux13 hDisjoint27 t ht
  have hB := totalTransform_smooth_divisor_of_disjoint p d L hL hSmooth31 B₀ hB₀ hDisjoint27 t ht
  rw [hf.1]
  exact smooth_cartier_mul_of_disjoint (BlowupSequenceData.proj d t ≫ p) (A t)
    (totalTransform d B₀ t) (hA t ht) hB hf.2

end TotalTransform

end SchemeGeometry

end
