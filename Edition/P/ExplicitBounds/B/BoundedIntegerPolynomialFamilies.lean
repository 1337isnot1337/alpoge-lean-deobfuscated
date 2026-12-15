/- Reading edition
Defines the finite family of integer multivariate polynomials with bounded degree and
coefficients, bounds its cardinality by (2B+1)^((r+1)^k), and shows every qualifying
polynomial belongs to it.
-/

import P.ExplicitBounds.M.MinimalVectorDefinitions
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
namespace ArithBounds.FieldCounting.Choice
open MvPolynomial Finset

def exponentVector3 {k r : ℕ} (f : Fin k → Fin (r + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem exponent_vector_injective (k r : ℕ) : Function.Injective (exponentVector3 (k := k) (r := r)) := by
  intro f g h
  funext i
  have := congrArg (fun s : Fin k →₀ ℕ => s i) h
  simp [exponentVector3] at this
  exact Fin.ext this

def boundedPolys (k r : ℕ) (B : ℤ) : Finset (MvPolynomial (Fin k) ℤ) :=
  (Fintype.piFinset fun _ : Fin k → Fin (r + 1) => Icc (-B) B).image fun c => ∑ f,
      monomial (exponentVector3 f) (c f)

theorem card_bounded_polys_le (k r : ℕ) (B : ℤ) : #(boundedPolys k r B) ≤ #(Icc (-B) B) ^ ((r + 1) ^ k) := by
  unfold boundedPolys
  refine card_image_le.trans ?_
  simp

theorem mem_bounded_polys {k r : ℕ} {B : ℤ} {P : MvPolynomial (Fin k) ℤ} (hP : P.totalDegree ≤ r)
    (hc : ∀ a, |P.coeff a| ≤ B) : P ∈ boundedPolys k r B := by
  classical
  unfold boundedPolys
  refine mem_image.2 ⟨fun f => P.coeff (exponentVector3 f), Fintype.mem_piFinset.2 fun f =>
      mem_Icc.2 (abs_le.1 (hc _)), ?_⟩
  have hsub : P.support ⊆ univ.image (exponentVector3 (k := k) (r := r)) := by
    intro s hs
    have hle : ∀ i, s i < r + 1 := fun i =>
      Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree P i)).trans hP)
    refine mem_image.2 ⟨fun i => ⟨s i, hle i⟩, mem_univ _, ?_⟩
    ext i
    simp [exponentVector3]
  show ∑ f, monomial (exponentVector3 f) (P.coeff (exponentVector3 f)) = P
  calc ∑ f, monomial (exponentVector3 f) (P.coeff (exponentVector3 f))
      = ∑ s ∈ univ.image (exponentVector3 (k := k) (r := r)), monomial s (P.coeff s) :=
        (sum_image (f := fun s => monomial s (P.coeff s)) fun f _ g _ h =>
            exponent_vector_injective k r h).symm
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
        (sum_subset hsub fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = P := P.as_sum.symm

end ArithBounds.FieldCounting.Choice
