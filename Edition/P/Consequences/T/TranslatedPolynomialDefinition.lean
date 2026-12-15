/- Reading edition
Defines the polynomial obtained by substituting group-law polynomials, with second
argument fixed at a point y, into a given polynomial, and records its evaluation and
compatibility with field homomorphisms.
-/

module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoefficientHeightReduction
open MvPolynomial

variable {k L L' : Type} [Field k] [CommRing L] [CommRing L'] [Algebra k L] [Algebra k L'] {r : ℕ}

def translatePoly (σ : MvPolynomial (Fin (r + 1)) k) (law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (y : Fin (r + 1) → L) : MvPolynomial (Fin (r + 1)) L :=
  aeval (fun l => aeval (Sum.elim X fun l' => C (y l')) (law l)) σ

theorem aeval_translatePoly {A : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]
    (σ : MvPolynomial (Fin (r + 1)) k) (law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (y : Fin (r + 1) → L) (x : Fin (r + 1) → A) :
    aeval x (translatePoly σ law y) = aeval (fun l => aeval (Sum.elim x fun l' => algebraMap L A (y l')) (law l)) σ := by
  have h1 : ∀ p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k,
      aeval x (aeval (Sum.elim X fun l' => C (y l')) p : MvPolynomial (Fin (r + 1)) L) =
        aeval (Sum.elim x fun l' => algebraMap L A (y l')) p := by
    intro p
    have := congrArg (fun φ => φ p)
      (MvPolynomial.comp_aeval (R := k) (Sum.elim X fun l' => C (y l')) ((aeval x).restrictScalars k))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    have hf : (fun o => aeval x (Sum.elim X (fun l' => C (y l')) o : MvPolynomial (Fin (r + 1)) L)) =
        Sum.elim x fun l' => algebraMap L A (y l') := funext fun o => by cases o <;> simp
    rw [this, hf]
  have := congrArg (fun φ => φ σ) (MvPolynomial.comp_aeval (R := k)
    (fun l => aeval (Sum.elim X fun l' => C (y l')) (law l)) ((aeval x).restrictScalars k))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
  rw [translatePoly, this]
  simp_rw [h1]

theorem map_translatePoly (f : L →ₐ[k] L') (σ : MvPolynomial (Fin (r + 1)) k)
    (law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (y : Fin (r + 1) → L) :
    map (f : L →+* L') (translatePoly σ law y) = translatePoly σ law fun l => f (y l) := by
  have hm : ∀ p : MvPolynomial (Fin (r + 1)) L, map (f : L →+* L') p = mapAlgHom f p := fun p => rfl
  have h1 : ∀ p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k,
      mapAlgHom f (aeval (Sum.elim X fun l' => C (y l')) p : MvPolynomial (Fin (r + 1)) L) =
        aeval (Sum.elim X fun l' => C (f (y l'))) p := by
    intro p
    have := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := k) (Sum.elim X fun l' => C (y l')) (mapAlgHom f))
    simp only [AlgHom.comp_apply] at this
    have hf : (fun o => mapAlgHom f (Sum.elim X (fun l' => C (y l')) o : MvPolynomial (Fin (r + 1)) L)) =
        Sum.elim X fun l' => C (f (y l')) := funext fun o => by cases o <;> simp [mapAlgHom_apply]
    rw [this, hf]
  have := congrArg (fun φ => φ σ) (MvPolynomial.comp_aeval (R := k)
    (fun l => aeval (Sum.elim X fun l' => C (y l')) (law l)) (mapAlgHom f))
  simp only [AlgHom.comp_apply] at this
  rw [hm, translatePoly, this]
  simp_rw [h1]
  rfl

end ArithmeticResults.LogCotangent2.CoefficientHeightReduction
