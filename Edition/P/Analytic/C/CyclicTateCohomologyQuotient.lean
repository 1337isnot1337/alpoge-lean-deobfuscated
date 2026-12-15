/- Reading edition
Defines Tate cohomology groups of an additive endomorphism of finite order via kernels and
images of 1 − σ and the norm sum, their Herbrand quotient, and related shift
endomorphisms.
-/

import Mathlib

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

noncomputable section

variable {A : Type*} [AddCommGroup A]

def normSumEnd (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i

def FixedPointsModNorm (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (normSumEnd σ n).range.addSubgroupOf (1 - σ).ker

def oddTateCohomology (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (normSumEnd σ n).ker ⧸ (1 - σ).range.addSubgroupOf (normSumEnd σ n).ker

def herbrandQuotient (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (FixedPointsModNorm σ n) : ℚ) / Nat.card (oddTateCohomology σ n)

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (FixedPointsModNorm σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (oddTateCohomology σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

def cyclicShiftEnd {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]

def toAdditiveEnd {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ

def hasFiniteTateCohomology (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (FixedPointsModNorm σ n) ∧ Finite (oddTateCohomology σ n)

end

end CyclicCohomology

end RayNormReciprocity

end Deduction2
