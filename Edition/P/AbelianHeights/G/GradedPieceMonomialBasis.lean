/- Reading edition
Gives each graded piece of twisted polynomial vectors a monomial basis indexed by
degree-matching pairs and deduces that graded pieces commute with base change
coordinatewise.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Free

public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial TensorProduct Module

variable {ι : Type*}

private lemma mem_degreeSubmodule_iff_coeff {R : Type*} [CommRing R] (n : ℤ) (p : MvPolynomial ι R) :
    p ∈ (if 0 ≤ n then homogeneousSubmodule ι R n.toNat else ⊥) ↔
      ∀ e : ι →₀ ℕ, p.coeff e ≠ 0 → (e.degree : ℤ) = n := by
  split_ifs with hn
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun h e he => ?_, fun h e he => ?_⟩
    · have := h he
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
      omega
    · have := h e he
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def] at this
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun h e he => by simp [h] at he, fun h => ?_⟩
    ext e
    by_contra he
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at he
    have := h e he
    omega

variable (ι) (R : Type*) [CommRing R] (r : ℕ) (t : Fin r → ℤ) (d : ℤ)

private def gradedMonomialIndex : Set (Σ _ : Fin r, ι →₀ ℕ) :=
  {p | (p.2.degree : ℤ) = d - t p.1}

private abbrev shiftedGradedSubmodule : Submodule R (Fin r → MvPolynomial ι R) :=
  Submodule.pi Set.univ fun l =>
    if 0 ≤ d - t l then homogeneousSubmodule ι R (d - t l).toNat else ⊥

private def monomialPiBasis : Basis (Σ _ : Fin r, ι →₀ ℕ) R (Fin r → MvPolynomial ι R) :=
  Pi.basis fun _ => basisMonomials ι R

private lemma span_monomials_eq_gradedPiece :
    Submodule.span R (Set.range (monomialPiBasis ι R r ∘ ((↑) : gradedMonomialIndex ι r t d → _))) =
      shiftedGradedSubmodule ι R r t d := by
  ext y
  rw [Set.range_comp, Subtype.range_coe, Basis.mem_span_image]
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, mem_degreeSubmodule_iff_coeff,
    Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Sigma.forall, gradedMonomialIndex,
    Set.mem_ofPred_eq, monomialPiBasis, Pi.basis_repr]
  rfl

private def gradedPieceBasis : Basis (gradedMonomialIndex ι r t d) R (shiftedGradedSubmodule ι R r t d) :=
  (Basis.span ((monomialPiBasis ι R r).linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (span_monomials_eq_gradedPiece ι R r t d))

private lemma gradedPieceBasis_apply (s : gradedMonomialIndex ι r t d) :
    (gradedPieceBasis ι R r t d s : Fin r → MvPolynomial ι R) = Pi.single s.1.1 (monomial s.1.2 1) := by
  rw [gradedPieceBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  simp [monomialPiBasis]

private lemma tensor_basis_equiv_apply (R' : Type*) [CommRing R'] [Algebra R R']
    (x : shiftedGradedSubmodule ι R r t d) (l : Fin r) :
    (((Algebra.TensorProduct.basis R' (gradedPieceBasis ι R r t d)).equiv (gradedPieceBasis ι R' r t d)
      (Equiv.refl _) (1 ⊗ₜ x) : shiftedGradedSubmodule ι R' r t d) : Fin r → MvPolynomial ι R') l =
      MvPolynomial.map (algebraMap R R') ((x : Fin r → MvPolynomial ι R) l) := by
  have hx : x ∈ Submodule.span R (Set.range (gradedPieceBasis ι R r t d)) := by
    rw [Basis.span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [← Algebra.TensorProduct.basis_apply, Basis.equiv_apply, Equiv.refl_apply,
      gradedPieceBasis_apply, gradedPieceBasis_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [tmul_add, map_add, Submodule.coe_add, Pi.add_apply, hx, hy, Submodule.coe_add,
      Pi.add_apply, map_add]
  | smul c x _ hx =>
    rw [tmul_smul, ← algebraMap_smul R', map_smul, Submodule.coe_smul, Pi.smul_apply, hx,
      Submodule.coe_smul_of_tower, Pi.smul_apply]
    simp [Algebra.smul_def]

theorem gradedPiece_baseChange : GradedPieceBaseChange.{u} :=
  fun ι B B' _ _ _ C j d => ⟨_, tensor_basis_equiv_apply ι B (C.rank j) (C.twist j) d B'⟩

end ArithmeticCore.AbelianHeights2.AlgebraicTools
