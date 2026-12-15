/- Reading edition
Defines coefficient maps for bivariate polynomials and field-theoretic hypotheses, proving
that modular relations can be cut out over algebraic numbers and that degrees descend
under specialization.
-/

import Mathlib
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.J.JFunctionModularRelationSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

open Polynomial

noncomputable section

instance algebraicNumbers_isAlgClosed2 : IsAlgClosed AlgNumbers :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

def mapBivariate (k : Type) [Field k] [Algebra k ℂ] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap k ℂ))

def DescentData {r : ℕ} (t : Fin r → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range t)

def PointMorphisms : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), Transcendental K y →
    ∀ m : ℤ, ∃ σ : ℂ →ₐ[K] ℂ, σ y = y + (m : ℂ)

def PolynomialBoundOfLogDescent : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (Φ : Polynomial (Polynomial ℂ)),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial k)),
      LinearIndependent k b ∧ Φ = ∑ j, C (C (b j)) * mapBivariate k (Ψ j)

def ComponentwiseRelationVanishing : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ Φ : Polynomial (Polynomial ℂ),
    (∀ x y : ℂ, evalEval x y Φ = 0 ↔ IsModularRelated N x y) →
      ∀ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → Polynomial (Polynomial AlgNumbers)),
        LinearIndependent AlgNumbers b → Φ = ∑ j, C (C (b j)) * mapBivariate AlgNumbers (Ψ j) →
          ∀ x y : ℂ, IsModularRelated N x y ↔ ∀ j, evalEval x y (mapBivariate AlgNumbers (Ψ j)) = 0

def FieldEmbeddingTransfer : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ (q : ℕ) (Ψ : Fin q → Polynomial (Polynomial AlgNumbers)),
    ∀ x y : ℂ, IsModularRelated N x y ↔ ∀ j, evalEval x y (mapBivariate AlgNumbers (Ψ j)) = 0

def ModularRelationPreservesAlgebraic : Prop :=
  ∀ (N : ℕ) (x y : ℂ), IsModularRelated N x y → IsAlgebraic ℚ x → IsAlgebraic ℚ y

def DiagonalAbsoluteValueEstimates : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x y : ℂ), IsAlgebraic (DescentData t) x → IsAlgebraic (DescentData t) y →
      (minpoly (DescentData t) x).natDegree ≤ m → (minpoly (DescentData t) y).natDegree ≤ m →
        ∀ b : Polynomial ℚ, aeval x b ≠ 0 →
          ∃ (a : Fin r → ℚ) (x' y' : AlgNumbers), aeval (x' : ℂ) b ≠ 0 ∧
            (minpoly ℚ (x' : ℂ)).natDegree ≤ m ∧ (minpoly ℚ (y' : ℂ)).natDegree ≤ m ∧
              ∀ P : MvPolynomial (Fin r ⊕ Fin 2) AlgNumbers,
                MvPolynomial.aeval (Sum.elim t ![x, y]) P = 0 →
                  MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(x' : ℂ), (y' : ℂ)]) P = 0

def AlgebraicDegreeDescends : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t →
    ∀ (m : ℕ) (x : ℂ), x ∈ algebraicClosure ℚ ℂ → (minpoly (DescentData t) x).natDegree ≤ m →
      (minpoly ℚ x).natDegree ≤ m

def EmbeddingsExtendToAutomorphisms : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Algebra K ℂ]
    (ι ι' : F →ₐ[K] ℂ), ∃ σ : ℂ →ₐ[K] ℂ, σ.comp ι = ι'

def FixedAlgebraicElementsInBase : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (y : ℂ), IsAlgebraic K y →
    (∀ σ : ℂ →ₐ[K] ℂ, σ y = y) → y ∈ Set.range (algebraMap K ℂ)

def hG7 : Prop := EmbeddingsExtendToAutomorphisms ∧ FixedAlgebraicElementsInBase

def FieldTheoryInputs : Prop := PointMorphisms ∧ PolynomialBoundOfLogDescent ∧ ComponentwiseRelationVanishing ∧ ModularRelationPreservesAlgebraic ∧ DiagonalAbsoluteValueEstimates ∧ hG7

theorem evalEval_mapBivariate_algebraMap (k : Type) [Field k] [Algebra k ℂ] (x y : k)
    (p : Polynomial (Polynomial k)) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (mapBivariate k p) = algebraMap k ℂ (evalEval x y p) := by
  unfold mapBivariate
  rw [Polynomial.coe_mapRingHom]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval, eval_monomial, eval_map]

theorem evalEval_linear_combination_eq_zero_iff (k : Type) [Field k] [Algebra k ℂ] {q : ℕ} (b : Fin q → ℂ)
    (Ψ : Fin q → Polynomial (Polynomial k)) (hb : LinearIndependent k b) (x y : k) :
    evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * mapBivariate k (Ψ j)) = 0 ↔
      ∀ j, evalEval x y (Ψ j) = 0 := by
  have hsum : evalEval (algebraMap k ℂ x) (algebraMap k ℂ y) (∑ j, C (C (b j)) * mapBivariate k (Ψ j)) =
      ∑ j, evalEval x y (Ψ j) • b j := by
    rw [Polynomial.evalEval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, evalEval_mapBivariate_algebraMap,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.1 hb _ h
  · intro h
    simp [h]

theorem relation_defined_over_qbar (hIndexJ : ModularUnlikelyIntersections.J.ModularPolynomialExists) (hD : PolynomialBoundOfLogDescent) (hC : ComponentwiseRelationVanishing) : FieldEmbeddingTransfer := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := hIndexJ N hN
  obtain ⟨q, b, Ψ, hb, hBound⟩ := hD AlgNumbers Φ
  exact ⟨q, Ψ, hC N hN Φ hΦ q b Ψ hb hBound⟩

theorem modular_partner_algebraic (h : ModularRelationPreservesAlgebraic) (N : ℕ) (x y : ℂ) (hxy : IsModularRelated N x y)
    (hx : x ∈ algebraicClosure ℚ ℂ) : y ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 (h N x y hxy (mem_algebraicClosure_iff.1 hx))

theorem degree_descends_of_specialization (h : DiagonalAbsoluteValueEstimates) : AlgebraicDegreeDescends := by
  intro r t ht m x hx hxRel
  have halg : IsAlgebraic (DescentData t) x :=
    (mem_algebraicClosure_iff.1 hx).extendScalars (algebraMap ℚ (DescentData t)).injective
  obtain ⟨a, x', y', -, hx', -, hP⟩ := h r t ht m x x halg halg hxRel hxRel 1 (by simp)
  have key := hP (MvPolynomial.X (Sum.inr 0) - MvPolynomial.C (⟨x, hx⟩ : AlgNumbers)) (by simp)
  have hxx : (x' : ℂ) = x := by
    have := key
    simp at this
    exact sub_eq_zero.1 this
  rw [← hxx]
  exact hx'

end

end ModularUnlikelyIntersections.C
