/- Reading edition
Proves extensionality for covering data, shows restriction to the standard line in
dimension one is trivial, and computes how restricting along lines commutes with slicing
by an affine hyperplane.
-/

import P.GeometricBounds.A.AffineGraphSlicesOfFiniteCovers

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace LineRestriction

private theorem eval_line_delta {n : ℕ} {X : Type} (U : BranchedDomain X (n + 1)) (L : ComplexVec (n + 1) × ComplexVec (n + 1))
    (s : ComplexVec 1) : MvPolynomial.eval s (U.joinedRays L).Δ = MvPolynomial.eval (L.1 + s 0 • L.2) U.Δ := by
  simp only [BranchedDomain.joinedRays, MvPolynomial.aeval_eq_bind₁]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  simp [mul_comm]

private theorem boundaryPropagation_ext {n : ℕ} {X : Type} {U V : BranchedDomain X n} (h₁ : U.Ω = V.Ω) (h₂ : U.p = V.p)
    (h₃ : ∀ z, MvPolynomial.eval z U.Δ = MvPolynomial.eval z V.Δ) : U = V := by
  cases U
  cases V
  simp only [BranchedDomain.mk.injEq]
  exact ⟨h₁, h₂, MvPolynomial.funext h₃⟩

private theorem zero_add_smul_one (z : ComplexVec 1) : (0 : ComplexVec 1) + z 0 • (1 : ComplexVec 1) = z := by
  funext i
  simp [Subsingleton.elim i 0]

theorem joinedRays_zero_one (X : Type) (C : BranchedDomain X 1) : C.joinedRays (0, 1) = C := by
  refine boundaryPropagation_ext ?_ ?_ fun z => ?_
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, (zero_add_smul_one (C.p x)).symm⟩⟩
  · funext x i
    exact congrArg (C.p x) (Subsingleton.elim _ _)
  · rw [eval_line_delta, zero_add_smul_one]

theorem slice_joinedRays {n : ℕ} (X : Type) (U : BranchedDomain X (n + 2)) (a : ComplexVec (n + 2)) (L : ComplexVec (n + 1) × ComplexVec (n + 1)) :
    (U.slice a).joinedRays L =
      U.joinedRays (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2) := by
  refine boundaryPropagation_ext ?_ rfl fun z => ?_
  · ext x
    have e := affine_graph_add_smul a L.1 L.2 (U.p x (Fin.last (n + 1)))
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (mem_slice_domain_iff U a x).1 h₁
      exact ⟨h₃, (h₄.symm.trans (congrArg (affineGraph2 a) h₂)).trans e⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : U.p x = affineGraph2 a (L.1 + U.p x (Fin.last (n + 1)) • L.2) := h₂.trans e.symm
      have h₄ : (U.slice a).p x = L.1 + U.p x (Fin.last (n + 1)) • L.2 :=
        (congrArg Fin.tail h₃).trans (tail_affine_graph _ _)
      exact ⟨(mem_slice_domain_iff U a x).2 ⟨h₁, by rw [h₄, ← h₃]⟩, h₄⟩
  · rw [eval_line_delta, eval_line_delta, eval_slice_delta, affine_graph_add_smul]
    rfl

end LineRestriction

end ArithmeticCore.MilnorWood2.ChartCover2
