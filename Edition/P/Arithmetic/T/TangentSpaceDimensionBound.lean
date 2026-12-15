/- Reading edition
Shows that at a nonsingular zero of a ternary form the gradient is nonzero, its kernel has
dimension at most two, so at most one tangent vector is independent of z.
-/

import P.Arithmetic.P.PlaneCurveShearStatements

namespace ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex

open MvPolynomial Module

namespace TangentDimLeOne

variable {F : Type} [Field F]

def dotFunctional (g : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F :=
  ∑ l, g l • LinearMap.proj l

theorem dotFunctional_apply (g v : Fin 3 → F) : dotFunctional g v = ∑ l, g l * v l := by
  simp [dotFunctional, LinearMap.sum_apply]

theorem finrank_ker_dot_le_two {g : Fin 3 → F} (hg : g ≠ 0) : finrank F (LinearMap.ker (dotFunctional g)) ≤ 2 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (dotFunctional g)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
  have hRangeNeBot : LinearMap.range (dotFunctional g) ≠ ⊥ := by
    intro h
    have hmem : dotFunctional g (Pi.single c 1) ∈ LinearMap.range (dotFunctional g) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, dotFunctional_apply] at hmem
    simp [Pi.single_apply] at hmem
    exact hc hmem
  have hpos : 0 < finrank F (LinearMap.range (dotFunctional g)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hRangeNeBot (Submodule.finrank_eq_zero.mp h0)
  omega

theorem gradient_ne_zero_of_nonsingular {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : logSmoothPlaneCurve Λ G) (hz : z ≠ 0) (h0 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have key : ∀ p : MvPolynomial (Fin 3) F,
      aeval (algebraMap F (AlgebraicClosure F) ∘ z) p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    intro p
    rw [aeval_def, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  have hP : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simpa using this
  obtain ⟨c, hc, -⟩ := hG _ hP (by rw [key, h0, map_zero])
  intro h
  apply hc
  rw [key, congrFun h c, Pi.zero_apply, map_zero]

end TangentDimLeOne

open TangentDimLeOne in
theorem tangent_dim_le_one_holds : TangentDimLeOne := by
  intro N F _ Λ G z q y hhom hG h0 htan hli
  have hz : z ≠ 0 := by
    have := hli.ne_zero 0
    simpa using this
  set g : Fin 3 → F := fun i => eval z (pderiv i G) with hg
  have hgne : g ≠ 0 := gradient_ne_zero_of_nonsingular hG hz h0
  have hmem : ∀ i, (Fin.cons z y : Fin (q + 1) → Fin 3 → F) i ∈ LinearMap.ker (dotFunctional g) := by
    intro i
    rw [LinearMap.mem_ker, dotFunctional_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · have hEulerEval := congrArg (eval z) hhom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at hEulerEval
      simpa [hg, mul_comm] using hEulerEval
    · have := htan j ()
      simpa [hg, mul_comm, coe_aeval_eq_eval] using this
  let v : Fin (q + 1) → LinearMap.ker (dotFunctional g) := fun i => ⟨_, hmem i⟩
  have hLinIndep : LinearIndependent F v := by
    apply LinearIndependent.of_comp (LinearMap.ker (dotFunctional g)).subtype
    exact hli
  have hcard := hLinIndep.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have := finrank_ker_dot_le_two hgne
  omega

end ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex
