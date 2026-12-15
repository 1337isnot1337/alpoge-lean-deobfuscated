/- Reading edition
Combines a reduction model with a description of homogeneous elements as spans of variable
powers to derive a packaged statement about graded pieces of the model.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem reduction_model_span_statement : HypersurfaceImplication := by
  intro hA hM hF hL L Ω F _ _ _ _ _ _ t hb hg X b S M hm hMem r q hSpanMonomial hon
  have hV := hm.toIsReductionModel
  obtain ⟨-, -, -, hHeight, hEval⟩ := hF L Ω F t hb hg X b S M hm
  have f2 := (hL L Ω F t hb hg X b S M hm).2
  have hq : ∀ j, q j ∈ X.R 2 0 := fun j => hSpanMonomial ▸ Submodule.subset_span ⟨j, rfl⟩
  have hle : ∀ y ∈ X.R 2 0, ∀ i, M.differentialNorm X 2 i y ≤ gaussSupNorm X 2 b.1 y := fun y hy i => by
    rw [hHeight 2 one_le_two y hy]
    exact le_sup (f := fun i => M.differentialNorm X 2 i y) (mem_univ i)
  have h1 : ∀ j i, M.differentialNorm X 2 i (q j) ≤ 1 := fun j i => (hle _ (hq j) i).trans (hon.apply j).le
  have comb : ∀ (a : Fin r → Ω) (η : Fin r → L), (∀ j, b.1 (a j - algebraMap L Ω (η j)) < 1) →
      (∀ i, M.differentialNorm X 2 i (∑ j, a j • q j) ≤ 1) ∧ M.reduceQuotientByDerivPow X 2 (∑ j, a j • q j) = ∑ j, η j • M.reduceQuotientByDerivPow X 2 (q j) := by
    intro a η h
    have h2 : ∀ i, ∀ j ∈ univ, M.v i ((a j • q j) / X.D (M.z i) ^ (2 : ℤ)) ≤ 1 := fun i j _ => by
      have := b.1.map_add_le (h j).le (b.valuation_algebra_map_le_one12 (η j))
      rw [sub_add_cancel] at this
      rw [Algebra.smul_def, mul_div_assoc, map_mul, hV.ext]
      exact mul_le_one' this (h1 j i)
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · rw [GaussianRayAgreement.differentialNorm, sum_div]
      exact (M.v i).map_sum_le (h2 i)
    · rw [GaussianRayAgreement.reduceQuotientByDerivPow, sum_div, (hV.red_sum _ _ (h2 i)).1, Finset.sum_apply]
      exact sum_congr rfl fun j _ => congrFun (f2 _ _ _ (h1 j) (h j)) i
  refine ⟨h1, Fintype.linearIndependent_iff.2 fun g hg j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · obtain ⟨c1, c2⟩ := comb (fun j => algebraMap L Ω (g j)) g fun j => by simp
    have hEvalLt : gaussSupNorm X 2 b.1 (∑ j, algebraMap L Ω (g j) • q j) < 1 := by
      rw [hHeight 2 one_le_two _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hq j)),
        Finset.sup_lt_iff (by exact zero_lt_one)]
      exact fun i _ => (hV.regularMem i _ (c1 i)).1 (congrFun (c2.trans hg) i)
    rw [hon] at hEvalLt
    by_contra h
    exact (b.valuation_algebra_map_eq_one15 h).not_lt ((le_sup (f := fun j => b.1 (algebraMap     L Ω (g j))) (mem_univ j)).trans_lt hEvalLt)
  · rintro _ ⟨j, rfl⟩
    have := (hEval 2 0 fun x hx => (hx rfl).elim).1 _ (hq j) (h1 j)
    rwa [show M.push 0 = 0 from funext M.push_zero] at this
  · obtain ⟨y, hYMem, y2, rfl⟩ := hM.map_inl3 L Ω F t hb hg X b S M hm hMem 2 le_rfl y hy
    obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of y (hSpanMonomial ▸ hYMem)
    rw [hon] at y2
    choose η hη using fun j => (hA.mean L Ω t hb).residue b (a j)
      ((le_sup (f := fun j => b.1 (a j)) (mem_univ j)).trans y2)
    rw [(comb a η hη).2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
