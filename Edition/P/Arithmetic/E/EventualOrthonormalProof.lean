/- Reading edition
Proves the eventual orthonormality step from ground, local ring, imported model and
Wronskian inputs, using the degree subtraction mean bound for independent section
families.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus
import P.Arithmetic.G.GenericUnitStepProof

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

open FiberPredicate in
theorem eventual_orthonormal : EventualOrthonormalStep := by
  intro hDiff K nm cn wr hWr L Ω F _ _ _ _ _ _ t ht hg C n hn r e li he
  have m := hDiff.degreeSub.mean L Ω t ht
  have le : ∀ f : F, AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ w, IsGaussValuation2 b.1 w C.X.x → w f ≤ 1 := fun f =>
    (eq_or_ne f 0).elim (fun h => ⟨1, one_ne_zero, by simp [h]⟩) fun h =>
      mono (hWr L Ω F t ht hg C f h) fun b hb w hw => (hb w hw).le
  have inv := Matrix.nonsing_inv_mul _ (wr Ω F C.X r e li).isUnit
  generalize (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))⁻¹ = A at inv
  refine mono (m.both _ _ (nm L Ω F t ht hg C).2.2 (m.both _ _ (all m Finset.univ _ fun j _ => le (e j))
    (all m Finset.univ _ fun x : Fin r × Fin r => fun _ => le (A x.1 x.2)))) fun b ⟨⟨S, M, hM, hG⟩, h1, h2⟩ a => ?_
  have := S.pos
  rw [WeightedCopyFamily.ν, (cn L Ω F t ht C.X b S M hM.pre n hn _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (he j))).2,
    ← Finset.sup_const (Finset.univ_nonempty (α := S.ι)) (Finset.univ.sup fun j => b.1 (a j))]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hKProp := (K.cover2 L Ω F t ht C.X b).1
  have d1 : ∀ f, M.v i (C.X.D f) ≤ M.v i f := by simpa [C.X.hD] using (hKProp _ _ (hG i)).2
  obtain ⟨z0, d2⟩ := hKProp _ _ (K.vertex L Ω F t ht C.X b S M hM.pre i).2.1
  have d3 : M.v i (C.X.D (M.z i)) = 1 := ((d1 _).trans (hM.frame i).1).antisymm (by
    simpa [C.X.hD, (hG i).apply_eq_one, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero (M.v i)).2 z0))] using d2 C.X.x)
  rw [GaussianRayAgreement.differentialNorm, map_div₀, map_zpow₀, d3, one_zpow, div_one]
  refine le_antisymm ((M.v i).map_sum_le fun j hj => ?_) (Finset.sup_le fun j _ => ?_)
  · rw [(hG i).apply_smul]
    exact (mul_le_of_le_one_right' (h1 j hj _ (hG i))).trans (Finset.le_sup (f := fun j => b.1 (a j)) hj)
  · have hValIter : ∀ l : ℕ, M.v i (∑ j, C.X.D^[l] (e j) * algebraMap Ω F (a j)) ≤ M.v i (∑ j, a j • e j) := fun l => by
      induction l with
      | zero => simp [Algebra.smul_def, mul_comm]
      | succ l ih => simpa [Function.iterate_succ_apply', mul_comm, -Function.iterate_succ] using (d1 _).trans ih
    have e1 := congrFun (Matrix.mulVec_mulVec (fun j => algebraMap Ω F (a j)) A
      (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))) j
    rw [inv, Matrix.one_mulVec] at e1
    rw [← hM.ext i, ← e1, Matrix.mulVec, dotProduct]
    refine (M.v i).map_sum_le fun l _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (h2 (j, l) (Finset.mem_univ _) _ (hG i))).trans (hValIter l)

end ArithmeticCore.ValuedFunctionFields.Statements3
