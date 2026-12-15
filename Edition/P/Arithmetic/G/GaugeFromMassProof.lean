/- Reading edition
Proves the gauge from mass input by identifying the relevant infimum as a least element.
The witness is a basis whose norm equals the supremum of coefficient valuations.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem csinf_eq_of_is_least_basis_bound : GaugeFromMassInput := by
  intro Ω V _ _ _ b A r e li hA h a
  refine IsLeast.csInf_eq ⟨⟨r, a, e, hA, fun i => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i), rfl⟩, ?_⟩
  rintro s ⟨m, c, q, hq, hc, he⟩
  choose x h1 h2 using fun i => h _ (hq i)
  refine Finset.sup_le fun j _ => ?_
  rw [Fintype.linearIndependent_iffₛ.1 li a (fun j => ∑ i, c i * x i j) (by
    simp only [he, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, ← h2]) j]
  exact b.map_sum_le fun i _ => by rw [map_mul]; exact (mul_le_of_le_one_right' (h1 i j)).trans (hc i)

end ArithmeticCore.ValuedFunctionFields.Statements3
