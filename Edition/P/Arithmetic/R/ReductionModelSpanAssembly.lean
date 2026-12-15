/- Reading edition
Assembles several earlier hypotheses on charts, approximation and reduction models to
prove the reduction model span statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem reduction_model_span_statement : ValuationApproximationReduction := by
  intro hC hP hI hG hA hO hK L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have hPAt := hP L Ω b hb
  obtain ⟨i₀⟩ := S.pos
  have g : ∀ i, IsGaussValuation2 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => ((k.taylorGaussNorm i f).1 (g i)).1
  obtain ⟨d, e, hs, on⟩ := hO L Ω F b hb f S.ι V.v i₀ (hC.poleDegree Ω F f ((hI L Ω F b hb _ f).2 (g i₀)).2.2.1).1 hf
  have nm : ∀ p : Fin d → Polynomial Ω, supValuation3 V.v (∑ j, aeval f (p j) * e j) = Finset.univ.sup fun j => gaussNorm2 b (p j) :=
    fun p => by
      have := on fun j => aeval (AdjoinSimple.gen Ω f) (p j)
      simpa only [Algebra.smul_def, Valuation.comap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen,
        (gp i₀).1] using this
  have le : ∀ (p : Fin d → Polynomial Ω) j, gaussNorm2 b (p j) ≤ supValuation3 V.v (∑ j, aeval f (p j) * e j) := fun p j =>
    nm p ▸ Finset.le_sup (f := fun j => gaussNorm2 b (p j)) (Finset.mem_univ j)
  have e1 : ∀ i j, V.v i (e j) ≤ 1 := fun i j => by
    have := on (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    refine (le_supValuation2 _ _ i).trans (this.trans_le (Finset.sup_le fun l _ => ?_))
    split_ifs <;> simp
  have co : ∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), gaussNorm2 b q = 1 ∧
      ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, gaussNorm2 b (p k j) ≤ supValuation3 V.v (a k) := fun J _ a => by
    choose r hr using fun k => (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := a k)))
    obtain ⟨p, q, hpq3, h⟩ := (gp i₀).2.2 (J × Fin d) fun x => r x.1 x.2
    refine ⟨fun k j => p (k, j), q, hpq3, fun k => ⟨?_, fun j => ?_⟩⟩
    · rw [← hr k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← (h (k, j)).2, Algebra.smul_def, ← mul_assoc, mul_comm (aeval f q)]; rfl
    · rw [← hr k, on, ← (h (k, j)).1]
      exact Finset.le_sup (f := fun j => V.v i₀ (r k j)) (Finset.mem_univ j)
  have hCoordRel : ∀ (p : Fin d → Polynomial Ω) (p' : Fin d → Polynomial L), (∀ j, IsCoefficientwiseReduction b (p j) (p' j)) → ∀ i,
      V.red i (∑ j, aeval f (p j) * e j) = ∑ j, aeval (V.red i f) (p' j) * V.red i (e j) ∧
        V.v i (∑ j, aeval f (p j) * e j) ≤ 1 := fun p p' h i => by
    have h1 : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => ((gp i).1 _).trans_le (hPAt.size _ _ (h j)).1
    have := hV.red_sum Finset.univ _ fun j _ => hV.val_mul_le_one2 (h1 j) (e1 i j)
    exact ⟨this.1.trans (Finset.sum_congr rfl fun j _ => by
      rw [hV.addLe _ _ _ (h1 j) (e1 i j), k.poly i f _ _ (f1 i) (h j)]), this.2⟩
  refine ⟨d, e, e1, fun p h => funext fun j => (hPAt.zero _).1 ?_, co, fun p h => funext fun j => ?_, fun u => ?_⟩
  · exact nonpos_iff_eq_zero.1 ((le p j).trans (supValuation_le_iff.2 fun i => by simp [h]))
  · have := hCoordRel _ p fun j => hPAt.lift (p j)
    exact (hPAt.size _ _ (hPAt.lift (p j))).2.2 ((le (fun j => (p j).map (algebraMap L Ω)) j).trans_lt
      ((supValuation_lt_iff zero_lt_one).2 fun i => (hV.regularMem _ _ (this i).2).1 ((this i).1.trans (h i))))
  · choose c c1 c2 using fun i => hV.evaluate3 i (u i)
    obtain ⟨a, ha⟩ := hA L Ω F b hb S.ι V.v hV.inj k.valuationCondition c 1 zero_lt_one
    have a1 : ∀ i, V.v i a ≤ 1 := fun i => by simpa using hV.val_add_le_one2 (ha i).le (c1 i)
    obtain ⟨p, q, hpq3, h⟩ := co Unit fun _ => a
    choose p' hp using fun j => hPAt.red _ (((h ()).2 j).trans (supValuation_le_iff.2 a1))
    obtain ⟨q', hq⟩ := hPAt.red q hpq3.le
    refine ⟨p', q', fun h0 => ((hPAt.size _ _ hq).2.1 h0).ne hpq3, fun i => ?_⟩
    rw [← (hCoordRel _ p' hp i).1, ← (h ()).1, hV.addLe _ _ _ (((gp i).1 q).trans hpq3).le (a1 i), k.poly i f _ _ (f1 i) hq,
      (hV.red_eq_red_iff (a1 i) (c1 i)).2 (ha i), c2]

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
