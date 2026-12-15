/- Reading edition
Assembles five supplied hypotheses about places, Gauss-type valuations and coordinate
selection into the conclusion of a nodal discriminant reduction step, choosing a key
ordering per place along the way.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem nodal_discriminant_assembly : NormReductionStep := by
  intro hP hG hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f a hf ha
  have k := hK L Ω F b S V hb hV
  have hPL := hP L Ω b hb
  have g : ∀ i, IsGaussValuation2 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => (k.taylorGaussNorm i f).1 (g i)
  obtain ⟨d, e, e1, ind, co, hBProp, hBSpec⟩ := hB L Ω F b S V hb hV f hf
  have ne : ∀ q, gaussNorm2 b q = 1 → q ≠ 0 := fun q h h0 => by simp [(hPL.zero q).2 h0] at h
  obtain ⟨p, q, hqMem29, h⟩ := co (Fin d) fun j => a * e j
  have p1 := fun j l => ((h j).2 l).trans (supValuation_le_iff.2 fun i => hV.val_mul_le_one2 (ha i) (e1 i j))
  choose p' hp using fun j l => hPL.red _ (p1 j l)
  obtain ⟨q', hq⟩ := hPL.red q hqMem29.le
  have q0 : q' ≠ 0 := fun h0 => ((hPL.size _ _ hq).2.1 h0).ne hqMem29
  have tr := (gp S.pos.some).2.1
  obtain ⟨P₀, Q₀, u1, hPQSpec⟩ := hD Ω Unit (fun _ => F) (fun _ => f) (fun _ => a) d (fun j _ => e j)
    (Matrix.of fun l j => p j l) q (fun _ => tr) (fun p h => ind p (h ())) (fun u => by
      obtain ⟨p, q, hqMem29, h⟩ := co Unit u
      exact ⟨p (), q, ne q hqMem29, fun _ => (h ()).1⟩) (ne q hqMem29) fun j _ => by rw [mul_assoc, (h j).1]; rfl
  obtain ⟨P, Q, d1, d2⟩ := hD L S.ι S.K (fun i => V.red i f) (fun i => V.red i a) d (fun j i => V.red i (e j))
    (Matrix.of fun l j => p' j l) q' (fun i => transcendental_of_ne_const2 (f1 i).2) hBProp hBSpec q0 fun j i => by
      have h1 : ∀ l, V.v i (aeval f (p j l)) ≤ 1 := fun l => ((gp i).1 _).trans_le (p1 j l)
      have := congrArg (V.red i) (h j).1
      rw [hV.addLe _ _ _ (((gp i).1 q).trans hqMem29).le (hV.val_mul_le_one2 (ha i) (e1 i j)), hV.addLe _ _ _ (ha i) (e1 i j),
        k.poly i f _ _ (f1 i).1 hq, k.sum _ _ _ _ fun l _ => hV.val_mul_le_one2 (h1 l) (e1 i l), ← mul_assoc] at this
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [hV.addLe _ _ _ (h1 l) (e1 i l), k.poly i f _ _ (f1 i).1 (hp j l)]; rfl)
  have hPowRel : ∀ n : ℕ, IsCoefficientwiseReduction b (q ^ n) (q' ^ n) := fun n => by
    induction n with
    | zero => simpa using hPL.lift 1
    | succ n ih => rw [pow_succ, pow_succ]; exact hPL.addLe _ _ _ _ ih hq
  refine ⟨_, _, _, _, P, Q, hPL.matrixLift2 d (Matrix.of fun l j => p j l) _ fun l j => hp j l, hPowRel d, pow_ne_zero _ q0, ?_,
    d1, d2⟩
  simp only [Finset.univ_unique, Finset.prod_singleton] at u1
  refine mul_right_cancel₀ (b := aeval f (Q₀ default)) (fun h0 => tr ⟨_, (hPQSpec _).1, h0⟩) ?_
  rw [← map_mul, u1, map_mul, ← (hPQSpec _).2]
  ring

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
