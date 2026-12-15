/- Reading edition
Proves a consequence of the standing context by deducing characteristic zero for the
constant field and transferring it to the function field through the injective algebra
map.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem char_zero_consequence_holds : SquareModelExistsStep := by
  intro c k F _ _ _ hc X
  have : CharZero k := hc.charZero3
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨G, _, _, _, _, _, _, hG, hE⟩ := c.auxD k F (AlgebraicClosure F)
  obtain ⟨hD, hA⟩ := c.frameSetup k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨hP, hU⟩ := c.localBase k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨D', hD'⟩ := hD X.D
  have key : ∀ (P : Place5 k F) (P' : Place5 (AlgebraicClosure F) G),
      (∀ f, P'.order3 (algebraMap F G f) = P.order3 f) ↔ P'.R.comap (algebraMap F G) = P.R := by
    intro P P'
    constructor
    · intro h
      ext f
      rw [ValuationSubring.mem_comap, c.hMemIff _ _ P', c.hMemIff _ _ P]
      unfold Place5.OrderAtLeast3
      rw [h f, map_eq_zero]
    · intro h
      rcases hP P' with ⟨P₀, h₀, h₁⟩ | h₀
      · obtain rfl : P₀ = P := place_ext (h₀.symm.trans h)
        exact h₁
      · refine absurd ?_ P.ne_top
        rw [← h, eq_top_iff]
        intro f _
        rw [ValuationSubring.mem_comap, c.hMemIff _ _ P']
        exact h₀ f
  refine ⟨{ Φ := AlgebraicClosure F, G := G, i := IsScalarTower.toAlgHom k F _, j := IsScalarTower.toAlgHom k F G
            Y := ⟨algebraMap F G X.x, D', by rw [hD', X.hD, map_one]⟩
            algebraic3 := fun e => ?_
            genus_eq := c.localLift2 k F (AlgebraicClosure F) G hc hG hE
            inj := hE.2
            frame := ⟨rfl, hD'⟩
            slot_optional_label_card_le := fun P' => (hP P').imp (fun ⟨P, _, h⟩ => ⟨P, h⟩) id
            above := fun P => ?_
            exists_dualising_nodal_derivation2 := fun d a h => ?_ }⟩
  · obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) e
    exact ⟨p, hp, he⟩
  · obtain ⟨P', h, hu⟩ := hU P
    exact ⟨P', (key P P').2 h, fun P'' h'' => hu P'' ((key P P'').1 h'')⟩
  · obtain ⟨a', ha', -⟩ := c.setupA F (AlgebraicClosure F) a
    obtain ⟨A, h₁, h₂⟩ := hA a a' d h fun e => by
      rw [IsScalarTower.algebraMap_apply k F (AlgebraicClosure F), ha', h e, ← IsScalarTower.algebraMap_apply]
    exact ⟨a', A, h₂, ha', h₁⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
