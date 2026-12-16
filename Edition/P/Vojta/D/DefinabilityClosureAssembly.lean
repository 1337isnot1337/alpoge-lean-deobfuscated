/- Reading edition
Combines list enumeration specifications, logarithmic iterate domination and box
compatibility data to prove the definability closure statement.
-/

import P.Vojta.D.DefinabilityClosureBounds
noncomputable section
namespace ArithmeticCore.Vojta
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable DefinabilityClosureProof

theorem definability_closure_statement_holds : DefinabilityClosureStatement := by
  intro T S C
  obtain ⟨DominatesLogIterates, hListSpec5, hListProp⟩ := S.list
  obtain ⟨N, cN, hN⟩ := exists_computable_negation C
  obtain ⟨Z, hZComp, hZSpec⟩ := exists_computable_zeroSet T
  obtain ⟨A, hAComp, hA⟩ := exists_computable_conjunction T
  obtain ⟨U, hUComp, hU⟩ := exists_computable_projection T
  obtain ⟨MainReduction3, hProgN, hNProg⟩ := S.prog _ _ N cN
  obtain ⟨IntGL, hProgZ, hZProg⟩ := S.prog _ _ Z hZComp
  obtain ⟨aBound, hProgA, hAProg⟩ := S.prog _ _ A hAComp
  obtain ⟨levelSubgroup3, hProgU, hGU⟩ := S.prog _ _ U hUComp
  have hShiftZ : ShiftChainCondition fun b : ℕ => IntGL (DominatesLogIterates (b + (DominatesLogIterates (b * b + b) + 2) ^ 2)) := by fun_prop
  have hShiftAux : ShiftChainCondition fun b : ℕ => levelSubgroup3 ((b + DominatesLogIterates ((b + 2) ^ 2 + 1) + 1) ^ 2) := by fun_prop
  have hShiftA : ShiftChainCondition fun b : ℕ => aBound (DominatesLogIterates b) := by fun_prop
  refine ⟨fun b => encode ([[(false, [])]] : List SignedPolynomialCode) + IntGL (DominatesLogIterates (b + (DominatesLogIterates (b * b + b) + 2) ^ 2)) + MainReduction3 b +
    aBound (DominatesLogIterates b) + levelSubgroup3 ((b + DominatesLogIterates ((b + 2) ^ 2 + 1) + 1) ^ 2),
    ((((ShiftChainCondition.const _).add hShiftZ).add hProgN).add hShiftA).add hShiftAux, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun V p b => DefinabilityClosureProof.IsBoundedDiophantine.mono (constant_relation_bound V p) (by omega)
  · exact fun V p b hp => DefinabilityClosureProof.IsBoundedDiophantine.mono (zero_set_bound T hListProp hZSpec hZProg V p b hp) (by omega)
  · exact fun V R b h => DefinabilityClosureProof.IsBoundedDiophantine.mono (negation_bound hN hNProg V R b h) (by omega)
  · exact fun V J _ R b hbLe h => DefinabilityClosureProof.IsBoundedDiophantine.mono (forall_bound hA hAProg hListProp V J R b hbLe h) (by omega)
  · exact fun V W R b h => DefinabilityClosureProof.IsBoundedDiophantine.mono (exists_bound6 S hU hGU hListProp V W R b h) (by omega)
  · intro V R e b h he
    obtain ⟨E, hE, hR⟩ := reindex_bound S hU hGU hListProp V R e b h he
    exact ⟨E, hE.trans (by omega), hR⟩

end ArithmeticCore.Vojta
