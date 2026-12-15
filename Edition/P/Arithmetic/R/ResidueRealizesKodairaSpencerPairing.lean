/- Reading edition
Shows the pole condition persists after adding a place with one more truncation level, and
proves a pairing given by a single residue is realized by a derivation lift with
prescribed pole.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace ResidueRealizationProof

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem upper_companion_zero2 (hR : residueLinear) (X : Frame k F) (P : Place5 k F) : X.residue4 P 0 = 0 := by
  have h := (hR k F X P 0 0 0).1
  simpa using h

theorem pole_condition_insert (hP : existsUniformizer) {a : Derivation ℤ F F} {D : Finset (Place5 k F)} {N : ℕ}
    (h : DerivationLocalBound a D (fun P => P.uniformizer5) N) (y : Place5 k F) :
    DerivationLocalBound a (insert y D) (fun P => P.uniformizer5) (N + 1) := by
  refine ⟨fun P hPNotMem3 => ⟨P.order_uniformizer hP, ?_⟩, fun P hPNotMem3 => h.2 P fun hm => hPNotMem3 (Finset.mem_insert_of_mem hm)⟩
  by_cases hD : P ∈ D
  · exact P.bounded_mono232 (by push_cast; omega) (h.1 P hD).2
  · exact P.bounded_mono232 (by push_cast; omega) (h.2 P hD)

end ResidueRealizationProof

theorem residue_realizes_pairing : ResidueRealizationStep := by
  intro hL hConsequence hDiffSpec hOrderBound hSumAux k F _ _ _ _ X d a y c hlift hModelBounds
  obtain ⟨⟨D, N, hBlockData⟩, -⟩ := hOrderBound k F X d a hlift
  have hLFirst := hL.valNeZero
  have hM := hL.existence3
  have hA := hL.dualSpan
  have hDz : ∀ P : Place5 k F, X.D P.uniformizer5 ≠ 0 ∧ X.K P = -(P.order3 (X.D P.uniformizer5)) := fun P =>
    X.canonical_order_eq_neg_order_deriv hL.valZero hL.valMul2 hL.valInv hL.valSub2 P (P.order_uniformizer hLFirst)
  have hPNotMem3 := ResidueRealizationProof.pole_condition_insert hLFirst hBlockData y
  let u : Place5 k F → F := fun P => if P = y then algebraMap k F c * P.uniformizer5⁻¹ else 0
  let h : Place5 k F → F := fun P => (u P - a P.uniformizer5) / X.D P.uniformizer5
  have hRRInsert := (hL.diffAux k F X (-X.K) (insert y D) h).2 ?_
  swap
  · intro q hq
    have hqMem : q ∈ X.R 2 0 := by
      have he : (1 : ℤ) • X.K + -(-X.K) = (2 : ℤ) • X.K + 0 := by
        rw [neg_neg, one_smul, two_smul, add_zero]
      unfold Frame.R at hq ⊢
      rwa [he] at hq
    have hsplit : ∀ P, X.residue4 P (h P * q) =
        X.residue4 P (u P * q / X.D P.uniformizer5) - X.residue4 P (q * a P.uniformizer5 / X.D P.uniformizer5) := by
      intro P
      have e : h P * q = u P * q / X.D P.uniformizer5 + algebraMap k F (-1) * (q * a P.uniformizer5 / X.D P.uniformizer5) := by
        simp only [h, map_neg, map_one]
        ring
      rw [e, (hL.basisData3 k F X P _ _ 0).1, (hL.basisData3 k F X P _ 0 (-1)).2]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ insert y D, X.residue4 P (u P * q / X.D P.uniformizer5) = c * differentialCoeff X 2 y.uniformizer5 y 0 q := by
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_insert_self y D)]
      · simp only [u, ↓reduceIte]
        rw [show algebraMap k F c * y.uniformizer5⁻¹ * q / X.D y.uniformizer5 =
            algebraMap k F c * (y.uniformizer5⁻¹ * q / X.D y.uniformizer5) by ring,
          (hL.basisData3 k F X y _ 0 c).2]
        congr 1
        unfold Frame.residue4 differentialCoeff
        rw [show y.uniformizer5⁻¹ * q / X.D y.uniformizer5 / X.D y.uniformizer5 =
            y.uniformizer5 ^ (-1 : ℤ) * (q / X.D y.uniformizer5 ^ (2 : ℤ)) by rw [zpow_neg_one, zpow_two]; ring,
          (hConsequence k F X y y.uniformizer5 (y.order_uniformizer hLFirst)).2.2.1]
        norm_num
      · intro P _ hPNeY
        simp only [u, hPNeY, ↓reduceIte, zero_mul, zero_div]
        exact ResidueRealizationProof.upper_companion_zero2 hL.basisData3 X P
    have h2 : ∑ P ∈ insert y D, X.residue4 P (q * a P.uniformizer5 / X.D P.uniformizer5) = derivationResidueSum X a q := by
      rw [hSumAux k F X d a (insert y D) (fun P => P.uniformizer5) (N + 1) hlift hPNotMem3 q hqMem]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold Frame.residue4
      congr 1
      ring
    rw [h1, h2, hModelBounds q hqMem, sub_self]
  obtain ⟨f, hfMem, hfN⟩ := hRRInsert
  have hTail : ∀ P : Place5 k F, P.OrderAtLeast3 0 (a P.uniformizer5 + f * X.D P.uniformizer5 - u P) := by
    intro P
    obtain ⟨hD0, hK⟩ := hDz P
    have hfh : P.OrderAtLeast3 (X.K P) (f - h P) := by
      by_cases hP : P ∈ insert y D
      · simpa [Finsupp.neg_apply] using hfMem P hP
      · have hf := hfN P hP
        simp only [Finsupp.neg_apply, neg_neg] at hf
        have hPNeY : P ≠ y := fun e => hP (e ▸ Finset.mem_insert_self y D)
        have ha : P.OrderAtLeast3 0 (a P.uniformizer5) := hBlockData.2 P fun e => hP (Finset.mem_insert_of_mem e)
        have hi : P.OrderAtLeast3 (X.K P) (X.D P.uniformizer5)⁻¹ := Or.inr (by rw [P.valuation_order_inv hM hD0, hK])
        have hh : P.OrderAtLeast3 (X.K P) (h P) := by
          have e : h P = -a P.uniformizer5 * (X.D P.uniformizer5)⁻¹ := by
            simp only [h, u, hPNeY, ↓reduceIte]
            ring
          rw [e]
          simpa using P.bounded_mul67 hM (P.bounded_neg7 hM ha) hi
        exact P.bounded_sub8 hM hA hf hh
    have e : a P.uniformizer5 + f * X.D P.uniformizer5 - u P = (f - h P) * X.D P.uniformizer5 := by
      simp only [h]
      rw [sub_mul, div_mul_cancel₀ _ hD0]
      ring
    rw [e]
    have hm := P.bounded_mul67 hM hfh (show P.OrderAtLeast3 (P.order3 (X.D P.uniformizer5)) (X.D P.uniformizer5) from Or.inr le_rfl)
    rw [hK] at hm
    simpa using hm
  have hDiffF := ((hDiffSpec k F X).2.1 f)
  refine ⟨a + scaledDerivation2 X f, fun c' => ?_, ?_, fun P hPNeY => ?_⟩
  · rw [Derivation.add_apply, hlift c', hDiffF.1 c']
    simp
  · have e : (a + scaledDerivation2 X f) y.uniformizer5 - c • y.uniformizer5⁻¹ = a y.uniformizer5 + f * X.D y.uniformizer5 - u y := by
      rw [Derivation.add_apply, hDiffF.2, Algebra.smul_def]
      simp [u]
    rw [e]
    exact hTail y
  · have e : (a + scaledDerivation2 X f) P.uniformizer5 = a P.uniformizer5 + f * X.D P.uniformizer5 - u P := by
      rw [Derivation.add_apply, hDiffF.2]
      simp [u, hPNeY]
    rw [e]
    exact hTail P

end ArithmeticCore.ValuedFunctionFields.Conjugation
