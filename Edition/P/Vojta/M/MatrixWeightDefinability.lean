/- Reading edition
Proves bounded dimensions and finite index types, annihilated matrix entries and rows, and
sup-ratio definability of weighted matrix entries and totals, which assemble into
definable logarithmic height terms.
-/

import P.Vojta.M.MatrixRatioClosureRules

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities MatrixRatioRules
open BogomolovMiyaokaYauTheory.HasDefinableGraph (weightedMaxMinor)

namespace MatrixWeightDefinability

variable {P : Type} [HasSize P] {V : P → Type} (al : AlgebraicClosureRules) (hAtom2 : RatioClosureRules) (mm : matrixHeightRatioRules) (ratioRule2 : weightRatioRule)
  {g r s M : P → ℕ}

theorem bounded_dim (hg : ShiftChainCondition g) (w : ℕ) : ShiftChainCondition fun π => dim (g π) w := (ShiftChainCondition.const _).mul hg.sub2

theorem finiteBounded_index (hr : ShiftChainCondition r) (hM : ShiftChainCondition M) : IsAdmissible8 fun π => MinorRowIndex (r π) (M π) :=
  ((IsAdmissible8.fin hr).arrow2 (IsAdmissible8.fin hM)).abelianProd (IsAdmissible8.fin hr)

include al

theorem annihilated_entry (hr : ShiftChainCondition r) (A A' : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (x : ∀ π, MinorRowIndex (r π) (M π))
    (j : ∀ π, Fin (M π)) : IsRegularFamily2 V fun π τ => columnReplacementDet ((A π).map τ.φ) ((A' π).map τ.φ) (x π) (j π) :=
  al.det (M := fun π τ => (((A π).map τ.φ).submatrix id (x π).1).updateCol (x π).2 fun l => (A' π).map τ.φ l (j π))
    hr fun _ _ ρ _ i => updateCol_entry al (fun π τ => ((A (ρ π)).map τ.φ).submatrix id (x (ρ π)).1)
      (fun π τ l => (A' (ρ π)).map τ.φ l (j (ρ π))) _ _ _
      (al.atom fun π => A (ρ π) (i π).1 ((x (ρ π)).1 (i π).2)) (al.atom fun π => A' (ρ π) (i π).1 (j (ρ π)))

theorem annihilated_row (hg : ShiftChainCondition g) (z : ∀ π, FrameEvaluationMatrices (V π) (g π) (s π) (M π)) (t : ∀ π, TripleMinorIndex (g π) (M π))
    (j : ∀ π, Fin (M π)) : IsRegularFamily2 V fun π τ => ((z π).map τ.φ).row (t π) (j π) :=
  have h := bounded_dim hg
  al.mul (al.sub
    (al.mul (annihilated_entry al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).1) j)
      (annihilated_entry al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).2.1) j))
    (al.mul (annihilated_entry al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).2.1) j)
      (annihilated_entry al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).1) j)))
    (annihilated_entry al (h 17) (fun π => (z π).C) (fun π => (z π).C) (fun π => (t π).2.2) j)

include hAtom2 ratioRule2

theorem supRatio_weighted_entry (hr : ShiftChainCondition r) (hs : ShiftChainCondition s) (hM : ShiftChainCondition M) (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π))
    (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) (w : ℕ) (x : ∀ π, MinorRowIndex (r π) (M π)) :
    IsRatioOfValuationSuprema V fun π τ => inverseWeightedMinorNorm τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w) (x π) :=
  hAtom2.inv (hAtom2.many (f := fun π τ j => τ.v (columnReplacementDet ((A π).map τ.φ) ((A π).map τ.φ) (x π) j) *
    wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w j) (IsAdmissible8.fin hM) fun _ _ ρ hρ j => hAtom2.mul
      (hAtom2.atom (annihilated_entry al (hr.comp hρ) (fun π => A (ρ π)) (fun π => A (ρ π)) (fun π => x (ρ π)) j))
      (ratioRule2 _ _ _ _ (fun _ => w) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (.const w))).1

theorem supRatio_row_weight (hg : ShiftChainCondition g) (hs : ShiftChainCondition s) (hM : ShiftChainCondition M) (z : ∀ π, FrameEvaluationMatrices (V π) (g π) (s π) (M π))
    (t : ∀ π, TripleMinorIndex (g π) (M π)) : IsRatioOfValuationSuprema V fun π τ => ((z π).map τ.φ).tripleWeight τ.v (t π) :=
  have h := bounded_dim hg
  hAtom2.mul (hAtom2.mul
    (supRatio_weighted_entry al hAtom2 ratioRule2 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).1)
    (supRatio_weighted_entry al hAtom2 ratioRule2 (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).2.1))
    (supRatio_weighted_entry al hAtom2 ratioRule2 (h 17) hs hM (fun π => (z π).C) (fun π => (z π).b) (fun π => (z π).ξ) 17 fun π => (t π).2.2)

include mm

omit al hAtom2 in
theorem supRatio_weighted_matrix (hr : ShiftChainCondition r) (hs : ShiftChainCondition s) (hM : ShiftChainCondition M) (z : ∀ π, FrameEvaluationMatrices (V π) (g π) (s π) (M π)) (w : ℕ)
    (A : ∀ π (τ : ValuedPoint (V π)), Matrix (Fin (r π)) (Fin (M π)) τ.k)
    (hA : ForallComputablePullback (fun π => Fin (r π) × Fin (M π)) fun _ _ ρ j =>
      IsRegularFamily2 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) :
    IsRatioOfValuationSuprema V fun π τ => weightedMaxMinor τ.v (A π τ) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) :=
  (mm P V _ r A (fun π τ => wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) hr (IsAdmissible8.fin hM) hA fun _ _ ρ hρ j =>
    ratioRule2 _ _ _ _ (fun _ => w) (fun π => (z (ρ π)).b) (fun π => (z (ρ π)).ξ) j (hs.comp hρ) (.const w)).1

theorem supRatio_total_weight (hg : ShiftChainCondition g) (hs : ShiftChainCondition s) (hM : ShiftChainCondition M) (z : ∀ π, FrameEvaluationMatrices (V π) (g π) (s π) (M π)) :
    IsRatioOfValuationSuprema V fun π τ => ((z π).map τ.φ).weightedGeneratorSup τ.v :=
  have h := bounded_dim hg
  (hAtom2.many (I := fun π => Fin (dim (g π) 32) → TripleMinorIndex (g π) (M π))
    (f := fun π τ a => weightedMaxMinor τ.v (((z π).map τ.φ).row.submatrix a id) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ 32) *
      ∏ i, ((z π).map τ.φ).tripleWeight τ.v (a i))
    ((IsAdmissible8.fin (h 32)).arrow2 ((finiteBounded_index (h 7) hM).abelianProd ((finiteBounded_index (h 7) hM).abelianProd (finiteBounded_index (h 17) hM))))
    fun _ _ ρ hρ a => hAtom2.mul
      (supRatio_weighted_matrix mm ratioRule2 ((h 32).comp hρ) (hs.comp hρ) (hM.comp hρ) (fun π => z (ρ π)) 32
        (fun π τ => ((z (ρ π)).map τ.φ).row.submatrix (a π) id) fun _ _ ρ' hRhoInj3 j =>
          annihilated_row al (hg.comp (hρ.comp hRhoInj3)) (fun π => z (ρ (ρ' π))) (fun π => a (ρ' π) (j π).1) fun π => (j π).2)
      ((hAtom2.many (f := fun π τ i => ((z (ρ π)).map τ.φ).tripleWeight τ.v (a π i)) (IsAdmissible8.fin ((h 32).comp hρ))
        fun _ _ ρ' hRhoInj3 i => supRatio_row_weight al hAtom2 ratioRule2 (hg.comp (hρ.comp hRhoInj3)) (hs.comp (hρ.comp hRhoInj3)) (hM.comp (hρ.comp hRhoInj3))
          (fun π => z (ρ (ρ' π))) fun π => a (ρ' π) (i π)).2.2 fun _ => Finset.univ)).1

end MatrixWeightDefinability

open MatrixWeightDefinability in
theorem log_definable_terms : gramRuleStatement := fun al hAtom2 tr mm ratioRule2 _ _ _ _ _ _ z hg hs hM =>
  ⟨tr.neg (tr.log (supRatio_weighted_matrix mm ratioRule2 hg hs hM z 1 (fun π τ => (z π).V₁.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₁ (j π).1 (j π).2)),
    tr.neg (tr.log (supRatio_weighted_matrix mm ratioRule2 (bounded_dim hg 2) hs hM z 2 (fun π τ => (z π).V₂.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₂ (j π).1 (j π).2)),
    tr.max tr.zero (tr.neg (tr.log (supRatio_total_weight al hAtom2 mm ratioRule2 hg hs hM z)))⟩

end ArithmeticCore.Vojta
