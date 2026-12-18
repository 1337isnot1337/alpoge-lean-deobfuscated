/- Reading edition
Shows each parameter of a rectangle representation has a computable bound, that derived
index types are admissible, and that matrix entries have annihilating polynomials and
definable log ratios. `htu2` is the bound for the s parameter. Names
`AuxiliaryParameters2`, `IsAdmissible8` and `IsRegularFamily2` are shared archive names.
-/

import P.Vojta.M.MatrixRatioClosureRules

noncomputable section

namespace ArithmeticCore.Vojta.LogHeightCombination

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData MatrixRatioRules
open BogomolovMiyaokaYauTheory.HasDefinableGraph (weightedMaxMinor distortionFactor weightedCramerRatio)

variable {P : Type} [HasSize P] {V : P → Type} (al : AlgebraicClosureRules) (hRatioRules : RatioClosureRules) (tr : LogRatioClosureRules) (mm : matrixHeightRatioRules)
  {S : P → AuxiliaryParameters2}

theorem size_rectangle_rep (T : AuxiliaryParameters2) :
    sz T = T.g + T.n₀ + T.n₁ + T.A + T.m + T.s + T.r + T.M + T.M' + T.M₁ + T.L + T.L' + T.L₁ := rfl

section

variable (hS : ShiftChainCondition S)
include hS

theorem shift_chain_condition_g : ShiftChainCondition fun π => (S π).g := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem param_n0_bounded : ShiftChainCondition fun π => (S π).n₀ := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem param_n1_bounded : ShiftChainCondition fun π => (S π).n₁ := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem shift_chain_condition_A : ShiftChainCondition fun π => (S π).A := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem shift_chain_condition_m : ShiftChainCondition fun π => (S π).m := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem htu2 : ShiftChainCondition fun π => (S π).s := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem param_r_bounded : ShiftChainCondition fun π => (S π).r := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem param_M_bounded : ShiftChainCondition fun π => (S π).M := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem param_Mprime_bounded : ShiftChainCondition fun π => (S π).M' := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega
theorem param_M1_bounded : ShiftChainCondition fun π => (S π).M₁ := hS.of_sz_le fun π => by rw [size_rectangle_rep, sz_nat]; omega

theorem dim_bounded {w : P → ℕ} (hw : ShiftChainCondition w) : ShiftChainCondition fun π => dim (S π).g (w π) := ((ShiftChainCondition.const 2).mul hw).sub2.mul (shift_chain_condition_g hS).sub2
theorem shift_chain_condition_weight_pred : ShiftChainCondition fun π => 2 * (S π).n₀ + (S π).n₁ - 1 := (((ShiftChainCondition.const 2).mul (param_n0_bounded hS)).add (param_n1_bounded hS)).sub2
theorem index_succ_bounded : ShiftChainCondition fun π => 2 * (S π).n₀ + (S π).n₁ + 1 :=
  (((ShiftChainCondition.const 2).mul (param_n0_bounded hS)).add (param_n1_bounded hS)).add (.const 1)

theorem span_data_few : IsAdmissible8 fun π => GeneratorData (S π) :=
  ((IsAdmissible8.fin (dim_bounded hS (param_n0_bounded hS))).abelianProd ((IsAdmissible8.fin (dim_bounded hS (param_n0_bounded hS))).abelianProd (IsAdmissible8.fin (dim_bounded hS (param_n1_bounded hS))))).sum2
    (((IsAdmissible8.fin (dim_bounded hS (.const 2))).abelianProd (IsAdmissible8.fin (dim_bounded hS (shift_chain_condition_weight_pred hS)))).sum2 (IsAdmissible8.fin (dim_bounded hS (index_succ_bounded hS))))

theorem matrix_index_few : IsAdmissible8 fun π => DiagramColumnIndex (S π) :=
  (IsAdmissible8.fin (dim_bounded hS (.const 2))).sum2 ((IsAdmissible8.fin (dim_bounded hS (shift_chain_condition_weight_pred hS))).abelianProd
    (((IsAdmissible8.fin (dim_bounded hS (index_succ_bounded hS))).arrow2 (span_data_few hS)).abelianProd (IsAdmissible8.fin (dim_bounded hS (index_succ_bounded hS)))))

end

variable (z : ∀ π, LaurentFiltrations (V π) (S π)) (ν : P → ℕ)

include al

theorem cone_generators_annihilated (i : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) (t : ∀ π, GeneratorData (S π)) :
    IsRegularFamily2 V fun π τ => ((z π).map τ.φ).coneGenerators (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).coneGenerators (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ _ t =>
    al.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).coneGenerators (ν (ρ π)) (i (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ t => ?_) fun _ _ ρ' _ t => ?_
  all_goals simp only [LaurentFiltrations.coneGenerators, LaurentFiltrations.map, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.map_apply]
  · exact al.mul (al.sub (al.mul (al.atom _) (al.atom _)) (al.mul (al.atom _) (al.atom _))) (al.atom _)
  · exact ite_of_predicate al _ (al.mul (al.atom _) (al.atom _)) al.zero
  · exact al.mul (al.atom _) (al.atom _)

theorem diagram_codes_annihilated (hS : ShiftChainCondition S) (i : ∀ π, Fin (dim (S π).g 2)) (t : ∀ π, DiagramColumnIndex (S π)) :
    IsRegularFamily2 V fun π τ => ((z π).map τ.φ).augmentedMinorMatrix2 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).augmentedMinorMatrix2 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ hρ t => ?_
  all_goals simp only [LaurentFiltrations.augmentedMinorMatrix2, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  · exact ite_of_predicate al _ al.one al.zero
  · exact al.det ((dim_bounded hS (index_succ_bounded hS)).comp hρ) fun _ _ ρ' _ j => updateCol_entry al
      (fun π τ => (((z (ρ (ρ' π))).map τ.φ).coneGenerators (ν (ρ (ρ' π)))).submatrix id (t (ρ' π)).2.1) _ _ _ _
      (cone_generators_annihilated al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (t (ρ' π)).2.1 (j π).2)
      (al.mul (al.atom fun π => (z (ρ (ρ' π))).A (i (ρ (ρ' π))) ((S (ρ (ρ' π))).σ (j π).1))
        (al.atom fun π => (z (ρ (ρ' π))).D (t (ρ' π)).1 ((S (ρ (ρ' π))).σ (j π).1)))

theorem coord_annihilated (hS : ShiftChainCondition S) (t : ∀ π, GeneratorData (S π)) (j : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) :
    IsRegularFamily2 V fun π τ => ((z π).map τ.φ).coordinates4 (ν π) (t π) (j π) := by
  simp only [LaurentFiltrations.coordinates4]
  exact al.div (al.det (dim_bounded hS (index_succ_bounded hS)) fun _ _ ρ _ l => updateRow_entry al
      (fun π τ => ((z (ρ π)).map τ.φ).E.submatrix id (S (ρ π)).σ) _ _ _ _
      (al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))
      (cone_generators_annihilated al (fun π => z (ρ π)) (fun π => ν (ρ π)) (fun π => (l π).2) fun π => t (ρ π)))
    (al.det (dim_bounded hS (index_succ_bounded hS)) fun _ _ ρ _ l => al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))

include hRatioRules

theorem width_ratio_form (m : P → ℕ → ℕ) (j : P → ℕ) (hm : ShiftChainCondition fun π => m π (j π)) (t : ∀ π, GeneratorData (S π)) :
    IsRatioOfValuationSuprema V fun π τ => ((z π).map τ.φ).inversePowerWeights τ.v (m π) (j π) (t π) :=
  hRatioRules.elim (f := fun π τ t => ((z π).map τ.φ).inversePowerWeights τ.v (m π) (j π) t) t
    (fun _ _ ρ hρ _ => hRatioRules.inv (hRatioRules.pow (hRatioRules.atom (al.atom fun π => (z (ρ π)).q)) (hm.comp hρ))) fun _ _ ρ _ t =>
    hRatioRules.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).inversePowerWeights τ.v (m (ρ π)) (j (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ _ => hRatioRules.inv (hRatioRules.atom (al.atom fun π => (z (ρ (ρ' π))).q))) fun _ _ _ _ _ => hRatioRules.zero

include tr in
theorem thickening_log_ratio (hS : ShiftChainCondition S) (m : P → ℕ → ℕ) {c : P → ℕ} (hc : ShiftChainCondition c) (hm : ∀ π j, m π j ≤ c π) :
    IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).squareThickening τ.v (ν π) (m π) :=
  tr.log (hRatioRules.max hRatioRules.one (hRatioRules.many
    (I := fun π => GeneratorData (S π) × {j : Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1)) // j.1 < ν π})
    (f := fun π τ x => τ.v (((z π).map τ.φ).coordinates4 (ν π) x.1 x.2) * ((z π).map τ.φ).inversePowerWeights τ.v (m π) x.2.1 x.1)
    ((span_data_few hS).abelianProd ((IsAdmissible8.fin (dim_bounded hS (index_succ_bounded hS))).subtype2 _)) fun _ _ ρ hρ x => hRatioRules.mul
      (hRatioRules.atom (coord_annihilated al (fun π => z (ρ π)) (fun π => ν (ρ π)) (hS.comp hρ) (fun π => (x π).1) fun π => (x π).2))
      (width_ratio_form al hRatioRules (fun π => z (ρ π)) (fun π => m (ρ π)) (fun π => (x π).2.1)
        ((hc.comp hρ).of_le2 fun _ => hm _ _) fun π => (x π).1)).1)

include mm

theorem entry_ratio_form (hS : ShiftChainCondition S) (t : ∀ π, DiagramColumnIndex (S π)) : IsRatioOfValuationSuprema V fun π τ => ((z π).map τ.φ).diagramColumnWeight τ.v (ν π) (t π) :=
  hRatioRules.elim (f := fun π τ t => ((z π).map τ.φ).diagramColumnWeight τ.v (ν π) t) t (fun _ _ _ _ _ => hRatioRules.one) fun _ _ ρ hρ _ =>
    hRatioRules.inv (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).coneGenerators (ν (ρ π))) (fun _ _ => 1)
      ((dim_bounded hS (index_succ_bounded hS)).comp hρ) (span_data_few (hS.comp hρ)) (fun _ _ ρ' _ j =>
        cone_generators_annihilated al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (j π).2)
      fun _ _ _ _ _ => hRatioRules.one).1

include tr

theorem double_threshold_log_ratio (hS : ShiftChainCondition S) : IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).logMaxPairingNorm τ.v (ν π) :=
  tr.log (hRatioRules.max hRatioRules.one (hRatioRules.many (f := fun π τ a => weightedCramerRatio τ.v (((z π).map τ.φ).augmentedMinorMatrix2 (ν π))
    (((z π).map τ.φ).diagramColumnWeight τ.v (ν π)) (((z π).map τ.φ).p a)) (IsAdmissible8.fin (param_r_bounded hS)) fun _ _ ρ hρ a =>
      (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).augmentedMinorMatrix2 (ν (ρ π))) (fun π τ => ((z (ρ π)).map τ.φ).diagramColumnWeight τ.v (ν (ρ π)))
        ((dim_bounded hS (.const 2)).comp hρ) (matrix_index_few (hS.comp hρ))
        (fun _ _ ρ' hRhoInj j => diagram_codes_annihilated al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (hS.comp (hρ.comp hRhoInj))
          (fun π => (j π).1) fun π => (j π).2)
        fun _ _ ρ' hRhoInj j => entry_ratio_form al hRatioRules mm (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π)))
          (hS.comp (hρ.comp hRhoInj)) j).2.2 (fun π τ => ((z (ρ π)).map τ.φ).p (a π))
        ⟨IsAdmissible8.fin ((dim_bounded hS (.const 2)).comp hρ),
          al.atom fun p : Σ π, Fin (dim (S (ρ π)).g 2) => (z (ρ p.1)).p (a p.1) p.2⟩).1)

end ArithmeticCore.Vojta.LogHeightCombination
