/- Reading edition
Combines many structural hypotheses about point morphisms, Galois data, rule systems,
inertia finiteness and height bounds to derive coordinate vanishing from rule systems.
-/

import P.Arithmetic.C.ConicVertexCoordinatesAndCongruences

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial ConstantTuple2

theorem rule_to_coordinate_vanishing2 (h1 : PointMorphisms) (hOneAux3 : DimensionGainOfNonzeroEvaluation) (h1f : TranslatedWeightCongruenceMonotonicity) (h2 : hTwoLeC) (hGaloisInput : SizeAndRuleSystemWellFormed) (hGaloisStep : ExistsAdmissibleRuleParameters) (hStep4 : GridEvaluationLogHeightBound) (hGrowth : InertiaFiniteness)
    (hPowerLowerBound : StageRelativeDimensionGainBound) (hPowerStep : WittVanishingFromStageBounds) (hTopLeftEqOne : ConstantTupleScaleBounds) (hT : RuleSystemBaseWeightBound) (hV : conicApproxCertificate) (hR : conicCongruenceTransfer) : ruleToCoordinateVanishing := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hIndexJ hτ hLabelBound hM hLeJ
  have hkBound5 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := hGaloisInput ι κ φ n s k hι hκ hφ hn hnk hs
  have hSizeOne : 1 ≤ importedConstantSizeC k := le_trans hkBound5 hk.le
  have hJPos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hSizeOne) hIndexJ
  obtain ⟨x, hA, hG, -⟩ := hGaloisStep ι φ s k hι hφ hkBound5 hs g τ γ (fun j f => integerLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hLabelBound j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le, by
      rw [div_le_iff₀ hJPos]; linarith [((hLabelBound j hj).1 f).2.2.2]⟩, (hLabelBound j hj).2.2.1, (hLabelBound j hj).2.2.2⟩)
  have hM' : integerLogHeight M ≤ ((ruleSystem ι κ φ n s k x).k : ℝ) * J :=
    hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hJPos.le)
  have hJNonneg : ((F (ruleSystem ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hIndexJ
    exact_mod_cast (show F (importedConstantSizeC k) ≤ importedConstantC F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hSizeOne))
  obtain ⟨q, hq, hMBound3, hTwoLe7, imported_bound_spec⟩ := hF _ (hwf x) (hT ι κ φ n s k x hkBound5) J hJNonneg M hM hM'
  refine ⟨q, hq, hMBound3, hTwoLe7, ?_⟩
  intro y e ρ hYSpec hρ hRhoAux
  obtain ⟨p, hp, N, hNotDvdProduct, hkp, hkLe, hNSpec, hPrimeSpec⟩ := imported_bound_spec _ _
    (hV hStep4 hTopLeftEqOne ι κ φ n s k hι hκ hφ hn hnk hs (F (importedConstantSizeC k)) J pl w g τ γ M q y e ρ x hIndexJ hτ
      (fun j hj => ⟨(hLabelBound j hj).1, (hLabelBound j hj).2.1⟩) hMBound3 hYSpec (fun i => (hρ i).1) hRhoAux hA)
  refine ⟨p, hp, hNotDvdProduct, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hNotDvdProduct (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hDivEq2⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hRhoAux hz
  exact hPowerStep h1 hOneAux3 h1f h2 hGrowth hPowerLowerBound hTopLeftEqOne ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (vertexInput (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => integerLogHeight (vertexCoordValue (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => integerLogHeight (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hDivEq2 c⟩) (fun j _ f => by rw [totalDegree_X]; exact hkBound5) hkp hkLe hNSpec
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hPrimeSpec _ hrep) hA

end ArithmeticCore.E.PositivelyHomogeneous
