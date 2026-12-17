/- Reading edition
Derives the frame height criterion for the unrestricted set from assumed rational-case,
model-estimate, support, and transfer inputs. The tower reduction and bounded-data
finiteness enter through those hypotheses, not as results proved here.
-/

module
public import P.Vojta.A.AuxiliaryTowerCriterionAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData Height
open ArithmeticCore.UniformSelection.Core (ImportedModel)

theorem frame_height_criterion_reduction : frameHeightCriterionReduction := by
  intro hRatCase hModelEstimate hSupport26 hTransfer γ Φ B _ _ _ s 𝓜 I hs htSpec hModelData δ hδ C
  obtain ⟨D, c₀, hDEst⟩ := hRatCase γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, hWBound⟩ := hDEst l
  obtain ⟨e, he⟩ := hModelEstimate γ Φ B s 𝓜 I htSpec hModelData n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', hRhoPos, hRhoSpec⟩ := he {κ | κ.Admissible3 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (hSupport26 Φ B s l c₀ W (W * d + 1)) (hWBound (W * d + 1) I htSpec) r hr
  have hWdPos : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min hRhoPos (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v hDiscr hSetup hc hComparisonStep hv hDNe hW hELocal a b hSumAux
  have hUnit : IsUnit (evaluationHom2 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDNe
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (htSpec F c t ϑ v hSetup hUnit hW hELocal).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', hBound⟩ :=
    hTransfer γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at hBound
  have hdOne : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min hRhoPos (by positivity)
  have hMinLeInv : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hWdPos]; exact_mod_cast Nat.succ_pos _
  have hOneLeMinJ : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have hOneLeJ : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have hLogHeightBound : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := hv f
    simp only [StatementData.ht, hd] at h
    have hdPos : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ hdPos] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hdPos.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => hLogHeightBound f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have hRatioNonneg : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hRatioLeOne : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hWdPos]; push_cast; linarith
  have hScaledSumLe : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH hRatioNonneg]
  have hDiscrLeJ : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have hWdNonneg : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left hDiscr hWdNonneg
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right hMinLeInv (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hWdNonneg, mul_le_mul_of_nonneg_right hRatioLeOne (by linarith : (0 : ℝ) ≤ J)]
  have hdJNonneg : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hSumAux (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl hdJNonneg
  have hMulLe := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine hRhoSpec F hd J c t ϑ v u a' b' (hDiscr.trans ?_) hSetup (fun g => (hc g).trans ?_) hComparisonStep hv ?_ hDNe hW hELocal
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at hBound
    have hJLeDJ : J ≤ d * J := by nlinarith
    linarith

end ArithmeticCore.V.AuxiliaryTower
