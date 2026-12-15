/- Reading edition
Derives bounded theta relations at each level divisible by the combined level, and uniform
relation bounds with cumulative tower budgets, from a uniform Fourier determination
hypothesis.
-/

module
public import P.AbelianHeights.B.BoundedRelationsFromFourierVanishing
public import P.AbelianHeights.I.InductiveThetaRelationDegeneration

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

variable {g M : ℕ}

theorem allThetaRelationsBounded_of_uniform {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : uniformFourierDetermination level slope)
    (hM : 0 < M) (hdvd : combinedLevel level g ∣ M) : allThetaRelationsBounded g M (cumulativeBound2 slope g M) := by
  obtain ⟨hpos, h4, hLevelBound⟩ := h g
  obtain ⟨hNextLevelPos, -, hNextLevelBound⟩ := h (g + 1)
  have hLevelDvdM : level g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hLevelSuccDvd : level (g + 1) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  have hMaxSlopeBound : lowFourierVanishingImpliesZero g M (max 1 (slope g M)) := (hLevelBound M hM hLevelDvdM).mono (le_max_right _ _)
  have hv' : lowFourierVanishingImpliesZero (g + 1) M (max 1 (slope (g + 1) M)) :=
    (hNextLevelBound M hM hLevelSuccDvd).mono (le_max_right _ _)
  have h1 : 1 ≤ max 1 (slope g M) := le_max_left _ _
  have hOneLeNextMaxSlope : 1 ≤ max 1 (slope (g + 1) M) := le_max_left _ _
  have hFourDvdM : 4 ∣ M := h4.trans hLevelDvdM
  unfold cumulativeBound2
  refine ⟨fun a => ?_, fun f => ?_, fun E => ?_, fun f c => ?_⟩
  · exact (thetaConstant_hasBoundedThetaRelation hM hMaxSlopeBound h1 a).mono (by omega)
  · have hFunctionBound := frameTheta_hasBoundedThetaRelation hM hMaxSlopeBound h1 f
    exact hFunctionBound.mono (by omega)
  · exact (jacobianTheta_hasBoundedThetaRelation hM hMaxSlopeBound h1 E).mono (by omega)
  · exact (isExceptionalOn_of_extended_relations hM hFourDvdM (fun a => thetaConstant_hasBoundedThetaRelation hM hv' hOneLeNextMaxSlope a) f c).mono (by omega)

theorem uniformRelationBounds_of_uniform {level : ℕ → ℕ} {slope : ℕ → ℕ → ℕ} (h : uniformFourierDetermination level slope) :
    uniformRelationBounds (combinedLevel level) (cumulativeTowerBudget slope) := by
  intro g
  refine ⟨Nat.mul_pos (h g).1 (h (g + 1)).1, fun M hM hdvd => ?_⟩
  have hle : cumulativeBound2 slope g M ≤ cumulativeTowerBudget slope (g + M) := by
    unfold cumulativeTowerBudget
    calc cumulativeBound2 slope g M ≤ ∑ M' ∈ Finset.range (g + M + 1), cumulativeBound2 slope g M' :=
          Finset.single_le_sum (f := fun M' => cumulativeBound2 slope g M') (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ ∑ g' ∈ Finset.range (g + M + 2), ∑ M' ∈ Finset.range (g + M + 1), cumulativeBound2 slope g' M' :=
          Finset.single_le_sum (f := fun g' => ∑ M' ∈ Finset.range (g + M + 1), cumulativeBound2 slope g' M')
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨c1, c2, hEBound, hLastBound⟩ := allThetaRelationsBounded_of_uniform h hM hdvd
  exact ⟨fun a => (c1 a).mono hle, fun f => (c2 f).mono hle, fun E => (hEBound E).mono hle,
    fun f c => (hLastBound f c).mono hle⟩

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
