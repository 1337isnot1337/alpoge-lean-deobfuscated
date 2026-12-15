/- Reading edition
Describes evaluation of the wide preimage of a family on nondegenerate inputs over the
layered box, relating it to weighted copies of the original family.
-/

module

public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.PrimeCoordinates.D.DigitCombinationGramIdentities
public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModulusBounds3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem segment_coefficient_le_one (l : Fin (segmentDegree β r + 1)) : levelFraction β r l ≤ 1 := by
  unfold levelFraction shiftedLevelCount
  rcases Nat.eq_zero_or_pos (segmentDegree β r + 2 * r) with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (show segmentDegree β r - (l : ℕ) + r ≤ segmentDegree β r + 2 * r by omega)

theorem wide_preimage_box_eval {Q : ℕ} [NeZero Q] (F : Φ × Fin (r + 1) → StructuralData w (ZMod Q))
    (X : SampleDomain → GridParameters Φ β r → ZMod Q) (hX : Uniform2 X) :
    (stackScaledComap (β := β) (StructuralData.stack F)).Y X =
      (StructuralData.stack fun x : GridParameters Φ β r => StructuralData.smul (levelFraction β r x.2) (F x.1)).Y X := by
  classical
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun x o => X o x)).1 hX
  obtain ⟨ℒ, hFamilySpec, hsub, -, -⟩ := exists_common_flat_subcone hI
    (𝒦 := fun x => {y | ∃ a b : ℝ≥0, y = a • (F x.1).Y (fun o => X o x) ⊞₂ b • (0 : w.A.M.F)})
    (fun x => flat_subcone_two_generators _ _) (by
      rintro x y ⟨a, b, rfl⟩
      rw [MetricCone.smul_zero2, box_zero]
      exact ⟨InFixedPolar.smul (polar_of_firstMoment_eq_zero ((F x.1).mean _ (hU x))) a,
        (stabilizer_fixed_closed_subcone _).1.smul a _ ((F x.1).fix _ (hU x))⟩)
  have hu : ∀ x : GridParameters Φ β r, levelFraction β r x.2 • (F x.1).Y (fun o => X o x) ∈ ℒ := fun x =>
    hsub x ⟨levelFraction β r x.2, 0, by rw [MetricCone.smul_zero2, box_zero]⟩
  show coneSum Finset.univ (fun l => levelFraction β r l • coneSum Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
    coneSum Finset.univ fun x : GridParameters Φ β r => levelFraction β r x.2 • (F x.1).Y fun o => X o x
  rw [boxSum_prod hFamilySpec _ hu]
  exact finsetBoxSum_congr fun l _ => ZeroEstimates.smul_box_sum _ _ _

end ZetaTheory.SieveParams.ModulusBounds3
