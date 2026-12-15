/- Reading edition
Shows that a local product expansion with suitable moduli and nondegenerate inputs gives a
combined approximant whose path approximation error adds a √card term.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.R.RegularFamilyUniqueness
public import P.Zeta.A.ApproximantComparisonAcrossPrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

def combinedApproximantClaim : Prop :=
  ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : ℕ} [NeZero q]
    {D₁ R₁ o ε D R : ℝ}, HasLocalProductExpansion w sc h η P (fun _ => q) D₁ R₁ o ε → PrimePowerApproximation.isAdmissible2 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.VanishingWeights sc Q ((P α).toBoundedStep h η))) →
    D₁ ≤ D → R₁ ≤ R →
    ∀ (J : ∀ α, w.VanishingWeights sc q ((P α).toBoundedStep h η)) (X : ∀ α, SampleDomain → ZMod q), Uniform2 (fun ω α => X α ω) →
      w.PathApproximation (w.combinedApproximant J X) R D (o + ε * Real.sqrt (Fintype.card σ) + 2 * (Fintype.card σ : ℝ) / sc.T)

theorem combined_approximant_holds : combinedApproximantClaim := by
  intro w sc h η σ _ _ P q _ D₁ R₁ o ε D R st hT hPrimeAux hQ hD hR J X hX
  choose ζ hζ _ using fun α => PrimePowerApproximation.exists_regular_of_approximant hT hPrimeAux (J α)
  have hcell : ∀ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ 2 / sc.T := by
    intro α
    obtain ⟨Q, _, hQLower, hQBound, ⟨hQSpec⟩⟩ := hQ α
    have hn := PrimePowerApproximation.regular_families_close hQLower hQBound hQSpec (st.ζ α) (ζ α) (X α) ((nondegenerate_family_iff.mp hX).1 α)
    have hY : (ζ α).Y (X α) = (J α).Y (X α) := congrArg (fun F : StructuralData w (ZMod q) => F.Y (X α)) (hζ α)
    rw [← hY]
    exact hn
  have hpi : dist ((StructuralData.stack fun α => (st.ζ α).toStructuralData).Y fun o α => X α o) (w.combinedApproximant J X) ≤
      (Fintype.card σ : ℝ) * (2 / sc.T) := by
    show dist (coneSum Finset.univ fun α => (st.ζ α).Y (X α)) (coneSum Finset.univ fun α => (J α).Y (X α)) ≤ _
    refine (ZetaTheory.ApproximantComparison.dist_finset_box_sum_le4 Finset.univ _ _).trans ?_
    calc ∑ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ ∑ _α : σ, 2 / sc.T :=
          Finset.sum_le_sum fun α _ => hcell α
      _ = (Fintype.card σ : ℝ) * (2 / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : dist (st.y.Y fun o α => X α o) (w.combinedApproximant J X) ≤
      ε * Real.sqrt (Fintype.card σ) + (Fintype.card σ : ℝ) * (2 / sc.T) :=
    (dist_triangle _ _ _).trans (add_le_add (st.controlled_approx_of_same_point _ hX) hpi)
  refine Setup2.PathApproximation.mono _ (Setup2.PathApproximation.of_dist_le3 _ (st.rat _ hX) hd) hR hD (le_of_eq ?_)
  ring

end ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
