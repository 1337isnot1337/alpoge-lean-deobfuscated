/- Reading edition
Computes total weights of profiles supported at level zero and of indicator profiles,
extracts pairwise independence from mutual independence, and lower-bounds a Gram pairing
by the indicator total weight minus T⁻⁵.
-/

module
public import P.AuxiliaryBounds.I.IndependentSphereCapReplacement
import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.BlockCancellation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem totalWeight_eq_zero_level {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n : ℕ} (hn : 1 ≤ n) :
    totalWeight5 n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold totalWeight5
  refine Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem totalWeight_indicator_profile_eq_one (g : ExtendedGridPoint) (iA : ℕ) (Q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    totalWeight5 n (interiorBandProfile g iA Q) = totalWeight5 1 (interiorBandProfile g iA Q) := by
  have ha : ∀ m, m ≠ 0 → interiorBandProfile g iA Q m = 0 := fun m hm => by
    funext μ
    simp [interiorBandProfile, ExtendedGridPoint.bandIndicatorProfile, hm]
  rw [totalWeight_eq_zero_level ha hn, totalWeight_eq_zero_level ha le_rfl]

private theorem indep_of_mutuallyIndep {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z)
    {j k : σ} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, hIndexDepends⟩ := h.exists_injective_variable_code
  have h' := (indep_of_disjoint_supports (hIndexDepends j) (hIndexDepends k) (hd hjk)).rename2 g⁻¹
  have e : ∀ {Θ : Type} (Y : SampleDomain → Θ), rename2 g⁻¹ (rename2 g Y) = Y := fun Y => by
    simpa using Locality.rename_rename_inv g⁻¹ Y
  rwa [e, e] at h'

theorem totalWeight_sub_le_gram_partition {w : Setup2 L} {c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.IsAdmissibleExtension N) (coordFamily2 : ∀ α, SampleDomain → ResidueVector w.D (N α)) (hL : Uniform2 (fun o α => coordFamily2 α o)) (α : κ) :
    totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) - (sc.T ^ 5)⁻¹ ≤ pairing2 (K.U.sumAdmissibleExtensions N hN coordFamily2) (partitionValue w.W (coordFamily2 α)) := by
  classical
  haveI : w.W.IsDense := Ext.isDense _
  obtain ⟨Λ, hLambdaGood, -⟩ := K.good κ N id Function.injective_id hN
  have hOutputEqModel : K.U.sumAdmissibleExtensions N hN coordFamily2 = Λ.point2 coordFamily2 := (hLambdaGood coordFamily2 hL).symm
  have hU := nondegenerate_family_iff.1 hL
  have hsum : ∑ γ, pairing2 (partitionValue w.W (coordFamily2 α)) (Λ.part γ (coordFamily2 γ)) ≤ pairing2 (K.U.sumAdmissibleExtensions N hN coordFamily2) (partitionValue w.W (coordFamily2 α)) := by
    rw [hOutputEqModel, inner_comm]
    exact AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum _ _ _
  have hOffDiagGramZero : ∀ γ, γ ≠ α → pairing2 (partitionValue w.W (coordFamily2 α)) (Λ.part γ (coordFamily2 γ)) = 0 := by
    intro γ hγ
    rw [inner_comm]
    exact (gram_partition_pair_of_indep (indep_of_mutuallyIndep hU.2 hγ) (Λ.fix γ (coordFamily2 γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h => hOffDiagGramZero γ h) (by simp)] at hsum
  have hα := Λ.gram_error_le α (coordFamily2 α) (hU.1 α)
  have he : Function.extend id (fun β => interiorBandProfile g (K.iA β) (residuePrimePower p)) 0 α = interiorBandProfile g (K.iA α) (residuePrimePower p) :=
    Function.injective_id.extend_apply _ _ α
  have hm : Setup2.galoisMomentSum sc (Setup2.extendProfile id σ fun β => interiorBandProfile g (K.iA β) (residuePrimePower p)) α =
      totalWeight5 1 (interiorBandProfile g (K.iA α) (residuePrimePower p)) := by
    unfold Setup2.galoisMomentSum
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [Setup2.extendProfile, hτ, totalWeight5]) (by simp)]
    simp only [Setup2.extendProfile, if_pos rfl]
    rw [he]
    exact totalWeight_indicator_profile_eq_one g (K.iA α) (residuePrimePower p) sc.one_le_n
  rw [hm, inner_comm] at hα
  linarith [(abs_le.1 hα).1]

end ZeroEstimates.Field.Quantitative2.LowerBound.BlockCancellation
