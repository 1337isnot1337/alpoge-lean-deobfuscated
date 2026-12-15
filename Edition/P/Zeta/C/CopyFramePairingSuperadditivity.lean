/- Reading edition
Proves approximate superadditivity of the pairing when combining a nondegenerate base
sample with the gathered copy elements and their scaled shifted embeddings under the
band-approximant hypothesis.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopyFrameDisjointSupport
public import P.Zeta.C.CopyFrameSmallnessAndDistBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_superadditive_with_copies (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : SampleDomain → ResidueVector E.w.D F.q,
      Uniform2 (fun ω => (X₀ ω, fun k => F.coords3 k ω)) →
      E.S.b (E.ℛ.evalOrZero F.y F.q X₀) (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀)) + E.S.b F.cutAtSix (E.embedScaled (shiftCopiesGather F)) -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (gatherWithCopies F X₀) (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ ⊞₂ shiftCopiesGather F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := SuperadditivityInputs.base_pair_mem_and_disjoint_copies hH κ
  obtain ⟨c₂, h₂⟩ := SuperadditivityInputs.copies_small_and_embedding_dist_le hH κ
  refine ⟨max (max c₁ c₂) (k + 2), fun E hE F hM X₀ hU => ?_⟩
  obtain ⟨approximation, hap⟩ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) F hM X₀ hU
  obtain ⟨hz, hw, hd⟩ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) F hM X₀ hU
  set y := E.ℛ.evalOrZero F.y F.q X₀ with hy
  set u := E.ℛ.evalOrZero F.fixedSiteWeight F.q X₀ with hu
  have hDisjointY : IsSeparatedSupport E.w.toExt {y} {F.cutAtSix} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v hWitness => hA v (by rw [Set.mem_singleton_iff.1 hWitness]; exact Set.mem_insert _ _),
      fun v hWitness => hB v (by rw [Set.mem_singleton_iff.1 hWitness]; exact Set.mem_insert _ _)⟩
  have hDisjointU : IsSeparatedSupport E.w.toExt {u} {F.cutAtSix, shiftCopiesGather F} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v hWitness => hA v (by
      rw [Set.mem_singleton_iff.1 hWitness]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)), hB⟩
  have hvol : E.S.volume3 (E.embedScaled (u ⊞₂ shiftCopiesGather F)) = 0 := (E.S.stageFactor.center_properties (E.A • (u ⊞₂ shiftCopiesGather F)) (E.A • (u ⊞₂ shiftCopiesGather F))).2.1
  have hsup : E.S.b y (E.embedScaled (u ⊞₂ shiftCopiesGather F)) + E.S.b F.cutAtSix (E.embedScaled (u ⊞₂ shiftCopiesGather F)) - E.A * E.γ ≤
      E.S.b (y ⊞₂ F.cutAtSix) (E.embedScaled (u ⊞₂ shiftCopiesGather F)) :=
    E.indep.sup y u approximation F.cutAtSix hz hDisjointY _ hvol hd
  have hBShiftFromU : |E.S.b y (E.embedScaled (u ⊞₂ shiftCopiesGather F)) - E.S.b y (E.embedScaled u)| ≤ E.A * E.γ :=
    E.indep.abs_sub_le_of_box_perturbation y u approximation F.cutAtSix (shiftCopiesGather F) hz hw hap
  have hBShiftFromF : |E.S.b F.cutAtSix (E.embedScaled (u ⊞₂ shiftCopiesGather F)) - E.S.b F.cutAtSix (E.embedScaled (shiftCopiesGather F))| ≤ E.A * E.γ :=
    E.indep.drop y u approximation F.cutAtSix (shiftCopiesGather F) hz hw hDisjointU
  obtain ⟨-, hZc, hγ⟩ := hE
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hβ : 0 < E.g.β := E.g.betaPos
  have hc : k + 2 ≤ max (max c₁ c₂) (k + 2) := le_max_right _ _
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := by
    refine hγ.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (k + 2) ≤ E.Z ^ max (max c₁ c₂) (k + 2) := pow_le_pow_right₀ hOneLeZ hc
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ max (max c₁ c₂) (k + 2) := le_self_pow₀ hOneLeT (by omega)
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold ZeroDensityData2.A; exact Real.coe_toNNReal _ (by positivity)
  have he : E.Z * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    field_simp
    ring
  have hThreeInvZLeOne : 3 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hZPos]; linarith
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have hThreeAGammaBound : 3 * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc 3 * (E.g.β * E.Z * E.γ) ≤ 3 * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ * (3 * E.Z⁻¹) := by rw [mul_assoc E.g.β, he]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_of_le_one_right hpos hThreeInvZLeOne
  have h₁' := (abs_le.1 hBShiftFromU).1
  have h₂' := (abs_le.1 hBShiftFromF).1
  show E.S.b y (E.embedScaled u) + E.S.b F.cutAtSix (E.embedScaled (shiftCopiesGather F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.b (y ⊞₂ F.cutAtSix) (E.embedScaled (u ⊞₂ shiftCopiesGather F))
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameShift

end
