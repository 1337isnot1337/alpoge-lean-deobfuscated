/- Reading edition
Establishes orthogonal core membership for line and V generators, splits scaled weight
sums in the cone operation, shows disjointly supported weight perturbations preserve the
orthogonality predicate, and proves zero density for zero weights.
-/

module
public import P.PrimeCoordinates.I.InterpolationFormulaForAdmissibleWeights
public import P.PrimeCoordinates.D.DiagonalPairLimitDensity
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.Auxiliary.O.OrthogonalCoreCompatibleFamily

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PerturbedInterpolationNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

theorem has_defect_bound_projective_pairs {y : M.F} (hy : ∀ γ, isAdmissibleWeight p γ → SlotIndex B γ y) (σ : ℝ → OnePoint (ZMod p)) :
    HasDefectBound (projectivePairs B σ) y := by
  intro q hq
  have hQProperty := (projectivePairs_compatible B σ).of_equiv2 q hq
  rcases hq with ⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩
  · have hPairZeroOne : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨hV, hV'⟩ := plane_pair_eq_projective_sums B ha hPairZeroOne
    refine orthogonal_of_nonneg hQProperty ?_ ?_
    · change 0 ≤ pairing2 y (V B a)
      rw [hV]
      exact gram_box_nonneg (hy a ha _).1 (hy a ha _).1
    · change 0 ≤ pairing2 y (V' B a)
      rw [hV']
      exact gram_box_nonneg (hy a ha _).2 (hy a ha _).2
  · exact orthogonal_of_nonneg hQProperty (hy b hb t).1 (hy b hb (companionPoint t)).2

theorem line_mem_orthogonal_core {b : ℝ → ℝ≥0} (hb : isAdmissibleWeight p b) (v : OnePoint (ZMod p)) :
    ratio_scalar_descends B b v ∈ orthogonalCore (projectivePairs B fun _ => v) :=
  (projectivePairs_compatible B _).mem_hom_iff_intertwines (n' := hyp B b (companionPoint v)) (Or.inr ⟨b, v, hb, fun _ _ => rfl, rfl⟩)

theorem V_mem_orthogonal_core {a : ℝ → ℝ≥0} (ha : isAdmissibleWeight p a) (σ : ℝ → OnePoint (ZMod p)) :
    V B a ∈ orthogonalCore (projectivePairs B σ) :=
  (projectivePairs_compatible B σ).mem_hom_iff_intertwines (n' := V' B a) (Or.inl ⟨a, ha, rfl⟩)

theorem splitPowerCoordinates {a b d c : ℝ → ℝ≥0} (ha : isAdmissibleWeight p a) (hb : isAdmissibleWeight p b) (hd : isAdmissibleWeight p d)
    (hc : isAdmissibleWeight p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, isAdmissibleWeight p γ → SlotIndex B γ y) (v : OnePoint (ZMod p)) :
    (ratio_scalar_descends B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • ratio_scalar_descends B a v ⊞₂ β • V B b) ⊞₂ ((ratio_scalar_descends B d v ⊞₂ V B c) ⊞₂ y) := by
  have hC := (projectivePairs_compatible B (fun _ => v)).flat_subcone_generated
  have h1 : ratio_scalar_descends B (ω • a + d) v = ω • ratio_scalar_descends B a v ⊞₂ ratio_scalar_descends B d v := by
    show B.F (ω • a + d) (projectiveVector v) = ω • B.F a (projectiveVector v) ⊞₂ B.F d (projectiveVector v)
    rw [B.F_add_weight (ha.smul ω) hd (projective_vector_ne_zero v), B.F_smul_weight ha ω (projective_vector_ne_zero v)]
  have h2 : V B (β • b + c) = β • V B b ⊞₂ V B c := by
    rw [V_add_weight B (hb.smul β) hc, V_smul B hb β]
  have x1 : ω • ratio_scalar_descends B a v ∈ orthogonalCore (projectivePairs B fun _ => v) := hC.smul ω _ (line_mem_orthogonal_core B ha v)
  have hDMemOrthogonalCore : ratio_scalar_descends B d v ∈ orthogonalCore (projectivePairs B fun _ => v) := line_mem_orthogonal_core B hd v
  have hScaledVBMemCore : β • V B b ∈ orthogonalCore (projectivePairs B fun _ => v) := hC.smul β _ (V_mem_orthogonal_core B hb _)
  have hVCMemCore : V B c ∈ orthogonalCore (projectivePairs B fun _ => v) := V_mem_orthogonal_core B hc _
  rw [h1, h2]
  have h4 : ω • ratio_scalar_descends B a v ⊞₂ ratio_scalar_descends B d v ⊞₂ (β • V B b ⊞₂ V B c) =
      ω • ratio_scalar_descends B a v ⊞₂ β • V B b ⊞₂ (ratio_scalar_descends B d v ⊞₂ V B c) := by
    rw [hC.box_assoc2 x1 hDMemOrthogonalCore (hC.box _ hScaledVBMemCore _ hVCMemCore), ← hC.box_assoc2 hDMemOrthogonalCore hScaledVBMemCore hVCMemCore, box_comm (ratio_scalar_descends B d v) (β • V B b),
      hC.box_assoc2 hScaledVBMemCore hDMemOrthogonalCore hVCMemCore, ← hC.box_assoc2 x1 hScaledVBMemCore (hC.box _ hDMemOrthogonalCore _ hVCMemCore)]
  rw [h4]
  exact orthogonalCore.box_assoc2 (hC.box _ x1 _ hScaledVBMemCore) (orthogonalCore.admissibleMultiplicityFamilies (hC.box _ hDMemOrthogonalCore _ hVCMemCore)) (has_defect_bound_projective_pairs B hy _)

theorem orth_add_line_V_of_disjoint {γ d c : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hd : isAdmissibleWeight p d) (hc : isAdmissibleWeight p c)
    (hdTrans : ∀ μ, γ μ * d μ = 0) (hGammaMulC : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, isAdmissibleWeight p γ → SlotIndex B γ y)
    (v : OnePoint (ZMod p)) : SlotIndex B γ ((ratio_scalar_descends B d v ⊞₂ V B c) ⊞₂ y) := by
  have hPairZeroOne : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have hDMulGammaZero : ∀ μ, d μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact hdTrans μ
  have hc0 : ∀ μ, c μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact hGammaMulC μ
  refine SlotIndex.box (SlotIndex.box (nonneg_grams_point_of_disjoint hd hγ hDMulGammaZero v) ?_) (hy γ hγ)
  rw [(plane_pair_eq_projective_sums B hc hPairZeroOne).1]
  exact SlotIndex.box (nonneg_grams_point_of_disjoint hc hγ hc0 _) (nonneg_grams_point_of_disjoint hc hγ hc0 _)

theorem limitDensity_zero (N : Finset (OnePoint (ZMod p))) : limitDensity N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((limitDensity_le_sum N _).trans (by simp)) (by positivity)

end ZeroEstimates.Cone.PerturbedInterpolationNorm
