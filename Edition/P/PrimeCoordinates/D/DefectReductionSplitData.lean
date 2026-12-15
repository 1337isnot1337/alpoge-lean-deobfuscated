/- Reading edition
Defines split data relating two step fibers through a dimension map, proves reflexivity
and transitivity, and uses it to reduce section mass defects below any δ on finite index
sets.
-/

module

public import P.PrimeCoordinates.S.StepFiberNormAndDefectBounds
import P.PrimeCoordinates.V.VectorJetDefectEstimates
import P.PrimeCoordinates.P.PushforwardGramAndMassDefects
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DefectReduction
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair Analytic4 WeightedCopies
variable {ι : Type} (𝒢 : ι → EquivariantFiltrationPair a) {X : EquivariantFiltrationPair a}
structure SplitData {η ε : ℝ} (Φ : EquivariantFamilyData X η) (Φ' : EquivariantFamilyData X ε) (D : FiniteRankModel.DimensionPreservingMap M M) : Prop where
  H₀ : Φ'.H₀ = D.toFiltration3 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).cancelsAt 0 x) → D.toFiltration3 x = x
  bounded_images_form_sublattice : ∀ δ, Φ.BoundedTensorSublattice δ → Φ'.BoundedTensorSublattice δ
variable {𝒢}
namespace SplitData
variable {η η' ε : ℝ} {Φ : EquivariantFamilyData X η} {Φ₁ : EquivariantFamilyData X η'} {Φ' : EquivariantFamilyData X ε} {D D' : FiniteRankModel.DimensionPreservingMap M M}
theorem refl2 (Φ : EquivariantFamilyData X η) : SplitData 𝒢 Φ Φ (EquivariantEmbedding.refl2 a).pushforward2.toDimensionPreservingMap :=
  ⟨rfl, fun _ _ => rfl, fun _ => id⟩
theorem trans (h : SplitData 𝒢 Φ Φ₁ D) (h' : SplitData 𝒢 Φ₁ Φ' D') : SplitData 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [FiniteRankModel.DimensionPreservingMap.induced_comp, h.fix x hx, h'.fix x hx]
  bounded_images_form_sublattice δ hs := h'.bounded_images_form_sublattice δ (h.bounded_images_form_sublattice δ hs)
variable (h : SplitData 𝒢 Φ Φ' D)
include h
theorem inner_add_inner_nonpos {x : M.F} (hx : ∀ i, (𝒢 i).cancelsAt 0 x) (y : M.F) : pairing2 y x ≤ pairing2 (D.toFiltration3 y) x := by
  simpa only [h.fix x hx] using gram_le_gram_toFiltration D y x
theorem cancellation_defect_le {x x' : M.F} (hx : ∀ i, (𝒢 i).cancelsAt 0 x ∧ (𝒢 i).cancelsAt 0 x') :
    sectionMassDefect x x' Φ'.H₀ ≤ sectionMassDefect x x' Φ.H₀ := by
  rw [sectionMassDefect, sectionMassDefect, h.H₀]
  linarith [h.inner_add_inner_nonpos (fun i => (hx i).1) Φ.H₀, h.inner_add_inner_nonpos (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, Compatible3 X (𝒢 i)) (hV : sectionMassDefect X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.toFiltration3 Φ.sig := by
  have hVFixed : D.toFiltration3 X.V' = X.V' := h.fix _ fun i => (cancels_zero_V_pair_of_compatible (hc i)).2
  have h₁ := h.inner_add_inner_nonpos (fun i => (cancels_zero_V_pair_of_compatible (hc i)).1) Φ.H₀
  have h₂ := X.opposite_V.inner_add_inner_nonpos (D.toFiltration3 Φ.H₀)
  rw [EquivariantFamilyData.sig, EquivariantFamilyData.sig, h.H₀, toFiltration_box_of_gram_le D, toFiltration_smul, hVFixed]
  rw [toFiltration_smul, hVFixed, inner_smul_right2, inner_smul_right2]
  rw [sectionMassDefect] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end SplitData
variable [IsAlgClosed K] (hM : M.mass2 = 1) (hc : ∀ i, Compatible3 X (𝒢 i))
include hM hc
theorem exists_split_reducing_defect (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : EquivariantFamilyData X η,
    ∃ (Φ' : EquivariantFamilyData X ε) (D : FiniteRankModel.DimensionPreservingMap M M),
      SplitData 𝒢 Φ Φ' D ∧ sectionMassDefect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := EquivariantFamilyData.exists_glb_finite_approx hM X hε
  have hB : 0 < norm2 X.vectorStarAtInfinity + η + 1 := by linarith [normOf_nonneg X.vectorStarAtInfinity]
  have lim := (Filtration2.tendsto_dist_truncate ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have hAtZero := chosen_weights_vanishing hM (𝒢 i) n (θ := 0) (by simp) n
  generalize primePowerCell p (𝒢 i).of_equiv2 n 0 n = c at hAtZero
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ hAtZero.inv fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨hAtZero.eval_pairing_cancels _ (hc i).1, hAtZero.eval_pairing_cancels _ (hc i).2.1⟩,
      ⟨hAtZero.eval_pairing_cancels _ (hc i).2.2.1, hAtZero.eval_pairing_cancels _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx => pushforward_eq_of_cancels_on_steps _ (hAtZero.eval_pairing_cancels x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show norm2 Φ.H₀ ≤ norm2 X.vectorStarAtInfinity + η + 1 by linarith [norm_H0_le_star_add Φ])
    (normOf_nonneg _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (hAtZero.cancellation_defect_le (y := c.pushforward2.toFiltration3 Φ.H₀) fun _ => c.isCellSplit_cellClosure _).trans ?_
  rw [norm_toFiltration]
  linarith
theorem exists_truncated_step_projections (h : ∀ i k, Compatible3 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : EquivariantFamilyData X η, ∃ (Φ' : EquivariantFamilyData X ε) (D : FiniteRankModel.DimensionPreservingMap M M), SplitData 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, sectionMassDefect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, SplitData.refl2 Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := exists_split_reducing_defect hM hc i hε hδ
    obtain ⟨η, hη, hIH⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := hIH Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk => ?_⟩⟩
    exact (hD'.cancellation_defect_le fun m => ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end AuxiliaryTheory.PrimeCoordinates.DefectReduction
