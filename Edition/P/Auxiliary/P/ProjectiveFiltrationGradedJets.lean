/- Reading edition
Over infinite K, defines gradedJetMap and gradedJetSpace via exists_level_extension
for a CellDecomposition. Proves norm and distribution preservation, distance
contraction, GL2 and hom equivariance, cancellation, and localPairing and step bounds.
-/

module

public import P.Auxiliary.S.SaturatedFamilyGradedJetIdentities
public import P.Auxiliary.P.ProjectiveFiltrationPairingTransformations
import P.Auxiliary.L.LocalPairingGramUpperBound
import P.Auxiliary.L.LevelExtensionCellSplitting

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ApproximableFamily
theorem exists_graded_jet_map (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) : ∃ F : ApproximableFamily Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.gradedJetSpace (chartMatrix (Λ.down (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (LevelMap.exists_level_extension j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def gradedJetMap (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) : ApproximableFamily Λ M →o M.Sub Unit := (exists_graded_jet_map j s c).choose
theorem val_gradedJetMap (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) (x : ApproximableFamily Λ M) : val (gradedJetMap j s c x) = val x :=
  (exists_graded_jet_map j s c).choose_spec.1 x
theorem gradedJetMap_top (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) : gradedJetMap j s c (⊤ : ApproximableFamily Λ M) = ⊤ :=
  (exists_graded_jet_map j s c).choose_spec.2.1
theorem gradedJetMap_gen (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) (i : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    gradedJetMap j s c (gen Λ (j + i) 𝔟 h) = 𝔟.gradedJetSpace (chartMatrix (Λ.down (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (exists_graded_jet_map j s c).choose_spec.2.2 i 𝔟 h
private theorem gradedJetMap_spec (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) : LevelMap.IsLevelExtension j s c (gradedJetMap (Λ := Λ) j s c) :=
  ⟨val_gradedJetMap j s c, gradedJetMap_gen j s c⟩
end ApproximableFamily

namespace ProjectiveFiltration
def gradedJetSpace (ξ : ProjectiveFiltration Λ M) (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) : M.F :=
  Filtration2.map2 (ApproximableFamily.gradedJetMap j s c) (ApproximableFamily.val_gradedJetMap j s c) (ApproximableFamily.gradedJetMap_top j s c) ξ
variable (ξ η : ProjectiveFiltration Λ M) (j : ℕ) (s : OnePoint K) (c : CellDecomposition M)
theorem distribution_gradedJetSpace : (ξ.gradedJetSpace j s c).marginalMeasure = ξ.marginalMeasure := Filtration2.distribution_map _ _ _ ξ
theorem norm_gradedJetSpace : norm2 (ξ.gradedJetSpace j s c) = norm2 ξ := (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ξ).2
theorem inner_le_gradedJetSpace : pairing2 ξ η ≤ pairing2 (ξ.gradedJetSpace j s c) (η.gradedJetSpace j s c) := (Filtration2.inner_le_map_and_norm_map _ _ _ ξ η).1
theorem dist_gradedJetSpace_le : dist (ξ.gradedJetSpace j s c) (η.gradedJetSpace j s c) ≤ dist ξ η := by
  simpa [gradedJetSpace] using (Filtration2.lipschitz_map _ (ApproximableFamily.val_gradedJetMap j s c) (ApproximableFamily.gradedJetMap_top j s c)).dist_le_mul ξ η
theorem gradedJetSpace_smul (a : ℝ≥0) : gradedJetSpace (a • ξ) j s c = a • ξ.gradedJetSpace j s c := Filtration2.map_smul2 _ _ _ a ξ
theorem gradedJetSpace_constantLift (y : M.F) : (constantLift Λ y).gradedJetSpace j s c = c.pushforward2.toFiltration3 y :=
  Filtration2.ext (funext fun _ => (ApproximableFamily.gradedJetMap_spec j s c).constantLift _)
theorem gradedJetSpace_cancels : Filtration2.CancelsOnSteps c.z c.z' (ξ.gradedJetSpace j s c) := fun _ => (ApproximableFamily.gradedJetMap_spec j s c).eval_pairing_cancels _
theorem gradedJetSpace_of_zero (hz : c.z = 0) : ξ.gradedJetSpace j s c = ξ.eval2 s := Filtration2.ext (funext fun _ => (ApproximableFamily.gradedJetMap_spec j s c).eq_eval_of_z_eq_zero hz _)
theorem gradedJetSpace_succ_smul : ξ.gradedJetSpace (j + 1) s (c.smul Λ.q) = ξ.gradedJetSpace j s c :=
  Filtration2.ext (funext fun _ => (ApproximableFamily.gradedJetMap_spec _ s _).unique2 (ApproximableFamily.gradedJetMap_spec j s c).succ_of_scale_by_q _)
theorem gradedJetSpace_translate (c' : CellDecomposition M) (m : ℤ) (hz : c'.z = c.z.translate2 m) (hz' : c'.z' = c.z'.translate2 (-m)) :
    ξ.gradedJetSpace j s c' = ξ.gradedJetSpace j s c :=
  Filtration2.ext (funext fun _ => (ApproximableFamily.gradedJetMap_spec j s c').unique2 ((ApproximableFamily.gradedJetMap_spec j s c).congr m hz hz') _)
theorem _root_.AuxiliaryTheory.LocalModels.SaturatedFiltration.gradedJetSpace_generatedFiltration (b : SaturatedFiltration M) :
    (b.generatedFiltration Λ j).gradedJetSpace j s c = b.gradedJetSpace (chartMatrix (Λ.down j s)) (by rw [det_chartMatrix]; exact one_ne_zero) c :=
  Filtration2.ext (funext fun a => (ApproximableFamily.gradedJetMap_spec j s c).map_gen_base (b.step a) (b.deg a))
theorem gradedJetSpace_changeCoordinates [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.changeCoordinates γ).gradedJetSpace j s c = ξ.gradedJetSpace j (γ • s) c :=
  Filtration2.ext (funext fun _ => (ApproximableFamily.gradedJetMap_spec j _ c).changeCoordinates γ (ApproximableFamily.gradedJetMap_spec j s c) rfl _)
theorem gradedJetSpace_map {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) (c' : CellDecomposition N)
    (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') :
    (ξ.hom φ hφ).gradedJetSpace j s c' = FiniteRankModel.mapFiltration φ hφ (ξ.gradedJetSpace j s c) :=
  Filtration2.ext (funext fun _ => (ApproximableFamily.gradedJetMap_spec j s c).hom φ hφ (ApproximableFamily.gradedJetMap_spec j s c') hz hz' _)
theorem localPairing_sub_le_inner_gradedJet (y : M.F) : localPairing s y ξ - localPairing s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    pairing2 (c.pushforward2.toFiltration3 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.gradedJetSpace j s c) := (ApproximableFamily.gradedJetMap_spec j s c).extension_sub_le y ξ
theorem gradedJetSpace_dist_le_four_dim (c' : CellDecomposition M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitAlong A B (c.z.step a) ∧ IsSplitAlong A B (c.z'.step a) ∧ IsSplitAlong A B (c'.z.step a) ∧
      IsSplitAlong A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    ValuedLattice.dist2 ((ξ.gradedJetSpace j s c).step a) ((ξ.gradedJetSpace j s c').step a) ≤ 4 * FiniteRankModel.relativeDimension B :=
  (ApproximableFamily.gradedJetMap_spec j s c).dist_le_four_size_compl (ApproximableFamily.gradedJetMap_spec j s c') hAB hs he _
theorem gradedJetSpace_cancels_of_eval {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hξ : ∀ t, Filtration2.CancelsOnSteps n n' (ξ.eval2 t))
    (hz : Filtration2.CancelsOnSteps n n' c.z) (hz' : Filtration2.CancelsOnSteps n n' c.z') : Filtration2.CancelsOnSteps n n' (ξ.gradedJetSpace j s c) :=
  fun a => (ApproximableFamily.gradedJetMap_spec j s c).cellSplit_of_pointwise hn hz hz' fun t => hξ t a
end ProjectiveFiltration
end LocalModels
end AuxiliaryTheory
