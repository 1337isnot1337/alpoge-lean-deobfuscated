/- Reading edition
For dense W and withinBounds p γ lam, proves the cone of Split2 g images under
S.extendedRep is flat and every point is IsCenteredGaussian. Builds cancelling
opposites for basis lines (j ≤ m + 1) and proves MatrixDimInvariant on tame conditions.
-/

module
public import P.CoordinateModels.C.CofiniteExtensionOfGradingRep
public import P.CoordinateModels.W.WeightedGeneratorCombinationLaws
public import P.PrimeCoordinates.M.MatrixDimensionInvariantProfiles
import P.CoordinateModels.E.EventualFlatGaussianSplitCones
import P.CoordinateModels.C.CoordinateSupportAndGeneratorOpposites
import P.PrimeCoordinates.E.EquivariantProfileFromLiftedSubspaces

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : WindowWeightScheme D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : withinBounds p γ lam)
namespace WindowWeightScheme
include ok

theorem flatSubcone_split_blocks (g : LinearGroup p m) : FlatSubcone {y | Cone (S.extendedRep γ lam ι '' {N | Split2 g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, hScale, hx, hy, hz⟩ := ((eventually_admissible_scale g).and ((S.eventually_mem_forms_of_split_cone ok hx).and
    ((S.eventually_mem_forms_of_split_cone ok hy).and (S.eventually_mem_forms_of_split_cone ok hz)))).exists
  exact (S.forms_flat ok hScale).add x hx y hy z hz

theorem isCenteredGaussian_of_mem_split_cone (g : LinearGroup p m) (y : W.M.F) (h : Cone (S.extendedRep γ lam ι '' {N | Split2 g N}) y) : IsCenteredGaussian y :=
  let ⟨_, hScale, hy⟩ := ((eventually_admissible_scale g).and (S.eventually_mem_forms_of_split_cone ok h)).exists
  S.gaussian_of_mem_forms ok hScale hy

theorem exists_opposite_orthogonal_on (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, Filtration2.IsOpposite (S.extendedRep γ lam ι (cyclicSubmodule (PrimeCoordinates.basisImage (1 : LinearGroup p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = cyclicSubmodule (PrimeCoordinates.basisImage (1 : LinearGroup p m) l) j') ∨ compatibleAt 1 l N →
      Filtration2.CancelsOnSteps (S.extendedRep γ lam ι (cyclicSubmodule (PrimeCoordinates.basisImage (1 : LinearGroup p m) l) j)) o (S.extendedRep γ lam ι N) := by
  have line : ∀ j' ≤ j, S.extendedRep γ lam ι (cyclicSubmodule (PrimeCoordinates.basisImage (1 : LinearGroup p m) l) j') = S.G γ (m + 1) j' (coordForm ι (basisVector l : LevelVector p m)) :=
    fun j' h => (S.extendedRep_of_fg (linePoint_fg _ _)).trans (S.finiteBlockFiltration_linePoint ok.pf basisVector_isPrimitive (h.trans hj))
  obtain ⟨o, hOSpec, hN, on, eval_pairing_cancels⟩ := S.exists_supported_basis_opposite (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, hOSpec, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ eval_pairing_cancels j' h
  · obtain ⟨d, hd⟩ := S.exists_supported_outsideOutputs (ι := ι) ok off
    have hSymmetric := S.up_symmetric ok.pf hj
    have hBasisSupported := (hSymmetric.eqv.invariant_of_uniform (nondegenerate_basis (ι := ι) (l := l))).supported_on_of_depends_on (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
    rw [hOSpec.compatible_iff_inner_add_eq_zero, inner_comm, gram_eq_zero_of_disjoint_support disjoint_singleton_outsideOutputs (hSymmetric.inFixedPolar _ nondegenerate_basis) hBasisSupported hd, inner_comm,
      gram_eq_zero_of_disjoint_support disjoint_singleton_outsideOutputs hN on hd, add_zero]

open Classical in
private theorem eventually_blockFiltration_truncation {N : Condition p m} (h : isTame N) : ∀ᶠ d in atTop, S.extendedRep γ lam ι N =
    if N.FG then S.finiteBlockFiltration γ ι (N ⊓ low p m d) else S.finiteBlockFiltration γ ι (N ⊓ low p m d) ⊞₂ S.tailPart γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := fg_iff_le_low.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.extendedRep_of_fg fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d eventually_low_gap_top
    rw [ite_eq_right cof.not_fg, S.extendedRep_eq ok eventually_low_gap_top]

theorem matrixDimInvariant_extendedRep : FiltrationProfiles.MatrixDimInvariant (fun N : {N : Condition p m // isTame N} => S.extendedRep γ lam ι N.1)
    fun (g : LinearGroup p m) N => ⟨modularAction g N.1, N.2.modularAction g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, hTrunc⟩ := ((eventually_act_low g).and (eventually_all.2 fun i =>
    (S.eventually_blockFiltration_truncation (ι := ι) ok (a i).2).and (S.eventually_blockFiltration_truncation (ι := ι) ok ((a i).2.modularAction g)))).exists
  have move : ∀ N : Condition p m, rho2 _ ι g • S.finiteBlockFiltration γ ι (N ⊓ low p m d) = S.finiteBlockFiltration γ ι (modularAction g N ⊓ low p m d) := fun N => by
    rw [S.smul_finiteBlockFiltration ok.pf (fg_of_le (low_fg d) inf_le_right), act_inf, fix]
  have top : rho2 _ ι g • S.finiteBlockFiltration γ ι (low p m d) = S.finiteBlockFiltration γ ι (low p m d) := by rw [S.smul_finiteBlockFiltration ok.pf (low_fg d), fix]
  have eval_pairing_cancels := fun N : Condition p m => S.cancels_of_le_low (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (hTrunc i).1, fun i => (hTrunc i).2, act_fg_iff]
  exact FiltrationProfiles.matrixSteps_dim_of_preserving_hom (W.act.hom (rho2 _ ι g)) (W.hActDim _) (S.tail_props ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨eval_pairing_cancels _, eval_pairing_cancels _⟩) (fun i => ⟨eval_pairing_cancels _, eval_pairing_cancels _⟩) _ t α

end WindowWeightScheme
end AuxiliaryTheory.CoordinateModels
