/- Reading edition
Re-exports IsAdmissible path closures. For a PartitionFiltrationModel r and
RankRealization ρ, builds a StepRealization and proves every one has mass 1,
GaussianStepIntersections, local-renaming invariance, and disjoint ⊞₂ additivity.
-/

module

public import P.Auxiliary.A.AdaptedPathRealizations
import P.Auxiliary.C.CutSubspaceRankRenamingInvariance
import P.Auxiliary.G.GaussianFiltrationGramRealization
import P.Auxiliary.C.ColumnImagesAndRelativeDimension

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open MetricCone
variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem admissible_zeroPath (I : Finset BinaryIndex) : IsAdmissible I PartitionPath.zeroPath := FiltrationRealization.admissible_zeroPath I
theorem IsAdmissible.scaleOrTop {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) (y : ℝ) : IsAdmissible I (scaleOrTop x y) := FiltrationRealization.admissible_scale h y
theorem IsAdmissible.add {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} (h : IsAdmissible I x) (h' : IsAdmissible I' x') : IsAdmissible (I ∪ I') (x.add x') :=
  FiltrationRealization.admissible_add_union h h'
theorem IsAdmissible.mono {I J : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) (hIndexJ : I ⊆ J) : IsAdmissible J x := FiltrationRealization.admissible_mono h hIndexJ
theorem IsAdmissible.move {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) :
    IsAdmissible I (x.move g) := FiltrationRealization.admissible_move h hg
theorem add_zero2 (x : PartitionPath BinaryIndex) : x.add PartitionPath.zeroPath = x ∧ PartitionPath.zeroPath.add x = x := FiltrationRealization.add_zeroPath_and_zeroPath_add x
theorem scaleOrTop_add (x x' : PartitionPath BinaryIndex) (y : ℝ) : scaleOrTop (x.add x') y = (scaleOrTop x y).add (scaleOrTop x' y) := FiltrationRealization.scaleOrTop_add x x' y
theorem IsAdmissible.comparable_self {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) : PartitionPath.ComparableOn I x x := FiltrationRealization.comparableOn_self h.2
theorem quantile_inner_self_nonneg (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.quantileInner I x x :=
  FiltrationRealization.quantile_inner_self_nonneg I x

namespace PartitionFiltrationModel
variable (h : PartitionFiltrationModel r) (ρ : RankRealization r)
include h

private theorem gaussian_realizable_const_shift {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) :
    IsGaussianRealizable r (fun _ : Bool => scaleOrTop x) (fun _ => scaleOrTop x) fun _ _ => PartitionPath.quantileInner I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self

theorem exists_filtration_model : Nonempty (StepRealization ρ) := by
  classical
  obtain ⟨W⟩ := nonempty_interval_dimension_model ρ.M _ _ le_sup_right
    ((FiltrationRealization.rel_unit_interval_eq_one (h.gaussian_realizable_const_shift (admissible_zeroPath ∅)) (fun _ => FiltrationRealization.scaled_path_zero _) (fun _ => FiltrationRealization.scaled_path_zero _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have isFiltration_step : ∀ x : PartitionPath BinaryIndex, x.IsPosAdapted → IsFiltration fun b => W.read Unit (cutSubspace ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    FiltrationRealization.isFiltration_ray_cut (h.gaussian_realizable_const_shift ⟨hx, on⟩) (fun _ => FiltrationRealization.scaled_path_zero _) (fun _ => FiltrationRealization.scaled_path_zero _) W true
  exact ⟨⟨W, fun x => if hx : x.IsPosAdapted then .ofIsFiltration _ (isFiltration_step x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : StepRealization ρ)

theorem mass2 : m.W.N.mass2 = 1 :=
  FiltrationRealization.coordinate_mass_eq_one (h.gaussian_realizable_const_shift (admissible_zeroPath ∅)) (fun _ => FiltrationRealization.scaled_path_zero _) (fun _ => FiltrationRealization.scaled_path_zero _) m.W true

theorem dim_column_span_move_eq {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → PartitionPath BinaryIndex) (a : κ → ℝ)
    (g : Equiv.Perm (Config BinaryIndex)) (hx : ∀ i, (x i).IsPosAdapted) (hg : IsLocalRenaming g) :
    FiniteRankModel.relativeDimension (columnSpan v fun i => (m.F ((x i).move g)).step (a i)) =
      FiniteRankModel.relativeDimension (columnSpan v fun i => (m.F (x i)).step (a i)) := by
  have hMoveProp : ∀ i, ((x i).move g).IsPosAdapted := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((IsAdmissible.mono ⟨hx i, on⟩ subset_union_left).move (PartitionPathRenaming.renaming_mono hg subset_union_right)).1
  have read : ∀ y : κ → PartitionPath BinaryIndex, (∀ i, (y i).IsPosAdapted) → FiniteRankModel.relativeDimension (columnSpan v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact PartitionRankIntegral.dim_columnSpan_eq_rel m.W le_sup_right v (fun i => FiltrationRealization.le_ray_cut ρ _ _ _ _)
        fun i => FiltrationRealization.ray_cut_le_U_sup_K ρ _ (FiltrationRealization.scaled_path_zero _) _ _
  rw [read _ hMoveProp, read x hx, FiltrationRealization.rel_sigma_cutSubspace_move h ρ _ hx a hg]

theorem gaussian_step_intersections : GaussianStepIntersections PartitionPath.IsPosAdapted m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact FiltrationRealization.dim_inf_eq_gaussianQuadrant (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => FiltrationRealization.scaled_path_zero _)
    (fun _ => FiltrationRealization.scaled_path_zero _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : x.IsPosAdapted) (hx' : x'.IsPosAdapted) (hI : x.AdaptedTo I)
    (hI' : x'.AdaptedTo I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (IsAdmissible.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = PartitionPath.quantileInner I x x := ⟨_, Real.sq_sqrt (quantile_inner_self_nonneg I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = PartitionPath.quantileInner I' x' x' := ⟨_, Real.sq_sqrt (quantile_inner_self_nonneg I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @FiltrationRealization.gram_eq_of_ray_cut_steps _ _ _ _ _ _ _ _ _ _ frame (fun _ => FiltrationRealization.scaled_path_zero _) (fun _ => FiltrationRealization.scaled_path_zero _) m.W
  have hGramSelf2 : pairing2 (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have hGramSelf : pairing2 (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have hGramOrth : pairing2 (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : pairing2 (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have hGramAdd : pairing2 (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have hGramSum : pairing2 (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : norm2 (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [normOf_box_sq, ← inner_self, ← inner_self, hGramSelf2, hGramSelf, hGramOrth, mul_zero, add_zero]
  refine eq_add_of_norm_le ?_ ?_
  · rw [← sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _), norm, ← inner_self, hGramSum]
  · rw [norm, inner_comm, xz, inner_comm, hGramAdd]

end PartitionFiltrationModel
end AuxiliaryTheory.PlanarValuation
