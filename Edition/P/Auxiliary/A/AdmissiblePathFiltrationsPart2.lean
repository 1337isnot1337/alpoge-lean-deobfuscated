/- Reading edition
Proves admissible partition paths are closed under shifts, sums, enlargements and
renamings, and uses filtration realizations to obtain nonnegative quantile inner products,
normalization and additivity of the realized filtrations.
-/

module

public import P.Auxiliary.A.AdaptedPathRealizationsPart2
import P.Auxiliary.R.RenamingInvariantCutRelationPart2
import P.Auxiliary.G.GaussianRankRealizationMassPart2
import P.Auxiliary.S.SubmoduleLatticeRankLemmasPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open MetricCone
variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}

theorem adapted_chain_top_path (I : Finset BinaryIndex) : IsAdmissible I PartitionPath.zeroPath := IntersectionBounds2.adapted_chain_top_path I

theorem IsAdmissible.shift3 {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) (y : ℝ) : IsAdmissible I (shift3 x y) :=
  IntersectionBounds2.admissible_shift h y

theorem IsAdmissible.add {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} (h : IsAdmissible I x) (h' : IsAdmissible I' x') :
    IsAdmissible (I ∪ I') (x.add x') := IntersectionBounds2.admissible_add_union h h'

theorem IsAdmissible.mono {I J : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) (hIndexJ : I ⊆ J) : IsAdmissible J x :=
  IntersectionBounds2.admissible_mono h hIndexJ

theorem IsAdmissible.move {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) {g : Equiv.Perm (Config BinaryIndex)}
    (hg : Renaming g I) : IsAdmissible I (x.move g) := IntersectionBounds2.admissible_move h hg

theorem add_zero2 (x : PartitionPath BinaryIndex) : x.add PartitionPath.zeroPath = x ∧ PartitionPath.zeroPath.add x = x :=
  IntersectionBounds2.add_topPath_and_topPath_add x

theorem shift_add2 (x x' : PartitionPath BinaryIndex) (y : ℝ) : shift3 (x.add x') y = (shift3 x y).add (shift3 x' y) :=
  IntersectionBounds2.shift_add2 x x' y

theorem IsAdmissible.comparable_self {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (h : IsAdmissible I x) : PartitionPath.ComparableOn I x x :=
  IntersectionBounds2.compatible_self h.2

theorem quantile_inner_self_nonneg (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.quantileInner I x x :=
  IntersectionBounds2.quantile_inner_self_nonneg I x

private theorem shift_zero4 {J : Type} {x : J → PartitionPath BinaryIndex} : ∀ j, shift3 (x j) 0 = PartitionPath.zeroPath :=
  fun _ => IntersectionBounds2.scaled_path_zero _

namespace PartitionFiltrationModel
variable (h : PartitionFiltrationModel r) (ρ : RankRealization r)
include h

private theorem gaussian_realizable_const_shift {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x) :
    IsGaussianRealizable r (fun _ : Bool => shift3 x) (fun _ => shift3 x) fun _ _ => PartitionPath.quantileInner I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.comparable_self

theorem exists_filtration_model : Nonempty (StepRealization ρ) := by
  have h0 := gaussian_realizable_const_shift h (adapted_chain_top_path ∅)
  obtain ⟨W⟩ := nonempty_interval_dimension_model ρ.M _ _ le_sup_right
    (by rw [IntersectionBounds2.rel_unit_interval_eq_one h0 shift_zero4 shift_zero4 ρ true]; simp)
  classical
  let F : PartitionPath BinaryIndex → W.N.F := fun x => if hx : x.IsPosAdapted then
    Filtration2.of_dist_le2 _ (IntersectionBounds2.isFiltration_truncated (gaussian_realizable_const_shift h ⟨hx, hx.1.choose_spec⟩) shift_zero4 shift_zero4 W true) else 0
  exact ⟨⟨W, F, fun x hx b => by simp [F, hx]⟩⟩

variable {ρ} (m : StepRealization ρ)

theorem mass2 : m.W.N.mass2 = 1 := IntersectionBounds2.coordinate_mass_eq_one (gaussian_realizable_const_shift h (adapted_chain_top_path ∅)) shift_zero4 shift_zero4 m.W true

theorem dim_column_span_move_eq {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → PartitionPath BinaryIndex)
    (a : κ → ℝ) (g : Equiv.Perm (Config BinaryIndex)) (hx : ∀ i, (x i).IsPosAdapted) (hg : IsLocalRenaming g) :
    FiniteRankModel.size2 (columnSpan v fun i => (m.F ((x i).move g)).step (a i)) =
      FiniteRankModel.size2 (columnSpan v fun i => (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).IsPosAdapted := fun i => by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, hIndexJ⟩ := hg
    exact ((IsAdmissible.mono ⟨hx i, hI⟩ subset_union_left).move
      (PartitionPathRenaming.renaming_mono hIndexJ subset_union_right)).1
  have read := fun y : κ → PartitionPath BinaryIndex => PathDensity.dim_columnSpan_eq_rel m.W le_sup_right v
    (fun i => IntersectionBounds2.le_ray_cut ρ _ (shift3 (y i)) 0 (a i))
    (fun i => IntersectionBounds2.cutOutInWeight_le ρ _ (IntersectionBounds2.scaled_path_zero (y i)) 0 (a i))
  simp only [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, IntersectionBounds2.rel_sigma_cutSubspace_move h ρ _ hx a hg]

theorem exists_gaussian_dim : GaussianStepIntersections PartitionPath.IsPosAdapted m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  have hF := h.chain I (fun j => cond j x' x) (fun j => by cases j <;> assumption) hI
  exact IntersectionBounds2.dim_inf_eq_gaussianQuadrant hF shift_zero4 shift_zero4 m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex) (hx : x.IsPosAdapted) (hx' : x'.IsPosAdapted) (hI : x.AdaptedTo I)
    (hI' : x'.AdaptedTo I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hF := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hc : ∀ j, (![x, x', x.add x'] j).IsPosAdapted := by
    have := (IsAdmissible.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j; fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs => IntersectionBounds2.gram_eq_of_ray_cut_steps hF shift_zero4 shift_zero4 m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := quantile_inner_self_nonneg I x
  have h1 := quantile_inner_self_nonneg I' x'
  have h2 := add_nonneg h0 h1
  set u := PartitionPath.quantileInner I x x
  set w := PartitionPath.quantileInner I' x' x'
  have hGramDiag : pairing2 (m.F x) (m.F x) = u := g 0 0 (√u) (√u) 0 (by simp [h0]) (by simp [h0]) (by simp [h0])
  have hGramXPrimeSelf : pairing2 (m.F x') (m.F x') = w := g 1 1 (√w) (√w) 0 (by simp [h1]) (by simp [h1])
    (by simp [h1])
  have hGramXXPrimeZero : pairing2 (m.F x) (m.F x') = 0 := g 0 1 (√u) 0 (√w) (by simp [h0]) (by simp) (by simp [h1])
  have xz : pairing2 (m.F x) (m.F (x.add x')) = u := g 0 2 (√u) (√u) (√w) (by simp [h0]) (by simp [h0])
    (by simp [h0, h1])
  have yz : pairing2 (m.F x') (m.F (x.add x')) = w := g 1 2 (√w) (√w) (√u) (by simp [h1])
    (by simp [h1]) (by simp [h0, h1, add_comm])
  have hGramSumSelf : pairing2 (m.F (x.add x')) (m.F (x.add x')) = u + w := g 2 2 (√(u + w)) (√(u + w)) 0
    (by simp [h2]) (by simp [h2]) (by simp [h2])
  have hb : norm2 (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [normOf_box_sq, ← inner_self, ← inner_self, hGramDiag, hGramXPrimeSelf, hGramXXPrimeZero]; ring
  refine eq_add_of_norm_le ((sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 ?_) ?_
  · rw [hb, ← inner_self, hGramSumSelf]
  · rw [hb, inner_comm _ (m.F x), inner_comm _ (m.F x'), xz, yz]

end PartitionFiltrationModel
end AuxiliaryTheory.PlanarValuation
