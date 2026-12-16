/- Reading edition
States that the relative measure between sigma-matrix combinations of cut subspaces and
the top-path cone is unchanged when every imported path is moved by a renaming
permutation.
-/

module

public import P.Auxiliary.A.AdmissiblePartitionPathsPart2
public import P.Auxiliary.T.TaggedMatrixRankRealizations
import P.Auxiliary.S.SubmoduleLatticeRankLemmasPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.IntersectionBounds2
open SubmoduleModel.Sub

def tagOrderMap {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_sigma_cutSubspace_move {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : PartitionFiltrationModel r) (ρ : RankRealization r)
    {ι σ : Type} [Fintype ι] [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, (x i).IsPosAdapted) (b : ι → ℝ) {g : Equiv.Perm (Config BinaryIndex)} (hg : IsLocalRenaming g) :
    ρ.M.rel ((span2 v fun i => cutSubspace ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩)) =
      ρ.M.rel ((span2 v fun i => cutSubspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩)) := by
  let P := {y : PartitionPath BinaryIndex // y.IsPosAdapted}
  let f₁ : P → PartitionPath BinaryIndex := Subtype.val
  let f₂ : P → PartitionPath BinaryIndex := fun y => y.1.move g
  let ρ₂ := ρ.pull (tagOrderMap f₂) (tagOrderMap f₂)
  let z : Tag P := ⟨⟨PartitionPath.zeroPath, (adapted_chain_top_path ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y => ⟨shift3 (x i) y, importedChain_shift (hx i) y⟩
  have hc := RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k => (b k).c.2) (fun i => (a i).c.2)
        hg)
    (PathDensity.corresponding_sigmaMatrices_sup v fun i =>
      RankRealization.ray_cuts_correspond (ρ.pull (tagOrderMap f₁) (tagOrderMap f₁)) ρ₂ z (γ i) 0 (b i)) (PathDensity.corresponding_pow_kernel z)
  have e₁ (i : ι) : ρ₂.cut2 z (γ i) 0 (b i) = cutSubspace ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ => ρ.cut2 ⟨t, 0⟩ γ 0 (b i)) (move_top_path g) (funext (shift_move _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨PartitionPath.zeroPath, 0⟩ := congrArg (fun t => ρ.K ⟨t, 0⟩) (move_top_path g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end AuxiliaryTheory.PlanarValuation.IntersectionBounds2
