/- Reading edition
Transfers relative ranks of ray-cut column families between two rank realizations and
identifies the dimension of a stepped column span with the corresponding ray-cut rank.
-/

module

public import P.Auxiliary.R.RayCutRankIntegralRepresentationPart2

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PathDensity
open SubmoduleModel SubmoduleModel.Sub

variable {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : CoordinateExtension r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

theorem rel_rayCut_eq_across_realizations (ρ : RankRealization r) (ρ' : RankRealization A.r) (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, IsAdmissible I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((span2 v fun i => pathRayCut ρ' (x i) 0 (b i)) ⊔ pow σ (baseKernel ρ'))
      (pow σ (baseKernel ρ')) =
      ρ.M.rel ((span2 v fun i => cutSubspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩)) := by
  let hom {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
    ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
  let val := hom (Subtype.val (p := IsAdmissible I))
  let columnHom := hom fun y : Subtype (IsAdmissible I) => A.pc y
  let fr := hom fun y : Subtype (IsAdmissible I) => A.pr y
  let k₀ : Tag (Subtype (IsAdmissible I)) := ⟨⟨_, adapted_chain_top_path I⟩, 0⟩
  have hAgreeAux := RankRealization.CorrespondingSubmodules.rel_eq_of_mem_graphClosure (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m
    (fun k => (b k).c.2) fun i => (a i).c.2).trans (one_mul _).symm)
    (corresponding_sigmaMatrices_sup v fun i => (ρ.pull val val).ray_cuts_correspond (ρ'.pull columnHom fr) k₀
      (fun y => ⟨shift3 (x i) y, (hx i).shift3 y⟩) 0 (b i)) (corresponding_pow_kernel k₀)
  rwa [ENNReal.coe_one, one_mul] at hAgreeAux

theorem dim_filtration_span_eq_rayCutRank {ρ : RankRealization r} (m : StepRealization ρ) (ρ' : RankRealization A.r) (v : Matrix σ ι ℤ)
    {x : ι → PartitionPath BinaryIndex}
    (hx : ∀ i, IsAdmissible I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    FiniteRankModel.size2 (columnSpan v fun i => (m.F (x i)).step (β - β₀ i)) =
      rayCutRank ρ' (v.map (↑)) x β₀ β := by
  simp only [m.step _ (hx _).1]
  rw [dim_columnSpan_eq_rel m.W le_sup_right v (fun i => le_ray_cut ρ _ _ _ _) fun i => by
    simpa only [scaled_path_zero] using rayCut_le_sup_at_zero ρ ⟨PartitionPath.zeroPath, 0⟩ (shift3 (x i)) 0 (β - β₀ i),
    rayCutRank, tensorPowBinomTerm, rel_rayCut_eq_across_realizations ρ ρ' _ hx]

end AuxiliaryTheory.PlanarValuation.PathDensity
