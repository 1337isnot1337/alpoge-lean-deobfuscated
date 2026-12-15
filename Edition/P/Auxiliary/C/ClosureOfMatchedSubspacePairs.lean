/- Reading edition
Uses continuity of lattice and matrix operations to show matched pairs lie in a closure,
deducing relative sizes scale by c whenever the underlying norms scale by c.
-/

module

public import P.Auxiliary.M.MatchedSubspaceRelationScaling
import P.Auxiliary.C.CompleteExtendedMetricOnSubmodules

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal AuxiliaryTheory.SubmoduleMetric
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub SubmoduleMetric RankRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} {ρ : RankRealization r} {ρ' : RankRealization r'}
  {ι integerShift : Type} [Fintype ι] [Fintype integerShift] {b₀ : integerShift → R}

private def matchedPairs (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | MatchedGenerated ρ ρ' b₀ p.1 p.2}

private theorem closure_pair_map_mem {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : StrictMeasuredSystem.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_map_sup (L : M.toSubmoduleModel.Sub κ) :
    Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => p.1.map t ⊔ L :=
  continuous_of_rel_le_add fun _ _ _ _ => le_add_right ((M.rel_sup_le _ _ _).trans (M.rel_map_le t _ _))
private theorem continuous_inf_comap : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub κ => p.1 ⊓ p.2.comap2 t :=
  continuous_of_rel_le_add fun _ _ _ _ => (M.rel_inf_le_add _ _ _ _).trans (add_le_add le_rfl (M.rel_comap_le t _ _))
end ops

private theorem mem_closure_of_compatible {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : CorrespondingSubmodules ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (matchedPairs ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (MatchedGenerated.mk (.mk a b q p) m)
  | sup _ _ ihx2 hIndRight =>
    exact closure_pair_map_mem (· ⊔ ·) (· ⊔ ·) SubmoduleMetric.continuous_sup SubmoduleMetric.continuous_sup
      ihx2 hIndRight fun _ h _ h' => MatchedGenerated.sup2 h h'
  | inf _ _ ihx2 hIndRight =>
    exact closure_pair_map_mem (· ⊓ ·) (· ⊓ ·) SubmoduleMetric.continuous_inf SubmoduleMetric.continuous_inf
      ihx2 hIndRight fun _ h _ h' => MatchedGenerated.inf2 h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact closure_pair_map_mem (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (continuous_map_sup t ((ρ.low b₀).pow κ))
      (continuous_map_sup t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => MatchedGenerated.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ ihx2 hIndRight =>
    exact closure_pair_map_mem (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.comap2 t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.comap2 t) (continuous_inf_comap t) (continuous_inf_comap t)
      ihx2 hIndRight fun _ h _ h' => MatchedGenerated.comap2 t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((tendsto_iff_rel_add_rel.2 lim).prodMk_nhds (tendsto_iff_rel_add_rel.2 lim')) (.of_forall ih)

theorem rel_eq_mul_of_norm_eq_mul {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : CorrespondingSubmodules ρ ρ' b₀ ι A A') (hB : CorrespondingSubmodules ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuous_rel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_rel.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (matchedPairs ρ ρ' b₀ ι ×ˢ matchedPairs ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨mem_closure_of_compatible hA, mem_closure_of_compatible hB⟩
  exact closed.closure_subset_iff.2 (fun _ h => MatchedGenerated.rel_eq_of_mem_graphClosure hN h.1 h.2) mem

end AuxiliaryTheory.PlanarValuation.NormRealization
