/- Reading edition
Uses closure arguments and continuity of lattice operations to show that whenever two norm
realizations differ by a constant factor, relative heights of corresponding submodules
scale by the same factor.
-/

module

public import P.Auxiliary.M.MatchedSubspaceRelationScalingPart2
import P.Auxiliary.S.SymmetrizedRelationEMetricCompleteness

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal AuxiliaryTheory.FiniteCoordinates
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.NormRealization
open SubmoduleModel SubmoduleModel.Sub FiniteCoordinates RankRealization
variable {C R : Type} [Preorder C] [Preorder R] {r r' : OrderedMatrixRank C R} {ρ : RankRealization r}
  {ρ' : RankRealization r'} {ι integerShift : Type} [Fintype ι] [Fintype integerShift] {b₀ : integerShift → R}

private def matchedPairs (ρ : RankRealization r) (ρ' : RankRealization r') (b₀ : integerShift → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | MatchedGenerated ρ ρ' b₀ p.1 p.2}

private theorem mem_closure_prod_map {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β => f p.1 p.2) (hf' : Continuous fun p : α' × β' => f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : StrictMeasuredSystem.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_map_sup (L : M.toSubmoduleModel.Sub κ) :
    Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => p.1.map t ⊔ L :=
  continuous_of_rel_le_add (f := fun A (_ : M.toSubmoduleModel.Sub ι) => A.map t ⊔ L) fun A A' _ _ =>
    ((M.rel_sup_le _ _ L).trans (M.rel_map_le t A A')).trans le_self_add
private theorem continuous_inf_comap :
    Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub κ => p.1 ⊓ p.2.comap2 t :=
  continuous_of_rel_le_add (f := fun A B => A ⊓ B.comap2 t) fun A A' B B' =>
    (M.rel_inf_le_add _ _ _ _).trans (add_le_add le_rfl (M.rel_comap_le t B B'))
end ops

private theorem mem_closure_of_compatible {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : CorrespondingSubmodules ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (matchedPairs ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (MatchedGenerated.mk (MatchedBasic.mk a b q p) m)
  | sup _ _ ihx2 hClosed20 =>
    exact mem_closure_prod_map ihx2 hClosed20 (· ⊔ ·) (· ⊔ ·) FiniteCoordinates.continuous_sup FiniteCoordinates.continuous_sup
      fun p hp q hq => MatchedGenerated.sup2 hp hq
  | inf _ _ ihx2 hClosed20 =>
    exact mem_closure_prod_map ihx2 hClosed20 (· ⊓ ·) (· ⊓ ·) FiniteCoordinates.continuous_inf FiniteCoordinates.continuous_inf
      fun p hp q hq => MatchedGenerated.inf2 hp hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact mem_closure_prod_map ih ih (fun X _ => X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ => X.map t ⊔ (ρ'.low b₀).pow κ) (continuous_map_sup t _) (continuous_map_sup t _)
      fun p hp _ _ => MatchedGenerated.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ ihx2 hClosed20 =>
    exact mem_closure_prod_map ihx2 hClosed20 (fun X Y => X ⊓ Y.comap2 t) (fun X Y => X ⊓ Y.comap2 t)
      (continuous_inf_comap t) (continuous_inf_comap t)
      fun p hp q hq => MatchedGenerated.comap2 (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
  | lim _ h₁ h₂ ih =>
    exact isClosed_closure.mem_of_tendsto
      ((FiniteCoordinates.tendsto_iff_rel_add_rel.2 h₁).prodMk_nhds (FiniteCoordinates.tendsto_iff_rel_add_rel.2 h₂)) (Eventually.of_forall ih)

theorem rel_eq_mul_of_norm_eq_mul {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R)
    (a : ι → C) (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : CorrespondingSubmodules ρ ρ' b₀ ι A A') (hB : CorrespondingSubmodules ρ ρ' b₀ ι B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have key : closure (matchedPairs ρ ρ' b₀ ι ×ˢ matchedPairs ρ ρ' b₀ ι) ⊆
      {x | ρ'.M.rel x.1.2 x.2.2 = c * ρ.M.rel x.1.1 x.2.1} :=
    closure_minimal (fun x hx => MatchedGenerated.rel_eq_of_mem_graphClosure hN hx.1 hx.2) (isClosed_eq
      (continuous_rel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_rel.comp (continuous_fst.fst.prodMk continuous_snd.fst))))
  exact key (closure_prod_eq.symm.subset (Set.mk_mem_prod (mem_closure_of_compatible hA) (mem_closure_of_compatible hB)))

end AuxiliaryTheory.PlanarValuation.NormRealization
