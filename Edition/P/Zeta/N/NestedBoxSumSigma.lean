/- Reading edition
Shows that the iterated box sum over a sigma type equals the nested box sum over blocks
and their members, assuming all terms lie in a flat subcone.
Warning: the namespace name `ParameterEstimates` is shared and left unchanged. No
parameter estimate is stated here.
-/

module

public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones

@[expose] public section

noncomputable section
namespace ZetaTheory.ParameterEstimates.BoxSumAssembly
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : Set X}

theorem boxSum_sigma_eq_nested (h : FlatSubcone K) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] (u : (Σ b, σ b) → X) (hu : ∀ k, u k ∈ K) :
    coneSum Finset.univ u = coneSum Finset.univ fun b => coneSum Finset.univ fun α => u ⟨b, α⟩ := by
  have key : ∀ t : Finset β, coneSum (t.sigma fun _ => Finset.univ) u =
      coneSum t fun b => coneSum Finset.univ fun α => u ⟨b, α⟩ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (∅ : Finset β).sigma (fun b => (Finset.univ : Finset (σ b))) = ∅ := by ext x; simp
      rw [he, boxSum_empty, boxSum_empty]
    | @insert b t hb ih =>
      have hsplit : (insert b t).sigma (fun _ => (Finset.univ : Finset (σ _))) =
          (Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b) ∪
            t.sigma fun _ => Finset.univ := by
        ext ⟨a, α⟩
        simp only [Finset.mem_union, Finset.mem_sigma, Finset.mem_insert, Finset.mem_univ, and_true,
          Finset.mem_map, Function.Embedding.sigmaMk_apply, true_and]
        constructor
        · rintro (rfl | ha)
          · exact Or.inl ⟨α, rfl⟩
          · exact Or.inr ha
        · rintro (⟨x, hx⟩ | ha)
          · exact Or.inl (congrArg Sigma.fst hx).symm
          · exact Or.inr ha
      have hd : Disjoint ((Finset.univ : Finset (σ b)).map (Function.Embedding.sigmaMk b))
          (t.sigma fun _ => Finset.univ) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, α⟩ h1 h2
        obtain ⟨x, -, hx⟩ := Finset.mem_map.mp h1
        have hab : b = a := congrArg Sigma.fst hx
        rw [Finset.mem_sigma] at h2
        exact hb (hab ▸ h2.1)
      rw [hsplit, boxSum_union h hd (fun k _ => hu k), ih,
        boxSum_map h _ _ (fun k _ => hu k),
        finset_box_sum_insert_of_flat h hb (fun j _ => boxSum_mem h _ fun α _ => hu ⟨j, α⟩)]
      rfl
  rw [← key Finset.univ, Finset.univ_sigma_univ]

end ZetaTheory.ParameterEstimates.BoxSumAssembly
