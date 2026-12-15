/- Reading edition
Characterizes finite sums in flat subcones by inner products and proves reindexing,
disjoint union, interchange, and double sum formulas with applications to filtrations.
-/

module

public import P.PrimeCoordinates.A.AsymptoticDistanceAndCancellation
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PrimeCoordinates
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ τ : Type}

namespace MetricCone.FlatSubcone
variable {𝒦 : Set X} (h : FlatSubcone 𝒦)
include h
theorem cone_sum_eq_of_inner_sum_eq {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hWitness : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, pairing2 z (u i) = ∑ i ∈ t, pairing2 z (v i)) : coneSum s u = coneSum t v :=
  h.ext (h.finsetBoxSum_mem hu) (h.finsetBoxSum_mem hWitness) fun z hz => by rw [h.sum_inner_le_inner_finset_box_sum hz hu, h.sum_inner_le_inner_finset_box_sum hz hWitness, e z hz]
theorem cone_sum_comm {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (coneSum s fun i => coneSum t fun k => u i k) = coneSum t fun k => coneSum s fun i => u i k := by
  refine h.cone_sum_eq_of_inner_sum_eq (fun i hi => h.finsetBoxSum_mem (hu i hi)) (fun k hk => h.finsetBoxSum_mem fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.sum_inner_le_inner_finset_box_sum hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.sum_inner_le_inner_finset_box_sum hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem cone_sum_union [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    coneSum (s ∪ t) u = coneSum s u ⊞₂ coneSum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.finsetBoxSum_mem hu) (h.box _ (h.finsetBoxSum_mem hs) _ (h.finsetBoxSum_mem ht)) fun z hz => ?_
  rw [h.add _ (h.finsetBoxSum_mem hs) _ (h.finsetBoxSum_mem ht) _ hz, h.sum_inner_le_inner_finset_box_sum hz hu, h.sum_inner_le_inner_finset_box_sum hz hs, h.sum_inner_le_inner_finset_box_sum hz ht,
    Finset.sum_union hd]
theorem cone_sum_map (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    coneSum (t.map f) u = coneSum t fun i => u (f i) :=
  h.cone_sum_eq_of_inner_sum_eq (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => pairing2 z (u i)
theorem inner_cone_sum_cone_sum {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hWitness : ∀ i ∈ t, v i ∈ 𝒦) : pairing2 (coneSum s u) (coneSum t v) = ∑ i ∈ s, ∑ k ∈ t, pairing2 (u i) (v k) := by
  rw [inner_comm, h.sum_inner_le_inner_finset_box_sum (h.finsetBoxSum_mem hWitness) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [inner_comm, h.sum_inner_le_inner_finset_box_sum (hu i hi) hWitness]
end MetricCone.FlatSubcone

namespace PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
theorem cone_sum_const (s : Finset σ) (x : M.F) : (coneSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := flat_subcone_two_generators x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.finsetBoxSum_mem fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.sum_inner_le_inner_finset_box_sum hz fun _ _ => mem, inner_smul_right2]
  simp
theorem cone_sum_fin_two (u : Fin 2 → M.F) : coneSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := flat_subcone_two_generators (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.finsetBoxSum_mem mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.sum_inner_le_inner_finset_box_sum hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end PrimeCoordinates

end AuxiliaryTheory
