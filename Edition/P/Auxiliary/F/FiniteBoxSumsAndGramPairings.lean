/- Reading edition
Establishes reindexing, disjoint union and interchange laws for finite box sums in a
common cone and expands their Gram pairings as double sums.
-/

module

public import P.PrimeCoordinates.A.AsymptoticDistanceUnderShifts
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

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
    (hWitness : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, pairing2 z (u i) = ∑ i ∈ t, pairing2 z (v i)) :
    coneSum s u = coneSum t v :=
  h.ext (h.finsetBoxSum_mem hu) (h.finsetBoxSum_mem hWitness) fun z hz => by
    rw [h.sum_inner_le_inner_finset_box_sum hz hu, h.sum_inner_le_inner_finset_box_sum hz hWitness, e z hz]
theorem cone_sum_comm {s : Finset σ} {t : Finset τ} {u : σ → τ → X}
    (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (coneSum s fun i => coneSum t fun k => u i k) = coneSum t fun k => coneSum s fun i => u i k := by
  refine h.cone_sum_eq_of_inner_sum_eq (fun i hi => h.finsetBoxSum_mem (hu i hi))
    (fun k hk => h.finsetBoxSum_mem fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.sum_inner_le_inner_finset_box_sum hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.sum_inner_le_inner_finset_box_sum hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem cone_sum_union [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X}
    (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : coneSum (s ∪ t) u = coneSum s u ⊞₂ coneSum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.finsetBoxSum_mem hu) (h.box _ (h.finsetBoxSum_mem hs) _ (h.finsetBoxSum_mem ht)) fun z hz => ?_
  rw [h.add _ (h.finsetBoxSum_mem hs) _ (h.finsetBoxSum_mem ht) z hz, h.sum_inner_le_inner_finset_box_sum hz hu, h.sum_inner_le_inner_finset_box_sum hz hs,
    h.sum_inner_le_inner_finset_box_sum hz ht, Finset.sum_union hd]
theorem cone_sum_map (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    coneSum (t.map f) u = coneSum t fun i => u (f i) := by
  have hu' : ∀ i ∈ t.map f, u i ∈ 𝒦 := by
    simpa only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hu
  exact h.cone_sum_eq_of_inner_sum_eq hu' hu fun z _ => Finset.sum_map t f _
theorem inner_cone_sum_cone_sum {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hWitness : ∀ i ∈ t, v i ∈ 𝒦) : pairing2 (coneSum s u) (coneSum t v) = ∑ i ∈ s, ∑ k ∈ t, pairing2 (u i) (v k) := by
  rw [h.sum_inner_le_inner_finset_box_sum (h.finsetBoxSum_mem hu) hWitness, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_comm, h.sum_inner_le_inner_finset_box_sum (hWitness k hk) hu]
  exact Finset.sum_congr rfl fun i _ => inner_comm _ _
end MetricCone.FlatSubcone

namespace PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
theorem cone_sum_const (s : Finset σ) (x : M.F) : (coneSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have hp := flat_subcone_two_generators x x
  have mem : ∀ c : ℝ≥0, c • x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} :=
    fun c => ⟨c, 0, by rw [MetricCone.zero_smul2, box_zero]⟩
  have hx : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := by simpa using mem 1
  refine hp.ext (hp.finsetBoxSum_mem fun _ _ => hx) (mem _) fun z hz => ?_
  rw [hp.sum_inner_le_inner_finset_box_sum hz fun _ _ => hx, inner_smul_right2, Finset.sum_const, nsmul_eq_mul]
  rfl
theorem cone_sum_fin_two (u : Fin 2 → M.F) : coneSum Finset.univ u = u 0 ⊞₂ u 1 := by
  have hp := flat_subcone_two_generators (u 0) (u 1)
  have h0 : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨1, 0, by rw [MetricCone.zero_smul2, box_zero, one_smul]⟩
  have h1 : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨0, 1, by rw [MetricCone.zero_smul2, zero_box, one_smul]⟩
  have hu : ∀ i, u i ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := fun i => by
    fin_cases i
    exacts [h0, h1]
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    finset_box_sum_insert_of_flat hp (by decide) fun i _ => hu i, finsetBoxSum_singleton]
end PrimeCoordinates

end AuxiliaryTheory
