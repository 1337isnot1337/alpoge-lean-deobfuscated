/- Reading edition
Proves algebraic rules for finite box sums inside a flat subcone, including scalar
distribution, vanishing, splitting, reindexing, product decomposition and additivity of
the Gram pairing.
-/

module

public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem smul_foldr_box_eq_foldr_map_smul (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [MetricCone.smul_box, ih]

@[simp] theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := by simp [coneSum]
@[simp] theorem finsetBoxSum_singleton (a : σ) (u : σ → X) : coneSum {a} u = u a := by simp [coneSum]
theorem finsetBoxSum_congr (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  unfold coneSum
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_box_sum (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • coneSum s u = coneSum s fun i => c • u i := by
  simp only [coneSum, smul_foldr_box_eq_foldr_map_smul, List.map_map]
  rfl
theorem finsetBoxSum_zero (h : ∀ i ∈ s, u i = 0) : coneSum s u = 0 := by
  rw [finsetBoxSum_congr (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← smul_box_sum,
    MetricCone.zero_smul2]

end AuxiliaryTheory.PrimeCoordinates

namespace AuxiliaryTheory.MetricCone.FlatSubcone
open PrimeCoordinates
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : FlatSubcone 𝒦)
include h

theorem toClosedCone : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finsetBoxSum_mem (hu : ∀ i ∈ s, u i ∈ 𝒦) : coneSum s u ∈ 𝒦 := h.toClosedCone.coneSum hu
theorem of_subset2 {subsetK : Set X} (h' : IsBoxCone subsetK) (sub : subsetK ⊆ 𝒦) : FlatSubcone subsetK :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, pairing2 z x = pairing2 z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, dist_sq_eq_norm_sq_sub_inner x y, inner_self x, inner_self y, inner_comm y x]
  simpa using hxy
theorem sum_inner_le_inner_finset_box_sum {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    pairing2 z (coneSum s u) = ∑ i ∈ s, pairing2 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finset_box_sum_insert_of_flat h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finsetBoxSum_mem hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem finsetBoxSum_box (hu : ∀ i ∈ s, u i ∈ 𝒦) (hWitness : ∀ i ∈ s, v i ∈ 𝒦) :
    coneSum s (fun i => u i ⊞₂ v i) = coneSum s u ⊞₂ coneSum s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (hWitness i hi)
  refine h.ext (h.finsetBoxSum_mem hw) (h.box _ (h.finsetBoxSum_mem hu) _ (h.finsetBoxSum_mem hWitness)) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz hw, h.add _ (h.finsetBoxSum_mem hu) _ (h.finsetBoxSum_mem hWitness) z hz, h.sum_inner_le_inner_finset_box_sum hz hu,
    h.sum_inner_le_inner_finset_box_sum hz hWitness, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (hWitness i hi) z hz
theorem finsetBoxSum_eq_single {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    coneSum s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.finsetBoxSum_mem hu') hu fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi hiNeA => by rw [h0 i hi hiNeA, inner_zero_right2]
theorem finsetBoxSum_prod {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    coneSum Finset.univ w = coneSum Finset.univ fun a => coneSum Finset.univ fun b => w (a, b) := by
  have hRowSumMem : ∀ a ∈ (Finset.univ : Finset σ), coneSum Finset.univ (fun b : τ => w (a, b)) ∈ 𝒦 :=
    fun a _ => h.finsetBoxSum_mem fun b _ => hw (a, b)
  refine h.ext (h.finsetBoxSum_mem fun q _ => hw q) (h.finsetBoxSum_mem hRowSumMem) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz fun q _ => hw q, h.sum_inner_le_inner_finset_box_sum hz hRowSumMem, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.sum_inner_le_inner_finset_box_sum hz fun b _ => hw (a, b)).symm
theorem finsetBoxSum_range {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    coneSum (Finset.range n) w = coneSum Finset.univ fun i : Fin n => w i := by
  have h1 : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i ∈ 𝒦 := fun i _ => hw i i.2
  refine h.ext (h.finsetBoxSum_mem h1) (h.finsetBoxSum_mem h2) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz h1, h.sum_inner_le_inner_finset_box_sum hz h2, Fin.sum_univ_eq_sum_range (fun i => pairing2 z (w i))]
theorem finsetBoxSum_embedding {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : coneSum Finset.univ u = coneSum Finset.univ (u ∘ i) := by
  refine h.ext (h.finsetBoxSum_mem fun a _ => hu a) (h.finsetBoxSum_mem fun b _ => hu (i b)) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz fun a _ => hu a, h.sum_inner_le_inner_finset_box_sum (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, pairing2 z (u a) = ∑ a, pairing2 z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), inner_zero_right2]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem box_box_comm2 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem finsetBoxSum_split_pair [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    coneSum Finset.univ u = (u a ⊞₂ u b) ⊞₂ coneSum ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.finsetBoxSum_mem hm) (h.box _ hab' _ (h.finsetBoxSum_mem hr)) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz hm, h.add _ hab' _ (h.finsetBoxSum_mem hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.sum_inner_le_inner_finset_box_sum hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end AuxiliaryTheory.MetricCone.FlatSubcone
