/- Reading edition
Proves algebraic rules for finite box sums inside a flat subcone, including membership,
additivity of pairings, extensionality, reindexing over products, ranges and embeddings,
and rearrangement of nested box sums.
-/

module

public import P.PrimeCoordinates.F.FixedConeProjectionsAndRenamingAverages

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := by simp [coneSum]
@[simp] theorem finsetBoxSum_singleton (a : σ) (u : σ → X) : coneSum {a} u = u a := by simp [coneSum]
theorem finsetBoxSum_congr (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  rw [coneSum, coneSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_finset_box_sum2 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • coneSum s u = coneSum s fun i => c • u i := by
  unfold coneSum
  induction s.toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, smul_box, ih, List.map_cons, List.foldr_cons]
theorem finsetBoxSum_zero (h : ∀ i ∈ s, u i = 0) : coneSum s u = 0 := by
  rw [finsetBoxSum_congr (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, MetricCone.smul_zero2], ← smul_finset_box_sum2,
    MetricCone.zero_smul2]

end AuxiliaryTheory.PrimeCoordinates

namespace AuxiliaryTheory.MetricCone.FlatSubcone
open PrimeCoordinates
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : FlatSubcone 𝒦)
include h

theorem toClosedCone : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finsetBoxSum_mem (hu : ∀ i ∈ s, u i ∈ 𝒦) : coneSum s u ∈ 𝒦 := h.toClosedCone.coneSum hu
theorem of_subset2 {flatSpace : Set X} (h' : IsBoxCone flatSpace) (sub : flatSpace ⊆ 𝒦) : FlatSubcone flatSpace :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, pairing2 z x = pairing2 z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, ← e y hy, e x hx, inner_comm y x]
  ring
theorem sum_inner_le_inner_finset_box_sum {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : pairing2 z (coneSum s u) = ∑ i ∈ s, pairing2 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finset_box_sum_insert_of_flat h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finsetBoxSum_mem hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem finsetBoxSum_box (hu : ∀ i ∈ s, u i ∈ 𝒦) (hWitness : ∀ i ∈ s, v i ∈ 𝒦) :
    coneSum s (fun i => u i ⊞₂ v i) = coneSum s u ⊞₂ coneSum s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (hWitness i hi)
  refine h.ext (h.finsetBoxSum_mem huv) (h.box _ (h.finsetBoxSum_mem hu) _ (h.finsetBoxSum_mem hWitness)) fun z hz => ?_
  rw [h.add _ (h.finsetBoxSum_mem hu) _ (h.finsetBoxSum_mem hWitness) z hz, h.sum_inner_le_inner_finset_box_sum hz huv, h.sum_inner_le_inner_finset_box_sum hz hu, h.sum_inner_le_inner_finset_box_sum hz hWitness,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (hWitness i hi) z hz
theorem finsetBoxSum_eq_single {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : coneSum s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.finsetBoxSum_mem mem) hu fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, inner_zero_right2]]
theorem finsetBoxSum_prod {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    coneSum Finset.univ w = coneSum Finset.univ fun a => coneSum Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (coneSum Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.finsetBoxSum_mem fun b _ => hw _
  refine h.ext (h.finsetBoxSum_mem fun q _ => hw q) (h.finsetBoxSum_mem fun a _ => inner a) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz fun q _ => hw q, h.sum_inner_le_inner_finset_box_sum hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.sum_inner_le_inner_finset_box_sum hz fun b _ => hw _).symm
theorem finsetBoxSum_range {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    coneSum (Finset.range n) w = coneSum Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.finsetBoxSum_mem hr) (h.finsetBoxSum_mem fun i _ => hw i i.2) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz hr, h.sum_inner_le_inner_finset_box_sum hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem finsetBoxSum_embedding {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : coneSum Finset.univ u = coneSum Finset.univ (u ∘ i) := by
  refine h.ext (h.finsetBoxSum_mem fun a _ => hu a) (h.finsetBoxSum_mem fun b _ => hu _) fun z hz => ?_
  rw [h.sum_inner_le_inner_finset_box_sum hz fun a _ => hu a, h.sum_inner_le_inner_finset_box_sum (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, inner_zero_right2]) fun _ => rfl).symm
theorem box_box_comm2 {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have hBounded3 := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ hBounded3) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ hBounded3 z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem finsetBoxSum_split_pair [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    coneSum Finset.univ u = (u a ⊞₂ u b) ⊞₂ coneSum ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.box_assoc2 (hu a) (hu b) (h.finsetBoxSum_mem fun i _ => hu i),
    ← finset_box_sum_insert_of_flat h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← finset_box_sum_insert_of_flat h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end AuxiliaryTheory.MetricCone.FlatSubcone
