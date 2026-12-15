/- Reading edition
Shows that attaching a shared color tag across a vertex set, copied from one vertex,
raises the weighted value by at most the gain in g times log of the tag count.
-/

module

public import P.Auxiliary.M.MultiplicityTypeWeightedValuesPart2
public import P.Auxiliary.T.TaggedTensorTransformsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MultiplicitySlices
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem restricts_copy_common_label (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    RatRestricts T (copyColorToTag S q c T) := by
  obtain ⟨u₀, huSpec10⟩ := hS
  obtain ⟨A, hA⟩ := RatRestricts.linear_combination2 q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by
    rw [ite_eq_right fun h => hm (h u₀ huSpec10).symm, mul_zero]) (by simp), one_mul]
  by_cases h0 : T x = 0
  · simp [h0]
  · exact (ite_eq_left fun u hu => hc x h0 u hu u₀ huSpec10).symm

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem tensor_pow_copy_common_label (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : scale2 n (copyColorToTag S q c T) z =
    copyColorToTag S q (fun v a i => c v (a i)) (scale2 n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [scale2, copyColorToTag, Fintype.prod_ite_zero, funext_iff]
  congr 1
  exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

variable (F : TensorValuation P)

theorem weighted_val_copy_color_le (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (ofFlat F y).weightedValue (copyColorToTag S q c T) (fun v a => wt v a.1) ≤ (ofFlat F y).weightedValue T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  obtain ⟨u₀, huSpec10⟩ := hS
  have hMapNeZero : copyColorToTag S q c T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [copyColorToTag] using And.intro (fun u hu => hc x hx u hu u₀ huSpec10) hx
  refine WeightedValuationBounds.weighted_val_le_of_slice_bounds _ hMapNeZero _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, HasMultiplicity (z v) (τ v)) → coordinateSubmodule (fun _ a => a) (copyColorToTag S q c T) n τ z =
      copyColorToTag S q c' (cut2 T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    have hCutOutEqTensorPow : cut2 T wt n b (fun v i => (z v i).1) = scale2 n T (fun v i => (z v i).1) :=
      ite_eq_left fun v => (hz v).sum_weights_eq fun l => wt v l.1
    rw [multiplicity_slice_apply, ite_eq_left hz, tensor_pow_copy_common_label]
    simp only [copyColorToTag, hCutOutEqTensorPow, c']
  have hres : RatRestricts (coordinateSubmodule (fun _ a => a) (copyColorToTag S q c T) n τ) (copyColorToTag S q c' (cut2 T wt n b)) :=
    rat_restricts_of_masked_comap (fun v a => HasMultiplicity a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (of_multiplicity_slice_ne_zero h).1
  have hCutOutNeZero : cut2 T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (of_multiplicity_slice_ne_zero hz).1] at hz
    simp [copyColorToTag, h] at hz
  have hc' : ∀ x, cut2 T wt n b x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c' u (x u) = c' v (x v) := by
    intro x hx u hu v hv
    have : scale2 n T x ≠ 0 := fun h => hx (by simp [cut2, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v hv
  have h2 := F.val_colorConstraint_le (cut2 T wt n b) y S ⟨u₀, huSpec10⟩ c' hc' q
  change F.val (mkLabeled (copyColorToTag S q c' (cut2 T wt n b)) y) ≤ _ at h2
  have h3 := WeightedValuationBounds.weight_slice_val_add_sum_le (ofFlat F y) h0 wt hCutOutNeZero
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change F.val (mkLabeled _ y) + ∑ v, b v ≤ _
  change F.val (mkLabeled _ y) + ∑ v, b v ≤ _ at h3
  linarith [F.upper_companion hres y]

end AuxiliaryTheory.PlanarValuation.MultiplicitySlices
