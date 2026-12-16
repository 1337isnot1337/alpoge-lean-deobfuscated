/- Reading edition
Under AdmissibleFunctionalBelow, bounds functional differences on weighted copies
and compares copy powers to list sums. Uses divisorTransform for a VanishingWeights
sequence whose atTop ultrafilter limits J and prime Δ ℓ satisfy RespectsPathPowers.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions
import P.Auxiliary.D.DisjointWeightedPartitionCopies
import P.Auxiliary.D.DivisorWeightsAndApproximateCopies

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace PartitionCopies
set_option warn.classDefReducibility false
universe u

section PartitionFamilies
variable (P : LimitConstruction) {f : Functional CoordSlot} (hf : AdmissibleFunctionalBelow PartitionPath.IsFinitelyAdapted P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (hStdBasis : HasStandardBasisColumns v) (β : κ → ℝ)
include hf hStdBasis

private theorem abs_sub_add_le_sum_norm {I I' : Finset CoordSlot} (hd : Disjoint I I') {a b : κ → PartitionPath CoordSlot}
    (ha : ∀ i, (a i).AdaptedTo I) (hb : ∀ i, (b i).AdaptedTo I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).IsFinitelyAdapted := fun i => ⟨I, ha i⟩
  have hAddProp : ∀ i, ((a i).add (b i)).IsFinitelyAdapted := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, dist_self_box, (P.rep.firstMoment_eq_zero_and_norm_eq finite_support_chain_closure P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.scheme_sub_le_sum_pair finite_support_chain_closure P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨hAddProp, hStdBasis⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.tower_zero_bounds finite_support_chain_closure P.model (hAddProp i) (plus i)
  · refine (hf.scheme_sub_le_sum_pair finite_support_chain_closure P.model ⟨v, a, β⟩ _ ⟨plus, hStdBasis⟩ hAddProp).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.tower_zero_bounds finite_support_chain_closure P.model (plus i) (hAddProp i)

private theorem abs_sub_weightedCopies_le {m : ℕ} {I : Fin m → Finset CoordSlot} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : WeightedCopyFamily I A) (𝓖 : WeightedCopyFamily I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → PartitionPath CoordSlot} (hx : ∀ i j, (x i j).AdaptedTo (I j))
    (total : ∀ i, (𝓕.weightedCopies 𝓕.s (x i)).norm = (𝓖.weightedCopies 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.weightedCopies 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.weightedCopies 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.weightedCopies (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, hGSpec, hg⟩ := 𝓕.exists_renaming_of_inj 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.supported_weighted_copies (hx i) ht
  have hSupportedOn := fun i => 𝓖.supported_weighted_copies (hx i) mem
  have off := fun i => 𝓕.supported_weighted_copies (hx i) (Finset.sdiff_subset (t := t))
  have hSupportedOffImage := fun i => 𝓖.supported_weighted_copies (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.weightedCopies (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.weightedCopies t (x i), β⟩ := by
    simpa only [PathScheme.mapPaths, fun i => hg (x i) (hx i)] using
      hf.functional_axioms.move ⟨v, fun i => 𝓕.weightedCopies t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, hStdBasis⟩ hGSpec
  have tail_norm_eq : ∀ i, (𝓖.weightedCopies (𝓖.s \ t.image e) (x i)).norm = (𝓕.weightedCopies (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.weighted_copies_split ht, 𝓖.weighted_copies_split mem] at sq
    rw [PartitionPath.norm_sq_add_of_disjoint (on i) (off i) (𝓕.disjoint_supports_sdiff ht),
      PartitionPath.norm_sq_add_of_disjoint (hSupportedOn i) (hSupportedOffImage i) (𝓖.disjoint_supports_sdiff mem), ← hg (x i) (hx i),
      PartitionPath.IsFinitelyAdapted.norm_move ⟨_, on i⟩ hGSpec, add_right_inj] at sq
    exact (sq_eq_sq₀ (PartitionPath.norm_nonneg2 _) (PartitionPath.norm_nonneg2 _)).1 sq.symm
  have left := abs_sub_add_le_sum_norm P hf hStdBasis β (𝓕.disjoint_supports_sdiff ht) on off
  have right := abs_sub_add_le_sum_norm P hf hStdBasis β (𝓖.disjoint_supports_sdiff mem) hSupportedOn hSupportedOffImage
  simp only [← 𝓕.weighted_copies_split ht, ← 𝓖.weighted_copies_split mem, matched, tail_norm_eq] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.weightedCopies 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.weightedCopies t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.weightedCopies 𝓖.s (x i), β⟩)]

omit hf hStdBasis in
private theorem norm_weightedCopies_tail_le {m : ℕ} {W : SystemTransform} (c : DisjointCopySystem m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → PartitionPath CoordSlot} (hx : ∀ j, (x j).AdaptedTo (c.I j)) :
    ((power2 W c).weightedCopies ((power2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have tail_indices_eq : ((power2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [power2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(power2 W c).norm_sq_weighted_copies hx Finset.sdiff_subset, tail_indices_eq, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [power2, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem abs_sub_weightedCopies_pow_le {m : ℕ} {W : SystemTransform} (c : DisjointCopySystem m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, ApproximateCopyEmbedding W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → PartitionPath CoordSlot}
    (hx : ∀ i j, (x i j).AdaptedTo (c.I j)) :
    |f ⟨v, fun i => W.weightedCopies (c.pow (x i)), β⟩ - f ⟨v, fun i => W.weightedCopies (PartitionPath.listSum2 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := abs_sub_weightedCopies_le P hf hStdBasis β (power2 W c) (basis2 W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [weighted_copies_pow_eq_power W c (hx _), weighted_copies_list_sum_eq_basis W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact norm_weightedCopies_tail_le c hδ (fun j => (h j).tail_weight_le) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← weighted_copies_pow_eq_power W c (hx i), ← weighted_copies_list_sum_eq_basis W c (hx i), W.norm_weighted_copies (c.finite_support_pow_and_list_sum (hx i)).1,
      W.norm_weighted_copies (c.finite_support_pow_and_list_sum (hx i)).2, c.norm_pow_eq_norm_list_sum (hx i)]
end PartitionFamilies

private theorem power_invariant_of_tendsto (P : LimitConstruction) {f f' : Functional CoordSlot} (hf : AdmissibleFunctionalBelow PartitionPath.IsFinitelyAdapted P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ),
      s.IsStandard PartitionPath.IsFinitelyAdapted → Tendsto (fun i => f (s.mapPaths (divisorTransform i).weightedCopies)) l (𝓝 (f' s))) : RespectsPathPowers f' := by
  intro m c ρ κ _ _ _ v x β hStdBasis hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.finite_support_pow_and_list_sum (hx i)).1, hStdBasis⟩).sub
    (lim ⟨v, fun i => PartitionPath.listSum2 (List.ofFn (x i)), β⟩ ⟨fun i => (c.finite_support_pow_and_list_sum (hx i)).2, hStdBasis⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => eventually_exists_copy_embedding (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => abs_sub_weightedCopies_pow_le P hf hStdBasis β c hδ.le h hx
  have hScaledSumTendsto : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto hScaledSumTendsto (eventually_mem_nhdsWithin.mono small)))

theorem exists_transform_power_invariant : ∃ W : ℕ → SystemTransform, SystemTransform.VanishingWeights W ∧ ∀ (P : LimitConstruction) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.SchemeValuesConverge W 𝒰 J Δ → RespectsPathPowers J ∧ ∀ ℓ, ℓ.Prime → RespectsPathPowers (Δ ℓ) :=
  ⟨divisorTransform, divisor_weights_vanish, fun P _ _ _ h𝒰 lim => ⟨power_invariant_of_tendsto P P.model.dominates_self h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => power_invariant_of_tendsto P (P.model.dominates_at_prime hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end AuxiliaryTheory
