/- Reading edition
Combines norm estimates for weighted copy families and approximate copy embeddings to show
that limit functionals respect path powers, yielding vanishing weight schemes whose
convergent limits are power invariant.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditionsPart2
import P.Auxiliary.W.WeightedCopyFamilyNormIdentities
import P.Auxiliary.F.FactorialDivisorWeightSystems

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SigmaProd
set_option warn.classDefReducibility false
universe u

section Specialization10
variable (P : LimitConstruction) {f : Functional CoordSlot} (hf : NestedPowerBound PartitionPath.IsFinitelyAdapted P.J f) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (hWitness : HasStandardBasisColumns v) (β : κ → ℝ)
include hf hWitness

private theorem abs_sub_add_le_sum_norm {I I' : Finset CoordSlot} (hd : Disjoint I I') {a b : κ → PartitionPath CoordSlot}
    (ha : ∀ i, (a i).AdaptedTo I) (hb : ∀ i, (b i).AdaptedTo I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have pa : ∀ i, (a i).IsFinitelyAdapted := fun i => ⟨I, ha i⟩
  have pab : ∀ i, ((a i).add (b i)).IsFinitelyAdapted := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have key : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add _ _ _ _ (ha i) (hb i) hd, MetricCone.dist_self_box,
      (P.rep.state_comparison_of_same_subset chainClosure_reachable P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨(hf.scheme_sub_le_sum_pair chainClosure_reachable P.model ⟨v, fun i => (a i).add (b i), β⟩ a
    ⟨pab, hWitness⟩ pa).trans (Finset.sum_le_sum fun i _ => ?_), (hf.scheme_sub_le_sum_pair chainClosure_reachable P.model
    ⟨v, a, β⟩ (fun i => (a i).add (b i)) ⟨pa, hWitness⟩ pab).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  · exact (P.rep.tower_zero_bounds chainClosure_reachable P.model (pab i) (pa i)).trans
      ((dist_comm _ _).trans (key i)).le
  · exact (P.rep.tower_zero_bounds chainClosure_reachable P.model (pa i) (pab i)).trans (key i).le
private theorem abs_sub_weightedCopies_le {m : ℕ} {I : Fin m → Finset CoordSlot} {A A' : Type} [DecidableEq A]
    [DecidableEq A'] (𝓕 : WeightedCopyFamily I A) (𝓖 : WeightedCopyFamily I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'}
    (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → PartitionPath CoordSlot} (hx : ∀ i j, (x i j).AdaptedTo (I j))
    (total : ∀ i, (𝓕.weightedCopies 𝓕.s (x i)).norm = (𝓖.weightedCopies 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.weightedCopies 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.weightedCopies 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.weightedCopies (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, hGSpec, hg⟩ := 𝓕.exists_renaming_of_perm 𝓖 ht inj mem hj hw
  have sF : 𝓕.s \ t ⊆ 𝓕.s := Finset.sdiff_subset
  have hSdiffSubset : 𝓖.s \ t.image e ⊆ 𝓖.s := Finset.sdiff_subset
  have hAbsSubAddLeSumNorm2 := abs_sub_add_le_sum_norm P hf hWitness β (𝓕.disjoint_supports_sdiff ht) (fun i => 𝓕.supported_weighted_copies (hx i) ht)
    fun i => 𝓕.supported_weighted_copies (hx i) sF
  have hAbsSubAddLeSumNorm := abs_sub_add_le_sum_norm P hf hWitness β (𝓖.disjoint_supports_sdiff mem) (fun i => 𝓖.supported_weighted_copies (hx i) mem)
    fun i => 𝓖.supported_weighted_copies (hx i) hSdiffSubset
  have mv : f ⟨v, fun i => 𝓖.weightedCopies (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.weightedCopies t (x i), β⟩ := by
    rw [← hf.additionLawsExistIff.move ⟨v, fun i => 𝓕.weightedCopies t (x i), β⟩ g ⟨fun i => ⟨_, 𝓕.supported_weighted_copies (hx i) ht⟩, hWitness⟩ hGSpec]
    simp [PathScheme.mapPaths, hg _ (hx _)]
  have nR : ∀ i, (𝓖.weightedCopies (𝓖.s \ t.image e) (x i)).norm ≤ (𝓕.weightedCopies (𝓕.s \ t) (x i)).norm := fun i => by
    have a1 := PartitionPath.norm_sq_add_of_disjoint (𝓕.supported_weighted_copies (hx i) ht) (𝓕.supported_weighted_copies (hx i) sF) (𝓕.disjoint_supports_sdiff ht)
    have a2 := PartitionPath.norm_sq_add_of_disjoint (𝓖.supported_weighted_copies (hx i) mem) (𝓖.supported_weighted_copies (hx i) hSdiffSubset) (𝓖.disjoint_supports_sdiff mem)
    rw [← 𝓕.weighted_copies_split ht, total i] at a1
    rw [← 𝓖.weighted_copies_split mem, ← hg _ (hx i), PartitionPath.IsFinitelyAdapted.norm_move ⟨_, 𝓕.supported_weighted_copies (hx i) ht⟩ hGSpec] at a2
    exact le_of_sq_le_sq (by linarith) (PartitionPath.norm_nonneg2 _)
  have hS := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => nR i
  rw [funext fun i => 𝓕.weighted_copies_split ht (x i), funext fun i => 𝓖.weighted_copies_split mem (x i)]
  rw [abs_le] at hAbsSubAddLeSumNorm2 hAbsSubAddLeSumNorm ⊢
  constructor <;> linarith [hAbsSubAddLeSumNorm2.1, hAbsSubAddLeSumNorm2.2, hAbsSubAddLeSumNorm.1, hAbsSubAddLeSumNorm.2]
omit hf hWitness in
private theorem norm_weightedCopies_tail_le {m : ℕ} {W : SystemTransform} (c : DisjointCopySystem m) {δ : ℝ} (hδ : 0 ≤ δ)
    {T : Fin m → Finset ℕ} (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → PartitionPath CoordSlot}
    (hx : ∀ j, (x j).AdaptedTo (c.I j)) :
    ((power2 W c).weightedCopies ((power2 W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have e : (power2 W c).s \ Finset.univ.sigma (fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext ⟨j, k, n⟩; simp [power2]
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(power2 W c).norm_sq_weighted_copies hx (e ▸ Finset.sdiff_subset), mul_pow, Real.sq_sqrt (by positivity),
    Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hq : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [power2, Finset.sum_product, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_pow, div_pow, one_pow, Real.sq_sqrt hq.le]
        exact Finset.sum_congr rfl fun n _ => by field_simp
    _ ≤ δ ^ 2 * (x j).norm ^ 2 := by gcongr; exact hT j
private theorem abs_sub_weightedCopies_pow_le {m : ℕ} {W : SystemTransform} (c : DisjointCopySystem m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, ApproximateCopyEmbedding W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → PartitionPath CoordSlot}
    (hx : ∀ i j, (x i j).AdaptedTo (c.I j)) :
    |f ⟨v, fun i => W.weightedCopies (c.pow (x i)), β⟩ -
      f ⟨v, fun i => W.weightedCopies (PartitionPath.listSum2 (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  choose T e hA using hW
  rw [funext fun i => weighted_copies_pow_eq_power W c (hx i), funext fun i => weighted_copies_list_sum_eq_basis W c (hx i)]
  have inj : Function.Injective fun a : Σ j, Fin (c.q j) × ℕ => (a.1, e a.1 a.2) := by
    rintro ⟨j, k, n⟩ ⟨j', k', n'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hA j).inj h)
    rfl
  refine (abs_sub_weightedCopies_le P hf hWitness β (power2 W c) (basis2 W c)
    (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (fun ⟨j, k, n⟩ ha => by simpa [power2] using (hA j).sub (by simpa using ha)) inj
    (Finset.image_subset_iff.2 fun ⟨j, k, n⟩ ha => by
      simpa [basis2] using (hA j).mem k n (by simpa using ha))
    (fun _ _ => rfl) (fun ⟨j, k, n⟩ ha => (hA j).weight k n (by simpa using ha)) hx fun i => by
    simp only [← weighted_copies_pow_eq_power W c (hx i), ← weighted_copies_list_sum_eq_basis W c (hx i), W.norm_weighted_copies, c.finite_support_pow_and_list_sum (hx i),
      c.norm_pow_eq_norm_list_sum (hx i)]).trans ?_
  rw [mul_left_comm δ 2, Finset.mul_sum _ _ δ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    norm_weightedCopies_tail_le c hδ (fun j => (hA j).combined_hypotheses) (hx i)) two_pos.le
end Specialization10

private theorem power_invariant_of_tendsto (P : LimitConstruction) {f f' : Functional CoordSlot} (hf : NestedPowerBound PartitionPath.IsFinitelyAdapted P.J f)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme CoordSlot ρ κ),
      s.IsStandard PartitionPath.IsFinitelyAdapted → Tendsto (fun i => f (s.mapPaths (generated_app i).weightedCopies)) l (𝓝 (f' s))) :
    RespectsPathPowers f' := by
  intro m c ρ κ _ _ _ v x β hWitness hx
  have lim' := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.finite_support_pow_and_list_sum (hx i)).1, hWitness⟩).sub
    (lim ⟨v, fun i => PartitionPath.listSum2 (List.ofFn (x i)), β⟩ ⟨fun i => (c.finite_support_pow_and_list_sum (hx i)).2, hWitness⟩)).abs
  have hC : 0 ≤ 2 * ∑ i, √(∑ j, (x i j).norm ^ 2) := by positivity
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hδ := div_pos hε (add_pos_of_nonneg_of_pos hC one_pos)
  refine (le_of_tendsto lim' (((Filter.eventually_all.2 fun j =>
    eventually_exists_copy_embedding (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono fun i hi =>
      abs_sub_weightedCopies_pow_le P hf hWitness β c hδ.le hi hx)).trans ?_
  rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
theorem exists_transform_power_invariant : ∃ W : ℕ → SystemTransform, SystemTransform.VanishingWeights W ∧
    ∀ (P : LimitConstruction) (𝒰 : Ultrafilter ℕ) J Δ, (𝒰 : Filter ℕ) ≤ atTop → P.SchemeValuesConverge W 𝒰 J Δ →
      RespectsPathPowers J ∧ ∀ ℓ, ℓ.Prime → RespectsPathPowers (Δ ℓ) := by
  exact ⟨generated_app, divisor_weights_vanish, fun P 𝒰 J Δ hl h =>
    ⟨power_invariant_of_tendsto P P.model.nestedBound_self hl fun s hs => (h s hs).1, fun ℓ hℓ =>
      power_invariant_of_tendsto P (P.model.nestedBound_at_prime hℓ) hl fun s hs => (h s hs).2 ℓ hℓ⟩⟩
end AuxiliaryTheory
