/- Reading edition
Defines a weighted tail second moment and proves independence from inputs, quadratic
scaling, additivity on disjoint supports, a square root Lipschitz bound, and an explicit
product formula.
-/

module

public import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W)

namespace WeightedSupportData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, isAdmissibleWeight p (β α))
  {E : Option σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def weightedTailMoment (β : σ → ℝ → ℝ≥0) (E : Option σ → SampleDomain → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  Filtration2.tailSecondMoment (D.digitCone γ (E none)) (D.weightedSum8 β fun α => E (some α)) a

private lemma nondegenerate_some {E : Option σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω o => E o ω) : Uniform2 fun ω α => E (some α) ω :=
  Uniform2.reindex3 hE (Option.some_injective σ)

private lemma fixed_by_stabilizer_weighted_sum_some (D : WeightedSupportData W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, isAdmissibleWeight p (β α)) {E : Option σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω o => E o ω) :
    Invariant2 (fun ω o => E o ω) (D.weightedSum8 β fun α => E (some α)) :=
  Invariant2.mono (WeightedSupportData.fixed_by_stabilizer_weighted_support_sum2 D hβ (nondegenerate_some hE))
    fun _ _ hω => funext fun α => congrFun hω (some α)

private lemma exists_joint_weighted_support_rep (D : WeightedSupportData W)
    {β : σ → ℝ → NNReal} (hβ : ∀ α, isAdmissibleWeight p (β α)) {E : Option σ → SampleDomain → ZMod p}
    (hE : Uniform2 fun ω o => E o ω) {γ γ' : ℝ → NNReal} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    ∃ (ν : Measure (Option (Option σ) → ℝ)) (_ : IsFiniteMeasure ν)
      (Φ : Filtration2.Flat (W.M.Sub Unit) ν) (f f' g : (Option (Option σ) → ℝ) → ℝ),
      Φ.Rep f (D.digitCone γ (E none)) ∧ Φ.Rep f' (D.digitCone γ' (E none)) ∧
        Φ.Rep g (D.weightedSum8 β fun α => E (some α)) := by
  obtain ⟨ν, hν, Φ, hΦ⟩ := WeightedSupportData.exists_flat_coordinate_representation D hE
    (J := Option (Option σ))
    (fun j => j.elim none id) (fun j => j.elim γ' fun o => o.elim γ β)
    (by rintro (_ | _ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, hν, Φ, fun ω => ω (some none), fun ω => ω none, fun ω => ∑ α, ω (some (some α)),
    hΦ (some none), hΦ none, rep_finset_box_sum Finset.univ fun α => hΦ (some (some α))⟩

private lemma is_admissible_weight_indicator_one {I : Set ℝ} (hI : MeasurableSet I) : isAdmissibleWeight p (I.indicator 1) :=
  ⟨measurable_one.indicator hI, ⟨1, by
    rintro _ ⟨μ, -, rfl⟩
    by_cases hμ : μ ∈ I <;> simp [hμ]⟩⟩

private lemma norm_weighted_support_indicator_sq2 (D : WeightedSupportData W)
    {e : SampleDomain → ZMod p} (he : Uniform2 e) {I : Set ℝ} (hI : MeasurableSet I) :
    MetricCone.norm2 (D.digitCone (I.indicator 1) e) ^ 2 = D.m.real I := by
  rw [← MetricCone.inner_self, WeightedSupportData.inner_eq_integral_mul D (is_admissible_weight_indicator_one hI)
    (is_admissible_weight_indicator_one hI) he]
  have hsq : ∀ μ, ((I.indicator 1 μ : NNReal) : ℝ) * (I.indicator 1 μ : NNReal) =
      I.indicator (1 : ℝ → ℝ) μ := by
    intro μ
    by_cases hμ : μ ∈ I <;> simp [hμ]
  simp_rw [hsq]
  exact integral_indicator_one hI

include hβ hE

omit [W.IsDense] in
theorem weighted_tail_moment_eq_of_nondegenerate (hγ : isAdmissibleWeight p γ) {E' : Option σ → SampleDomain → ZMod p} (hRenamed : Uniform2 fun ω o => E' o ω) :
    D.weightedTailMoment β E a γ = D.weightedTailMoment β E' a γ := by
  obtain ⟨g, hg⟩ := Uniform2.exists_renaming_of_fiberCount_eq hE hRenamed
  have hb : g • D.digitCone γ (E none) = D.digitCone γ (E' none) := by
    rw [D.eqv γ hγ g _ (Uniform2.one2 hE none), hg]
  have hr : g • D.weightedSum8 β (fun α => E (some α)) = D.weightedSum8 β fun α => E' (some α) := by
    rw [WeightedSupportData.smul_weighted_support_sum D g hβ (nondegenerate_some hE)]
    simp only [hg]
  show Filtration2.tailSecondMoment _ _ a = Filtration2.tailSecondMoment _ _ a
  rw [← hb, ← hr, tangent_realization_smul_renaming]

theorem weighted_tail_moment_smul (hγ : isAdmissibleWeight p γ) (c : ℝ≥0) : D.weightedTailMoment β E a (c • γ) = c ^ 2 * D.weightedTailMoment β E a γ := by
  obtain ⟨ν, hν, Φ, f, -, g, hf, -, hg⟩ := exists_joint_weighted_support_rep D hβ hE hγ hγ
  show Filtration2.tailSecondMoment _ _ a = _ * Filtration2.tailSecondMoment _ _ a
  rw [WeightedSupportData.smul D hγ (Uniform2.one2 hE none)]
  exact Filtration2.Flat.tailSecondMoment_smul_left hf hg c a

theorem abs_sqrt_weighted_tail_moment_sub_le_dist (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    |√(D.weightedTailMoment β E a γ) - √(D.weightedTailMoment β E a γ')| ≤ dist (D.digitCone γ (E none)) (D.digitCone γ' (E none)) := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := exists_joint_weighted_support_rep D hβ hE hγ hγ'
  exact Filtration2.Flat.abs_sqrt_tail_diff_le_dist hf hf' hg a

theorem weighted_tail_moment_add_of_disjoint (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.weightedTailMoment β E a (γ + γ') = D.weightedTailMoment β E a γ + D.weightedTailMoment β E a γ' := by
  obtain ⟨ν, hν, Φ, f, f', g, hf, hf', hg⟩ := exists_joint_weighted_support_rep D hβ hE hγ hγ'
  have he := Uniform2.one2 hE none
  have hz := WeightedSupportData.fixed_by_stabilizer_weighted_support_sum2 D hβ (nondegenerate_some hE)
  have hip : MetricCone.pairing2 (D.digitCone γ (E none)) (D.digitCone γ' (E none)) = 0 := by
    rw [WeightedSupportData.inner_eq_integral_mul D hγ hγ' he]
    simp [← NNReal.coe_mul, h]
  have hGramZero12 : MetricCone.pairing2 (D.digitCone γ (E none)) (D.weightedSum8 β fun α => E (some α)) = 0 :=
    WeightedSupportData.gram_weighted_support_eq_zero_of_omit D hγ hE (i := some) (fun t => Option.some_ne_none t) hz
  show Filtration2.tailSecondMoment _ _ a = Filtration2.tailSecondMoment _ _ a + Filtration2.tailSecondMoment _ _ a
  rw [WeightedSupportData.add D hγ hγ' he]
  exact WeightedSupportData.tail_second_moment_weighted_support_add D hγ he hE.1
    (WeightedSupportData.fixed_by_stabilizer_weighted_support_coord D hγ' hE none) (fixed_by_stabilizer_weighted_sum_some D hβ hE) hip hGramZero12 hf hf' hg a

theorem weighted_tail_moment_one : D.weightedTailMoment β E a 1 = val ((D.weightedSum8 β fun α => E (some α)).step a) * Real.log p := by
  have he := Uniform2.one2 hE none
  have hind := Uniform2.indep_of_index_ne hE (a := none) (i := some)
    fun t => Option.some_ne_none t
  have hz := WeightedSupportData.fixed_by_stabilizer_weighted_support_sum2 D hβ (nondegenerate_some hE)
  show Filtration2.tailSecondMoment _ _ a = _
  rw [D.one _ he, Filtration2.tail_second_moment_of_independent (val_inf_partition_step_of_indep hind hz) a,
    normFromZero_partitionElement_sq he.1, Uniform2.H he, ZMod.card]

private abbrev optionMultiplicity (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem weighted_tail_moment_lift_argument_perm (hγ : isAdmissibleWeight p γ) : D.weightedTailMoment β E a (γ ∘ liftArgumentPerm p √2) = D.weightedTailMoment β E a γ := by
  let q : Option σ → ℕ := fun o => o.elim 2 fun _ => 1
  have hq : ∀ o, 0 < q o := by rintro (_ | _) <;> simp [q]
  obtain ⟨E', hRenamed⟩ := exists_nondegenerate_family p ((o : Option σ) × Fin (q o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, hx⟩ := WeightedSupportData.power2 D q hq hE hRenamed
  have h2 : (√2 : ℝ) = √((2 : ℕ) : ℝ) := by norm_num
  rw [h2]
  set liftedWeight := γ ∘ liftArgumentPerm p √((2 : ℕ) : ℝ)
  have hLiftedWeightAdmissible : isAdmissibleWeight p liftedWeight := isAdmissibleWeight.liftArgumentPerm hγ (Real.sqrt_pos.2 (by norm_num))
  let i : Fin 2 → Option σ → (o : Option σ) × Fin (q o) := fun l o =>
    o.elim ⟨none, l⟩ fun α => ⟨some α, ⟨0, Nat.one_pos⟩⟩
  have hi : ∀ l, Function.Injective (i l) := by
    intro l
    rintro (_ | α) (_ | α') hh
    · rfl
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact absurd (congrArg Sigma.fst hh) nofun
    · exact congrArg some (Option.some.inj (congrArg Sigma.fst hh))
  let b : Fin 2 → W.M.F := fun l => D.digitCone liftedWeight (E' (i l none))
  let y : W.M.F := D.weightedSum8 β fun α => E' (i 0 (some α))
  have hReindexedNondegenerate : ∀ l, Uniform2 fun ω o => E' (i l o) ω := fun l => Uniform2.reindex3 hRenamed (hi l)
  have hbx : D.digitCone γ (E none) = FiniteRankModel.mapFiltration φ hφ (x (none, ⟨γ, hγ⟩)) := (hx none ⟨γ, hγ⟩).1.symm
  have hrx : (D.weightedSum8 β fun α => E (some α)) =
      FiniteRankModel.mapFiltration φ hφ (coneSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) := by
    rw [map_filtration_box_sum]
    exact congrArg _ <| funext fun α => (hx (some α) ⟨β α, hβ α⟩).1.symm
  have hMapNoneEq : FiniteRankModel.mapFiltration ψ hψ (x (none, ⟨γ, hγ⟩)) =
      (NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ • coneSum (Finset.univ : Finset (Fin 2)) b :=
    (hx none ⟨γ, hγ⟩).2
  have hMapBoxSumEqY : FiniteRankModel.mapFiltration ψ hψ (coneSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
    rw [map_filtration_box_sum]
    refine congrArg (coneSum Finset.univ) (funext fun α => ?_)
    have hs : NNReal.sqrt ((q (some α) : ℕ) : NNReal) = 1 := by simp [q]
    have hUnivEqSingleton : (Finset.univ : Finset (Fin (q (some α)))) = {⟨0, Nat.one_pos⟩} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun l _ => Fin.ext (by
        have := l.2
        simp only [q, Option.elim_some] at this
        simp only
        omega)⟩
    rw [(hx (some α) ⟨β α, hβ α⟩).2, hs, inv_one, one_smul, hUnivEqSingleton]
    simp only [coneSum, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    rw [box_comm, zero_box]
    exact WeightedSupportData.weighted_support_lift_argument_even_pow D (hβ α) (Uniform2.one2 hRenamed _) (q := q (some α)) (n := 0)
      (by simp [q])
  obtain ⟨ν, hν, Φ, hΦ⟩ := WeightedSupportData.exists_flat_coordinate_representation D hRenamed (J := Fin 2 ⊕ σ)
    (Sum.elim (fun l => i l none) fun α => i 0 (some α)) (Sum.elim (fun _ => liftedWeight) β)
    (by rintro (_ | α); exacts [hLiftedWeightAdmissible, hβ α])
  have hb : ∀ l, Φ.Rep (fun ω => ω (Sum.inl l)) (b l) := fun l => hΦ (Sum.inl l)
  have hy : Φ.Rep (fun ω => ∑ α, ω (Sum.inr α)) y := rep_finset_box_sum Finset.univ fun α => hΦ (Sum.inr α)
  have hB : coneSum Finset.univ b = MetricCone.box (b 0) (b 1) := by
    have := rep_finset_box_sum Finset.univ hb
    simp only [Fin.sum_univ_two] at this
    exact Filtration2.Flat.unique2 this (Φ.add (hb 0) (hb 1))
  have hBFixed : Invariant2 (fun ω (_ : Unit) => E' (i 1 none) ω) (b 1) :=
    Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv liftedWeight hLiftedWeightAdmissible) (Uniform2.one2 hRenamed _))
      fun _ _ hω => congrFun hω ()
  have hYFixed : Invariant2 (fun ω α => E' (i 0 (some α)) ω) y :=
    WeightedSupportData.fixed_by_stabilizer_weighted_support_sum2 D hβ (Uniform2.reindex3 hRenamed fun α α' hh => Option.some.inj (hi 0 hh))
  have hip : MetricCone.pairing2 (b 0) (b 1) = 0 :=
    WeightedSupportData.gram_weighted_support_eq_zero_of_omit D hLiftedWeightAdmissible hRenamed (i := fun _ : Unit => i 1 none)
      (fun _ hh => absurd (congrArg (fun s => s.2.val) hh) (by simp [i])) hBFixed
  have hGramZero12 : MetricCone.pairing2 (b 0) y = 0 :=
    WeightedSupportData.gram_weighted_support_eq_zero_of_omit D hLiftedWeightAdmissible hRenamed (i := fun α => i 0 (some α))
      (fun _ hh => by have := congrArg Sigma.fst hh; simp [i] at this) hYFixed
  have hsplit : Filtration2.tailSecondMoment (MetricCone.box (b 0) (b 1)) y a = Filtration2.tailSecondMoment (b 0) y a + Filtration2.tailSecondMoment (b 1) y a :=
    WeightedSupportData.tail_second_moment_weighted_support_add D hLiftedWeightAdmissible (Uniform2.one2 hRenamed _) hRenamed.1
      (WeightedSupportData.fixed_by_stabilizer_weighted_support_coord D hLiftedWeightAdmissible hRenamed _)
      (Invariant2.mono hYFixed fun _ _ hω => funext fun α => congrFun hω _)
      hip hGramZero12 (hb 0) (hb 1) hy a
  have hconj : ∀ l, Filtration2.tailSecondMoment (b l) y a = D.weightedTailMoment β E a liftedWeight := by
    intro l
    rw [← weighted_tail_moment_eq_of_nondegenerate D hβ (hReindexedNondegenerate l) a hLiftedWeightAdmissible hE]
    rfl
  show _ = Filtration2.tailSecondMoment _ _ a
  rw [hbx, hrx, tangent_realization_map_filtration, ← tangent_realization_map_filtration ψ hψ, hMapNoneEq, hMapBoxSumEqY, hB,
    Filtration2.Flat.tailSecondMoment_smul_left (Φ.add (hb 0) (hb 1)) hy, hsplit, hconj, hconj]
  have hc : (((NNReal.sqrt ((2 : ℕ) : NNReal))⁻¹ : NNReal) : ℝ) ^ 2 = 1 / 2 := by
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hc]
  ring

theorem weighted_tail_moment_indicator (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.weightedTailMoment β E a (I.indicator 1) = val ((D.weightedSum8 β fun α => E (some α)).step a) * D.m.real I := by
  have he := Uniform2.one2 hE none
  have := WeightedSupportData.is_finite_measure D
  set s := val ((D.weightedSum8 β fun α => E (some α)).step a)
  obtain ⟨ν, hν, hNuSpec⟩ := exists_measure_of_dominated_additive D.m (fun J => D.weightedTailMoment β E a (J.indicator 1))
    (fun _ _ => Filtration2.tail_second_moment_nonneg _ _ _)
    (fun _ hIndexJ => (Filtration2.tail_second_moment_le_norm_sq _ _ _).trans (norm_weighted_support_indicator_sq2 D he hIndexJ).le)
    (fun J J' hIndexJ hJ' hd => by
      rw [Set.indicator_union_of_disjoint hd]
      refine weighted_tail_moment_add_of_disjoint D hβ hE a (is_admissible_weight_indicator_one hIndexJ) (is_admissible_weight_indicator_one hJ') fun μ => ?_
      by_cases hμ : μ ∈ J
      · simp [hμ, Set.disjoint_left.1 hd hμ]
      · simp [hμ])
  have huniv : ν.real Set.univ = s * Real.log p := by
    rw [hNuSpec _ MeasurableSet.univ, Set.indicator_univ]
    exact weighted_tail_moment_one D hβ hE a
  rw [← hNuSpec I hI, WeightedSupportData.measure_eq_log_measure D hp]
  have hLogBound28 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rcases eq_or_ne s 0 with h0 | h0
  · rw [h0, zero_mul] at huniv ⊢
    exact le_antisymm (huniv ▸ measureReal_mono (Set.subset_univ I)) measureReal_nonneg
  have hs : 0 < s := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
    · exact h1
  have hsupp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
    have hIndexJ : MeasurableSet (Set.Ico 1 (p : ℝ))ᶜ := measurableSet_Ico.compl
    have hle := (hNuSpec _ hIndexJ).trans_le ((Filtration2.tail_second_moment_le_norm_sq _ _ _).trans (norm_weighted_support_indicator_sq2 D he hIndexJ).le)
    have hm0 : D.m.real (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
      simp [measureReal_def, WeightedSupportData.measure_compl_support_eq_zero D]
    rw [hm0] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top ν _)).1 (le_antisymm hle measureReal_nonneg)
  have hNuMapEq : Measure.map (liftArgumentPerm p √2) ν = ν := by
    refine Measure.ext fun J hIndexJ => ?_
    have hJ' : MeasurableSet (liftArgumentPerm p √2 ⁻¹' J) := measurable_normalized_scaling _ hIndexJ
    rw [Measure.map_apply (measurable_normalized_scaling (p := p) _) hIndexJ, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top ν _) (measure_ne_top ν _)]
    change ν.real _ = ν.real _
    rw [hNuSpec _ hJ', hNuSpec _ hIndexJ]
    have hind : (liftArgumentPerm p √2 ⁻¹' J).indicator (1 : ℝ → NNReal) = J.indicator 1 ∘ liftArgumentPerm p √2 := by
      funext μ
      by_cases hμ : liftArgumentPerm p √2 μ ∈ J <;> simp [hμ]
    rw [hind]
    exact weighted_tail_moment_lift_argument_perm D hβ hE a (is_admissible_weight_indicator_one hIndexJ)
  set c : NNReal := (Real.toNNReal s)⁻¹
  have hc : (c : ℝ) = s⁻¹ := by simp [c, hs.le]
  have hSmulNuReal : ∀ J, (c • ν).real J = s⁻¹ * ν.real J := fun J => by
    simp [measureReal_def, hc]
  have hScaledMeasureSpec := eq_log_measure_of_sqrt_two_invariant hp (c • ν)
    (by simp [hsupp])
    (by rw [hSmulNuReal, huniv]; field_simp)
    (by rw [Measure.map_smul, hNuMapEq]; exact (measurable_normalized_scaling (p := p) _).aemeasurable)
  rw [← hScaledMeasureSpec, hSmulNuReal]
  field_simp

private lemma weighted_tail_moment_simple_func (hp : 3 ≤ p) (f : SimpleFunc ℝ NNReal) :
    D.weightedTailMoment β E a f =
      val ((D.weightedSum8 β fun α => E (some α)).step a) * MetricCone.norm2 (D.digitCone f (E none)) ^ 2 := by
  have he := Uniform2.one2 hE none
  refine SimpleFunc.induction (fun c {I} hI => ?_) (fun f g hdis hf hg => ?_) f
  · have hpc : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) =
        c • I.indicator 1 := by
      funext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    rw [hpc, weighted_tail_moment_smul D hβ hE a (is_admissible_weight_indicator_one hI) c, weighted_tail_moment_indicator D hβ hE a hp hI,
      WeightedSupportData.smul D (is_admissible_weight_indicator_one hI) he, MetricCone.normOf_smul, mul_pow,
      norm_weighted_support_indicator_sq2 D he hI]
    ring
  · have hfg : ∀ μ, f μ * g μ = 0 := by
      intro μ
      by_cases hfμ : f μ = 0
      · simp [hfμ]
      · have hMuNotMem := Set.disjoint_left.1 hdis (Function.mem_support.2 hfμ)
        simp only [Function.mem_support, not_not] at hMuNotMem
        simp [hMuNotMem]
    have hip : MetricCone.pairing2 (D.digitCone f (E none)) (D.digitCone g (E none)) = 0 := by
      rw [WeightedSupportData.inner_eq_integral_mul D (admissible_weight_simple_func f) (admissible_weight_simple_func g) he]
      simp [← NNReal.coe_mul, hfg]
    rw [SimpleFunc.coe_add, weighted_tail_moment_add_of_disjoint D hβ hE a (admissible_weight_simple_func f) (admissible_weight_simple_func g) hfg,
      hf, hg, WeightedSupportData.add D (admissible_weight_simple_func f) (admissible_weight_simple_func g) he,
      MetricCone.normOf_box_sq, hip]
    ring

theorem weighted_tail_moment_eq_val_mul_norm_sq (hp : 3 ≤ p) (hγ : isAdmissibleWeight p γ) :
    D.weightedTailMoment β E a γ = val ((D.weightedSum8 β fun α => E (some α)).step a) * norm2 (D.digitCone γ (E none)) ^ 2 := by
  have he := Uniform2.one2 hE none
  have := WeightedSupportData.is_finite_measure D
  set s := val ((D.weightedSum8 β fun α => E (some α)).step a)
  have hs : 0 ≤ s := by
    have h1 := weighted_tail_moment_one D hβ hE a
    have h2 : 0 ≤ D.weightedTailMoment β E a 1 := Filtration2.tail_second_moment_nonneg _ _ _
    have hLogBound28 : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 hLogBound28
  obtain ⟨f, hf⟩ := isAdmissibleWeight.exists_simple_func_integral_sq_sub_tendsto hγ
    (WeightedSupportData.measure_compl_support_eq_zero D)
  set b := D.digitCone γ (E none)
  have hd : Filter.Tendsto (fun n => dist (D.digitCone (f n) (E none)) b) Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hf
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← WeightedSupportData.dist_sq_eq_integral_shiftOverlap D (admissible_weight_simple_func (f n)) hγ he,
      Real.sqrt_sq dist_nonneg]
  have hu : Filter.Tendsto (fun n => √(D.weightedTailMoment β E a (f n))) Filter.atTop
      (nhds √(D.weightedTailMoment β E a γ)) := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hd)
    rw [Real.norm_eq_abs]
    exact abs_sqrt_weighted_tail_moment_sub_le_dist D hβ hE a (admissible_weight_simple_func (f n)) hγ
  have hSqrtTendsto : Filter.Tendsto (fun n => √(D.weightedTailMoment β E a (f n))) Filter.atTop
      (nhds (√s * MetricCone.norm2 b)) := by
    have hmul := hd.const_mul √s
    rw [mul_zero] at hmul
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => ?_) hmul)
    rw [weighted_tail_moment_simple_func D hβ hE a hp (f n), Real.sqrt_mul hs, Real.sqrt_sq (MetricCone.normOf_nonneg _),
      Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ 0) (Real.sqrt_nonneg s)
  have hlim := tendsto_nhds_unique hu hSqrtTendsto
  have h0 : 0 ≤ D.weightedTailMoment β E a γ := Filtration2.tail_second_moment_nonneg _ _ _
  rw [← Real.sq_sqrt h0, hlim, mul_pow, Real.sq_sqrt hs]

end WeightedSupportData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
