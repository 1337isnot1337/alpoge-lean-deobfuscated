/- Reading edition
Uses scaling invariance and approximation by simple functions to factor weighted tail
second moments into a step value and a squared norm when p ≥ 3.
-/

module

public import P.PrimeCoordinates.W.WeightedSupportsOfIndependentCoordinates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)
namespace WeightedSupportSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {β : σ → ℝ → ℝ≥0} (hβ : ∀ α, isAdmissibleWeight p (β α))
  {E : Option σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω o => E o ω) {γ γ' : ℝ → ℝ≥0} (a : ℝ)

def weightedTailSecondMoment (β : σ → ℝ → ℝ≥0) (E : Option σ → SampleDomain → ZMod p) (a : ℝ) (γ : ℝ → ℝ≥0) : ℝ :=
  Filtration2.tailSecondMoment (D.fibre_interp_indicator_eq_box_add γ (E none)) (D.weightedSupportSum β fun α => E (some α)) a

include hβ hE
omit [W.IsDense] in
private theorem support_sum_fixed_by_some_stabilizer : Invariant2 (fun ω α => E (some α) ω) (D.weightedSupportSum β fun α => E (some α)) :=
  D.fixed_weighted_support_sum hβ (hE.reindex3 (Option.some_injective σ))

omit [W.IsDense] in
theorem weighted_tail_eq_of_nondegenerate (hγ : isAdmissibleWeight p γ) {E' : Option σ → SampleDomain → ZMod p} (hEPrime : Uniform2 fun ω o => E' o ω) :
    D.weightedTailSecondMoment β E a γ = D.weightedTailSecondMoment β E' a γ := by
  obtain ⟨g, hg⟩ := hE.exists_renaming_of_fiberCount_eq hEPrime
  rw [weightedTailSecondMoment, ← tail_second_moment_smul g, D.eqv γ hγ g _ (hE.one2 none), D.smul_weighted_support_sum g hβ (hE.reindex3 (Option.some_injective σ))]
  simp only [hg, weightedTailSecondMoment]

private theorem exists_joint_flat_rep_tail (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    ∃ (ν : Measure (Bool ⊕ σ → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Filtration2.Flat (W.M.Sub Unit) ν) (f f' g : _ → ℝ),
      Φ.Rep f (D.fibre_interp_indicator_eq_box_add γ (E none)) ∧ Φ.Rep f' (D.fibre_interp_indicator_eq_box_add γ' (E none)) ∧ Φ.Rep g (D.weightedSupportSum β fun α => E (some α)) := by
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_flat_coordinate_representation hE (J := Bool ⊕ σ) (Sum.elim (fun _ => none) some)
    (Sum.elim (fun b => cond b γ γ') β) (by rintro (⟨_ | _⟩ | α); exacts [hγ', hγ, hβ α])
  exact ⟨ν, fin, Φ, _, _, _, rep (.inl true), rep (.inl false), rep_finset_box_sum _ fun α => rep (.inr α)⟩

theorem weighted_tail_smul (hγ : isAdmissibleWeight p γ) (c : ℝ≥0) : D.weightedTailSecondMoment β E a (c • γ) = c ^ 2 * D.weightedTailSecondMoment β E a γ := by
  obtain ⟨ν, _, Φ, f, -, g, degreeBound3, -, hFlatRep⟩ := D.exists_joint_flat_rep_tail hβ hE hγ hγ
  rw [weightedTailSecondMoment, D.smul hγ (hE.one2 none), Filtration2.Flat.tailSecondMoment_smul_left degreeBound3 hFlatRep, weightedTailSecondMoment]

theorem abs_sqrt_weighted_tail_sub_le_dist (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    |√(D.weightedTailSecondMoment β E a γ) - √(D.weightedTailSecondMoment β E a γ')| ≤ dist (D.fibre_interp_indicator_eq_box_add γ (E none)) (D.fibre_interp_indicator_eq_box_add γ' (E none)) := by
  obtain ⟨ν, _, Φ, f, f', g, degreeBound3, hPhiApprox, hFlatRep⟩ := D.exists_joint_flat_rep_tail hβ hE hγ hγ'
  exact Filtration2.Flat.abs_sqrt_tail_diff_le_dist degreeBound3 hPhiApprox hFlatRep a

theorem weighted_tail_add_of_disjoint (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (h : ∀ μ, γ μ * γ' μ = 0) :
    D.weightedTailSecondMoment β E a (γ + γ') = D.weightedTailSecondMoment β E a γ + D.weightedTailSecondMoment β E a γ' := by
  obtain ⟨ν, _, Φ, f, f', g, degreeBound3, hPhiApprox, hFlatRep⟩ := D.exists_joint_flat_rep_tail hβ hE hγ hγ'
  have hSupportSumFixed := D.support_sum_fixed_by_some_stabilizer hβ hE
  rw [weightedTailSecondMoment, D.add hγ hγ' (hE.one2 none)]
  refine D.tail_second_moment_weighted_box hγ (hE.one2 none) hE.1 (D.weighted_support_fixed_by_stabilizer hγ' hE none)
    (hSupportSumFixed.mono fun _ _ e => funext fun α => congrFun e (some α)) ?_
    (D.gram_weighted_support_eq_zero hγ hE (fun α => Option.some_ne_none α) hSupportSumFixed) degreeBound3 hPhiApprox hFlatRep a
  simp only [D.inner_eq_integral_mul hγ hγ' (hE.one2 none), ← NNReal.coe_mul, h, NNReal.coe_zero, integral_zero]

theorem weighted_tail_one : D.weightedTailSecondMoment β E a 1 = val ((D.weightedSupportSum β fun α => E (some α)).step a) * Real.log p := by
  rw [weightedTailSecondMoment, D.one _ (hE.one2 none),
    Filtration2.tail_second_moment_of_independent (val_partition_inf_of_indep (hE.indep_of_avoiding_coordinate fun α => Option.some_ne_none α) (D.support_sum_fixed_by_some_stabilizer hβ hE)),
    normFromZero_partitionElement_sq (hE.one2 none).1, (hE.one2 none).H, ZMod.card]

private abbrev tailCopyCount (σ : Type) : Option σ → ℕ
  | none => 2
  | some _ => 1

theorem weighted_tail_lift_sqrt_two (hγ : isAdmissibleWeight p γ) : D.weightedTailSecondMoment β E a (γ ∘ fractionalScale p √2) = D.weightedTailSecondMoment β E a γ := by
  have hr : isAdmissibleWeight p (γ ∘ fractionalScale p √2) := hγ.fractionalScale (Real.sqrt_pos.2 two_pos)
  obtain ⟨E', hEPrime⟩ := exists_nondegenerate_family p (Σ o, Fin (tailCopyCount σ o))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.power2 (tailCopyCount σ) (by rintro (_ | _) <;> simp) hE hEPrime
  let i : Fin 2 → Option σ → Σ o, Fin (tailCopyCount σ o) := fun l o => o.elim ⟨none, l⟩ fun α => ⟨some α, 0⟩
  have hi : ∀ l, Function.Injective (i l) := fun l =>
    Function.LeftInverse.injective (g := Sigma.fst) (by rintro (_ | _) <;> rfl)
  have hReindex := fun l => hEPrime.reindex3 (hi l)
  set y := D.weightedSupportSum β fun α => E' ⟨some α, 0⟩ with hy
  have hYFixed : Invariant2 (fun ω α => E' ⟨some α, 0⟩ ω) y := D.support_sum_fixed_by_some_stabilizer hβ (hReindex 0)
  have transfer : D.weightedTailSecondMoment β E a γ = Filtration2.tailSecondMoment ((NNReal.sqrt 2)⁻¹ • coneSum Finset.univ fun l : Fin 2 =>
      D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √2) (E' ⟨none, l⟩)) y a := by
    have left : FiniteRankModel.mapFiltration φ hφ (coneSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = D.weightedSupportSum β fun α => E (some α) := by
      rw [map_filtration_box_sum]
      exact congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).1)
    have right : FiniteRankModel.mapFiltration ψ hψ (coneSum Finset.univ fun α => x (some α, ⟨β α, hβ α⟩)) = y := by
      rw [map_filtration_box_sum]
      refine congrArg _ (funext fun α => (hx (some α) ⟨β α, hβ α⟩).2.trans ?_)
      simpa [coneSum] using D.weighted_support_comp_even_power (hβ α) (hEPrime.one2 _) (q := 1) (n := 0) rfl
    rw [weightedTailSecondMoment, ← (hx none ⟨γ, hγ⟩).1, ← left, tail_second_moment_map_filtration, ← tail_second_moment_map_filtration ψ hψ, right, (hx none ⟨γ, hγ⟩).2]
    simp only [Nat.cast_ofNat]
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_coordinate_representation hEPrime id (fun j => j.1.elim (γ ∘ fractionalScale p √2) β)
    (by rintro ⟨_ | α, l⟩; exacts [hr, hβ α])
  have ry : Φ.Rep _ y := rep_finset_box_sum _ fun α => rep ⟨some α, 0⟩
  have hNoneSupportRep : ∀ l : Fin 2, Φ.Rep (fun ω => ω ⟨none, l⟩) (D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √2) (E' ⟨none, l⟩)) := fun l => rep ⟨none, l⟩
  have r₀ := hNoneSupportRep 0
  have r₁ := hNoneSupportRep 1
  have hSum9 := rep_finset_box_sum Finset.univ hNoneSupportRep
  have two : (coneSum Finset.univ fun l : Fin 2 => D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √2) (E' ⟨none, l⟩)) =
      D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √2) (E' ⟨none, 0⟩) ⊞₂ D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √2) (E' ⟨none, 1⟩) :=
    Filtration2.Flat.unique2 (by simpa only [Fin.sum_univ_two] using hSum9) (Φ.add r₀ r₁)
  have hNoneGramZero : pairing2 (D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √2) (E' ⟨none, 0⟩)) (D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √2) (E' ⟨none, 1⟩)) = 0 :=
    D.gram_weighted_support_eq_zero hr hEPrime (i := fun _ : Unit => ⟨none, 1⟩) (by simp)
      (((D.eqv _ hr).perm_apply_eq_of_fixes_torsion (hEPrime.one2 _)).mono fun _ _ e => congrFun e ())
  rw [transfer, two, Filtration2.Flat.tailSecondMoment_smul_left (Φ.add r₀ r₁) ry, D.tail_second_moment_weighted_box hr (hEPrime.one2 _) hEPrime.1 (D.weighted_support_fixed_by_stabilizer hr hEPrime _)
    (hYFixed.mono fun _ _ e => funext fun α => congrFun e _) hNoneGramZero (D.gram_weighted_support_eq_zero hr hEPrime (by simp) hYFixed) r₀ r₁ ry]
  have e₀ := D.weighted_tail_eq_of_nondegenerate hβ hE a hr (hReindex 0)
  have e₁ := D.weighted_tail_eq_of_nondegenerate hβ hE a hr (hReindex 1)
  change _ = _ * (D.weightedTailSecondMoment β (fun o => E' (i 0 o)) a _ + D.weightedTailSecondMoment β (fun o => E' (i 1 o)) a _)
  rw [← e₀, ← e₁, NNReal.coe_inv, inv_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_ofNat]
  ring

omit hβ in
private theorem sq_norm_indicator_eq_measure {I : Set ℝ} (hI : MeasurableSet I) :
    norm2 (D.fibre_interp_indicator_eq_box_add (I.indicator 1) (E none)) ^ 2 = D.m.real I := by
  have weight3 : isAdmissibleWeight p (I.indicator 1) := (isAdmissibleWeight.const 1).indicator3 hI
  rw [← inner_self, D.inner_eq_integral_mul weight3 weight3 (hE.one2 none), ← integral_indicator_one hI]
  congr 1
  ext μ
  by_cases hμ : μ ∈ I <;> simp [hμ]

theorem weighted_tail_indicator (hp : 3 ≤ p) {I : Set ℝ} (hI : MeasurableSet I) :
    D.weightedTailSecondMoment β E a (I.indicator 1) = val ((D.weightedSupportSum β fun α => E (some α)).step a) * D.m.real I := by
  have := D.finite_weight_measure
  have weight3 : ∀ {I : Set ℝ}, MeasurableSet I → isAdmissibleWeight p (I.indicator 1) := (isAdmissibleWeight.const 1).indicator3
  have le : ∀ I, MeasurableSet I → D.weightedTailSecondMoment β E a (I.indicator 1) ≤ D.m.real I := fun I hI =>
    (Filtration2.tail_second_moment_le_norm_sq _ _ _).trans_eq (D.sq_norm_indicator_eq_measure hE hI)
  obtain ⟨ν, _, hν⟩ := exists_measure_of_dominated_additive D.m (fun I => D.weightedTailSecondMoment β E a (I.indicator 1))
    (fun _ _ => Filtration2.tail_second_moment_nonneg _ _ _) le fun I I' hI hI' hd => by
      rw [Set.indicator_union_of_disjoint hd, ← D.weighted_tail_add_of_disjoint hβ hE a (weight3 hI) (weight3 hI') fun μ => by
        rw [← Set.inter_indicator_mul, hd.inter_eq, Set.indicator_empty]]
      rfl
  have total := hν _ .univ
  rw [Set.indicator_univ, D.weighted_tail_one hβ hE] at total
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, val ((D.weightedSupportSum β fun α => E (some α)).step a) = s := ⟨⟨_, CompleteValuedLattice.val_nonneg _⟩, rfl⟩
  rw [hs] at total ⊢
  rw [← hν I hI]
  rcases eq_or_ne s 0 with rfl | h0
  · exact le_antisymm ((measureReal_mono I.subset_univ).trans_eq (by simpa using total))
      (by simp)
  have supp : ν (Set.Ico 1 (p : ℝ))ᶜ = 0 := (measureReal_eq_zero_iff).1 (le_antisymm (by
    rw [hν _ measurableSet_Ico.compl]
    exact (le _ measurableSet_Ico.compl).trans_eq ((measureReal_eq_zero_iff).2 D.measure_compl_support_eq_zero)) measureReal_nonneg)
  have inv : ν.map (fractionalScale p √2) = ν := Measure.ext fun I hI => (measureReal_eq_measureReal_iff).1 (by
    rw [map_measureReal_apply (measurable_normalized_scaling _) hI, hν _ (measurable_normalized_scaling _ hI), hν _ hI,
      ← D.weighted_tail_lift_sqrt_two hβ hE a (weight3 hI)]
    rfl)
  have eq := measure_eq_of_scaling_invariant hp (s⁻¹ • ν) (by rw [Measure.smul_apply, supp, _root_.smul_zero])
    (by rw [measureReal_nnreal_smul_apply, total, NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 h0)])
    (by rw [Measure.map_smul _ (measurable_normalized_scaling _).aemeasurable, inv])
  rw [D.measure_eq_canonical hp, ← eq, measureReal_nnreal_smul_apply, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

private theorem weighted_tail_simple_func (hp : 3 ≤ p) (f : SimpleFunc ℝ ℝ≥0) :
    D.weightedTailSecondMoment β E a f = val ((D.weightedSupportSum β fun α => E (some α)).step a) * norm2 (D.fibre_interp_indicator_eq_box_add f (E none)) ^ 2 := by
  induction f using SimpleFunc.induction with
  | @const c I hI =>
    have e : ⇑(SimpleFunc.piecewise I hI (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) = c • I.indicator 1 := by
      ext μ
      by_cases hμ : μ ∈ I <;> simp [hμ]
    have weight3 : isAdmissibleWeight p (I.indicator 1) := (isAdmissibleWeight.const 1).indicator3 hI
    rw [e, D.weighted_tail_smul hβ hE a weight3, D.smul weight3 (hE.one2 none), normOf_smul, mul_pow, D.sq_norm_indicator_eq_measure hE hI,
      D.weighted_tail_indicator hβ hE a hp hI]
    ring
  | @add f g hd hf hg =>
    have pf : isAdmissibleWeight p f := simple_func_is_profile f
    have hGProperty : isAdmissibleWeight p g := simple_func_is_profile g
    have zero : ∀ μ, f μ * g μ = 0 := fun μ => by
      by_contra h
      exact Set.disjoint_left.1 hd (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)
    rw [SimpleFunc.coe_add, D.weighted_tail_add_of_disjoint hβ hE a pf hGProperty zero, hf, hg, D.add pf hGProperty (hE.one2 none), normOf_box_sq,
      D.inner_eq_integral_mul pf hGProperty (hE.one2 none)]
    simp only [← NNReal.coe_mul, zero, NNReal.coe_zero, integral_zero]
    ring

theorem weighted_tail_eq_val_mul_sq_norm (hp : 3 ≤ p) (hγ : isAdmissibleWeight p γ) :
    D.weightedTailSecondMoment β E a γ = val ((D.weightedSupportSum β fun α => E (some α)).step a) * norm2 (D.fibre_interp_indicator_eq_box_add γ (E none)) ^ 2 := by
  have := D.finite_weight_measure
  obtain ⟨f, hf⟩ := hγ.exists_simple_mean_square_approx D.measure_compl_support_eq_zero
  have hSupportDistTendsto : Tendsto (fun n => dist (D.fibre_interp_indicator_eq_box_add (f n) (E none)) (D.fibre_interp_indicator_eq_box_add γ (E none))) atTop (𝓝 0) := by
    simpa only [← D.dist_sq_eq_integral_shiftOverlap (simple_func_is_profile _) hγ (hE.one2 none), Real.sqrt_sq dist_nonneg, Real.sqrt_zero]
      using hf.sqrt
  have hTendstoSqrt : Tendsto (fun n => √(D.weightedTailSecondMoment β E a (f n))) atTop (𝓝 √(D.weightedTailSecondMoment β E a γ)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => D.abs_sqrt_weighted_tail_sub_le_dist hβ hE a (simple_func_is_profile _) hγ) hSupportDistTendsto)
  have hTendstoDistSq := ((((tendsto_iff_dist_tendsto_zero.2 hSupportDistTendsto).dist (tendsto_const_nhds (x := 0))).pow 2).const_mul
    (val ((D.weightedSupportSum β fun α => E (some α)).step a))).sqrt
  simp only [D.weighted_tail_simple_func hβ hE a hp] at hTendstoSqrt
  exact (Real.sqrt_inj (Filtration2.tail_second_moment_nonneg _ _ _) (mul_nonneg (CompleteValuedLattice.val_nonneg _) (sq_nonneg _))).1
    (tendsto_nhds_unique hTendstoSqrt hTendstoDistSq)
end WeightedSupportSystem

end AuxiliaryTheory.PrimeCoordinates
