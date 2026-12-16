/- Reading edition
Studies weighted support elements attached to admissible weights and uniform variables,
showing invariance, fixedness, distance formulas, orthogonality of indicator steps, and
vanishing of tail second-moment interactions under zero pairing.
-/

module

public import P.PrimeCoordinates.S.ScalingInvarianceOfAdmissibleWeightsPart2
public import P.Filtrations.F.FlatRepresentationGramIdentities
public import P.Auxiliary.M.MomentIntegrabilityAndEvenMomentBounds
import P.Auxiliary.D.DimensionPreservingHomTransfer
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

section Uniform2

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → Γ}

theorem Uniform2.one2 (hE : Uniform2 fun ω α => E α ω) (α : σ) : Uniform2 (E α) := (nondegenerate_family_iff.mp hE).1 α

theorem Uniform2.reindex3 [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : Uniform2 fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : Uniform2 fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact Uniform2.comp hE (uniform_fibers_surjective_add_hom f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem Uniform2.indep_of_avoiding_coordinate (hE : Uniform2 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (nondegenerate_pair_iff.mp (Locality.nondegenerate_comp_equiv hE (Equiv.funSplitAt a Γ) :
      Uniform2 (pair2 (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem exists_nondegenerate_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → SampleDomain → ZMod p, Uniform2 fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, nondegenerate_coord_family (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem Uniform2.exists_renaming_of_fiberCount_eq {E' : σ → SampleDomain → Γ} (hE : Uniform2 fun ω α => E α ω)
    (hRenamed : Uniform2 fun ω α => E' α ω) : ∃ g : RenamingGroup, ∀ α, PrimeCoordinates.rename2 g (E α) = E' α :=
  (conj' hE.1 hRenamed.1 (Locality.same_law_of_nondegenerate hE hRenamed)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end Uniform2

theorem rep_finset_box_sum {L : Type} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : Filtration2.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → Filtration2 L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (coneSum s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => MetricCone.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using Filtration2.Flat.topPath Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [coneSum, Finset.sum_toList] using key s.toList

section DimensionPreserving

variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ S : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit S) = FiniteRankModel.size2 S)

theorem map_filtration_box_sum {σ : Type} (s : Finset σ) (x : σ → M.F) :
    FiniteRankModel.mapFiltration φ hφ (coneSum s x) = coneSum s fun α => FiniteRankModel.mapFiltration φ hφ (x α) := by
  unfold coneSum
  induction s.toList with
  | nil => exact FiniteRankModel.isoTransfer_zero φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, FiniteRankModel.isoTransfer_add, ih]

theorem isoTransfer_preserves_total (x : M.F) : (FiniteRankModel.mapFiltration φ hφ x).extendedGroupLaw = x.extendedGroupLaw := FiniteRankModel.isoTransfer_preserves_total φ hφ x

theorem tail_second_moment_map_filtration (x y : M.F) (a : ℝ) :
    Filtration2.tailSecondMoment (FiniteRankModel.mapFiltration φ hφ x) (FiniteRankModel.mapFiltration φ hφ y) a = Filtration2.tailSecondMoment x y a := by
  unfold Filtration2.tailSecondMoment FiniteRankModel.mapFiltration
  rw [Filtration2.joint_measure_map _ _ _ φ.app_inf]

theorem map_compatible_opposite_pairs {J : Type} {x x' : J → M.F} (h : Filtration2.CompatibleOppositePairs x x') :
    Filtration2.CompatibleOppositePairs (fun j => FiniteRankModel.mapFiltration φ hφ (x j)) fun j => FiniteRankModel.mapFiltration φ hφ (x' j) :=
  ⟨fun j => FiniteRankModel.isoTransfer_equiv φ hφ (h.of_equiv2 j), fun i j =>
    ⟨FiniteRankModel.mapFiltration_cancelsOnSteps_iff φ hφ (h.of_equiv2 i) (h.eval_pairing_cancels i j).1,
      FiniteRankModel.mapFiltration_cancelsOnSteps_iff φ hφ (h.of_equiv2 i) (h.eval_pairing_cancels i j).2⟩⟩

end DimensionPreserving

section Model

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

theorem tail_second_moment_smul (g : RenamingGroup) (x y : W.M.F) (a : ℝ) :
    Filtration2.tailSecondMoment (g • x) (g • y) a = Filtration2.tailSecondMoment x y a :=
  tail_second_moment_map_filtration (W.act.hom g) (W.hActDim g Unit) x y a

theorem Invariant2.fixed_step_inf_sup_indicators {Z : SampleDomain → Γ} {y z : W.M.F} (hy : Invariant2 Z y) (hz : Invariant2 Z z) (a b : ℝ) :
    Invariant2 Z (Filtration2.indicator2 (y.step a ⊓ z.step b) : W.M.F) ∧
      Invariant2 Z (Filtration2.indicator2 (y.step a ⊔ z.step b) : W.M.F) := by
  have hStepDistLe : ∀ {x : W.M.F}, Invariant2 Z x → ∀ g : ↥RenamingGroup, rename2 g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← EquivariantModel.actOn_step, ← EquivariantModel.smul_eq_actOn, hx g hg]
  constructor <;> intro g hg <;>
  · rw [EquivariantModel.smul_eq_actOn]
    unfold EquivariantModel.modularAction FiniteRankModel.mapFiltration
    rw [Filtration2.map_indicator]
    simp only [OrderHom.coe_mk, SubmoduleModel.Hom.app_inf, SubmoduleModel.Hom.app_sup, hStepDistLe hy g hg, hStepDistLe hz g hg]

theorem val_partition_inf_of_indep [W.IsDense] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : Invariant2 Z y) (a b : ℝ) :
    val ((partitionValue W E).step a ⊓ y.step b) = val ((partitionValue W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.exists_representative_of_blocks h
  have hInvSmulY : StepsDisjointGenerated W B.I (B.g⁻¹ • y) := Invariant2.agreeOff hy hoff
  have hY : ConfigPartition.DependsOnlyOn (Setoid.ker (rename2 B.g⁻¹ E)) B.I := by
    unfold ConfigPartition.DependsOnlyOn
    rw [← ConfigPartition.move_le_move_iff (B.g : Equiv.Perm SampleDomain), ← ker_rename, Locality.rename_rename_inv]
    exact hon
  have hF : B.g⁻¹ • partitionValue W E = partitionValue W (rename2 B.g⁻¹ E) := smul_partitionElement B.g⁻¹ h.1
  have hStepDistLe : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (partitionValue W (rename2 B.g⁻¹ E)).step a ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F B.I :=
    ⟨PartitionPath.F (Setoid.ker (rename2 B.g⁻¹ E)), a, ⟨B.I, PartitionPath.supported_F hY⟩, PartitionPath.supported_F hY, rfl⟩
  have key := indicator2 hU (ι := Unit) (hInvSmulY b)
  rw [SubmoduleModel.Sub.pow_unit] at key
  calc val ((partitionValue W E).step a ⊓ y.step b)
      = FiniteRankModel.size2 ((B.g⁻¹ • y).step b ⊓ (partitionValue W (rename2 B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← hStepDistLe, ← hStepDistLe, ← SubmoduleModel.Hom.app_inf, W.hActDim]
        rfl
    _ = val ((partitionValue W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← hStepDistLe, ← hStepDistLe, W.hActDim, W.hActDim]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)

namespace WeightedSupportSystem

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod p} {e : SampleDomain → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem finite_weight_measure : IsFiniteMeasure D.m := (WeightedSupportSystem.measure_finite_support_mass D).1

theorem measure_compl_support_eq_zero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (WeightedSupportSystem.measure_finite_support_mass D).2.1

theorem weighted_support_congr_on_ico (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (he : Uniform2 e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.digitPartition γ e = D.digitPartition γ' e := by
  refine WeightedSupportSystem.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (WeightedSupportSystem.measure_finite_support_mass D).2.1

theorem weighted_support_comp_even_power (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.digitPartition (γ ∘ liftArgumentPerm p √q) e = D.digitPartition γ e := by
  have hSqrtQEqPow : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [hSqrtQEqPow]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.weighted_support_congr_on_ico (isAdmissibleWeight.liftArgumentPerm hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, normalized_scaling_prime_pow n hμ]

theorem dist_sq_eq_integral_shiftOverlap (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (he : Uniform2 e) :
    dist (D.digitPartition γ e) (D.digitPartition γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := WeightedSupportSystem.measure_finite_support_mass D
  have : IsFiniteMeasure D.m := hm.1
  have hGammaSqIntegrable := LogCircle.integrable_mul_comp hm.2.1 hγ hγ
  have hGammaPrimeSqIntegrable := LogCircle.integrable_mul_comp hm.2.1 hγ' hγ'
  have hGammaProductIntegrable := LogCircle.integrable_mul_comp hm.2.1 hγ hγ'
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, ← MetricCone.inner_self, ← MetricCone.inner_self, WeightedSupportSystem.inner_eq_integral_mul D hγ hγ he,
    WeightedSupportSystem.inner_eq_integral_mul D hγ' hγ' he, WeightedSupportSystem.inner_eq_integral_mul D hγ hγ' he, ← integral_add hGammaSqIntegrable hGammaPrimeSqIntegrable,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact hGammaSqIntegrable.add hGammaPrimeSqIntegrable
  · exact hGammaProductIntegrable.const_mul 2

def weightedSum7 (γ : σ → ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod p) : W.M.F :=
  coneSum Finset.univ fun α => D.digitPartition (γ α) (E α)

omit [W.IsDense] in
theorem weighted_support_fixed_by_stabilizer (hγ : isAdmissibleWeight p γ) (hE : Uniform2 fun ω α => E α ω) (α : σ) :
    Invariant2 (fun ω α => E α ω) (D.digitPartition γ (E α)) :=
  Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv γ hγ) (Uniform2.one2 hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem fixed_weighted_support_sum {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α)) (hE : Uniform2 fun ω α => E α ω) :
    Invariant2 (fun ω α => E α ω) (D.weightedSum7 γ E) := fun g hg => by
  unfold WeightedSupportSystem.weightedSum7; rw [smul_finset_box_sum]
  exact congrArg _ (funext fun α => D.weighted_support_fixed_by_stabilizer (hγ α) hE α g hg)

omit [W.IsDense] in
theorem smul_weighted_support_sum (g : RenamingGroup) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α))
    (hE : Uniform2 fun ω α => E α ω) : g • D.weightedSum7 γ E = D.weightedSum7 γ fun α => rename2 g (E α) := by
  unfold WeightedSupportSystem.weightedSum7; rw [smul_finset_box_sum]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (Uniform2.one2 hE α))

theorem gram_weighted_support_eq_zero (hγ : isAdmissibleWeight p γ) (hE : Uniform2 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : Invariant2 (fun ω t => E (i t) ω) y) :
    pairing2 (D.digitPartition γ (E a)) y = 0 :=
  gram_eq_zero_of_indep (Uniform2.indep_of_avoiding_coordinate hE hi) ((WeightedSupportSystem.symmetric2 D hγ).outputNode _ (Uniform2.one2 hE a))
    (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv γ hγ) (Uniform2.one2 hE a)) hy

theorem exists_flat_coordinate_representation (hE : Uniform2 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, isAdmissibleWeight p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Filtration2.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.digitPartition (γ j) (E (a j))) := by
  obtain ⟨E', hRenamed⟩ := exists_nondegenerate_family p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    WeightedSupportSystem.power2 D (fun _ => 1) (fun _ => Nat.one_pos) hE hRenamed
  have hc' : Filtration2.CompatibleOppositePairs (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.of_equiv2 _, fun _ _ => hc.eval_pairing_cancels _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := Filtration2.CompatibleOppositePairs.exists_flat_coordinate_representation (map_compatible_opposite_pairs φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem gram_weightedSupport_fixed_nonneg {γ : ℝ → ℝ≥0} {e : SampleDomain → ZMod p} (hγ : isAdmissibleWeight p γ) (he : Uniform2 e)
    {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) {u : W.M.F} (hu : Invariant2 Z u) : 0 ≤ pairing2 (D.digitPartition γ e) u :=
  gram_nonneg_of_le_self (WeightedSupportSystem.symmetric2 D hγ) (WeightedSupportSystem.le D hγ hγ fun _ _ => le_rfl) he
    (Invariant2.fixed_by_finite_coord_stabilizer hu hDataZ)

omit [W.IsDense] in
private theorem fixed_boolIndicator_step {Δ : Type} {Z : SampleDomain → Δ} {y : W.M.F} (hy : Invariant2 Z y) (a : ℝ) :
    Invariant2 Z (Filtration2.indicator2 (y.step a) : W.M.F) := by
  simpa using (Invariant2.fixed_step_inf_sup_indicators hy hy a a).1

private theorem gram_step_indicator_eq_zero {γ : ℝ → ℝ≥0} {e : SampleDomain → ZMod p} (hγ : isAdmissibleWeight p γ)
    (he : Uniform2 e) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) {y : W.M.F} (hy : Invariant2 Z y)
    (h0 : pairing2 (D.digitPartition γ e) y = 0) (a : ℝ) : pairing2 (Filtration2.indicator2 (y.step a) : W.M.F) (D.digitPartition γ e) = 0 :=
  Filtration2.gram_step_eq_zero_of_gram_eq_zero (InFixedPolar.mean2 ((WeightedSupportSystem.symmetric2 D hγ).outputNode e he))
    (fun b => by rw [MetricCone.inner_comm]; exact gram_weightedSupport_fixed_nonneg D hγ he hDataZ (fixed_boolIndicator_step hy b))
    (by rw [MetricCone.inner_comm]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Filtration2.Flat (W.M.Sub Unit) ν}

theorem integral_mul_measurable_pair_eq_zero (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    {y z : W.M.F} (compatibility_of_successive_data : Invariant2 Z y) (hFixedPair : Invariant2 Z z) (hGramYZero2 : pairing2 (D.digitPartition γ e) y = 0)
    (error : pairing2 (D.digitPartition γ e) z = 0) {f g h : Ω → ℝ} (hRep4 : Φ.Rep f (D.digitPartition γ e)) (ry : Φ.Rep g y)
    (hControl5 : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := Invariant2.fixed_step_inf_sup_indicators compatibility_of_successive_data hFixedPair
  exact Filtration2.Flat.integral_mul_measurable_pair_eq_zero hRep4 ry hControl5
    (fun a b => by rw [MetricCone.inner_comm]; exact gram_weightedSupport_fixed_nonneg D hγ he hDataZ (hfix a b).1)
    (fun a b => by rw [MetricCone.inner_comm]; exact gram_weightedSupport_fixed_nonneg D hγ he hDataZ (hfix a b).2)
    (gram_step_indicator_eq_zero D hγ he hDataZ compatibility_of_successive_data hGramYZero2) (gram_step_indicator_eq_zero D hγ he hDataZ hFixedPair error) hF int

theorem tail_second_moment_weighted_support_add (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    {y z : W.M.F} (compatibility_of_successive_data : Invariant2 Z y) (hFixedPair : Invariant2 Z z) (hGramYZero2 : pairing2 (D.digitPartition γ e) y = 0)
    (error : pairing2 (D.digitPartition γ e) z = 0) {f g h : Ω → ℝ} (hRep4 : Φ.Rep f (D.digitPartition γ e)) (ry : Φ.Rep g y)
    (hControl5 : Φ.Rep h z) (a : ℝ) :
    Filtration2.tailSecondMoment (D.digitPartition γ e ⊞₂ y) z a = Filtration2.tailSecondMoment (D.digitPartition γ e) z a + Filtration2.tailSecondMoment y z a := by
  refine Filtration2.Flat.tail_second_moment_weighted_support_add hRep4 ry hControl5 a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurable_coe_real hControl5 measurableSet_Ici
  have hIndicatorMulEq : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, hIndicatorMulEq]
  exact D.integral_mul_measurable_pair_eq_zero hγ he hDataZ compatibility_of_successive_data hFixedPair hGramYZero2 error hRep4 ry hControl5
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (hIndicatorMulEq ▸ ((Φ.memLp hRep4).integrable_mul (Φ.memLp ry)).indicator hA)

theorem integrable_weighted_support_abs_pow (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.digitPartition γ e).extendedGroupLaw := by
  obtain ⟨ρ, hle⟩ := hγ.exists_uniform_bound
  have hγ' : isAdmissibleWeight p (fun μ => ρ - γ μ) := (isAdmissibleWeight.const ρ).sub2 hγ.1
  have hOneAdmissible : isAdmissibleWeight p (1 : ℝ → NNReal) := isAdmissibleWeight.const 1
  have hComplementBoxEqSmul : MetricCone.box (D.digitPartition γ e) (D.digitPartition (fun μ => ρ - γ μ) e) = ρ • partitionValue W e := by
    rw [← WeightedSupportSystem.add D hγ hγ' he,
      D.weighted_support_congr_on_ico (hγ.add hγ') (hOneAdmissible.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      WeightedSupportSystem.smul D hOneAdmissible he, D.one e he]
  have hfix : Invariant2 e (D.digitPartition γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have hWeightedSupportBox := Filtration2.integral_pos_part_le_box (x := D.digitPartition γ e) (y := D.digitPartition (fun μ => ρ - γ μ) e)
    (fun a => by rw [MetricCone.inner_comm]; exact gram_weightedSupport_fixed_nonneg D hγ' he he.1 (fixed_boolIndicator_step hfix a))
  rw [hComplementBoxEqSmul] at hWeightedSupportBox
  have hPartitionDistribution := partitionElement_law_gaussian (W := W) he.1
  have hMassOne : AuxiliaryTheory.mass2 (W.M.Sub Unit) = 1 := by rw [← Filtration2.distribution_univ (partitionValue W e), hPartitionDistribution]; simp
  have hProbabilityAll : ∀ x : W.M.F, IsProbabilityMeasure x.extendedGroupLaw := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [Filtration2.distribution_univ, hMassOne])
  have hPolarFirstMomentZero : ∀ x : W.M.F, InFixedPolar x → ∫ t, t ∂x.extendedGroupLaw = 0 := fun x hx => InFixedPolar.mean2 hx
  refine integrable_abs_pow_of_posPart_le (μ := (D.digitPartition γ e).extendedGroupLaw) (μ' := (ρ • partitionValue W e).extendedGroupLaw) ?_ ?_ ?_
    hWeightedSupportBox n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (Filtration2.integrable_fst _ _)
  · intro s
    rw [Filtration2.law_smul, hPartitionDistribution, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [hPolarFirstMomentZero _ ((WeightedSupportSystem.symmetric2 D hγ).outputNode e he), hPolarFirstMomentZero _ (InFixedPolar.smul (polar_partitionElement he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem weighted_support_rep_has_all_moments (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {f : Ω → ℝ} (hRep4 : Φ.Rep f (D.digitPartition γ e)) :
    HasAllMoments ν f :=
  ⟨Φ.measurable_coe_real hRep4, fun n => (Filtration2.Flat.integrable_law_iff hRep4 (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.integrable_weighted_support_abs_pow hγ he n)⟩

end WeightedSupportSystem

end AuxiliaryTheory.PrimeCoordinates
