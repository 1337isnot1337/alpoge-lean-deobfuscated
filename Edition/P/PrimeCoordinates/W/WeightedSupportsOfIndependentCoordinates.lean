/- Reading edition
Establishes equivariance and orthogonality for weighted supports of jointly uniform
coordinates, constructs simultaneous flat representations, and proves tail moment
additivity and moment integrability.
-/

module

public import P.PrimeCoordinates.S.SimpleApproximationOfBoundedProfiles
public import P.Filtrations.F.FlatSetRepresentationsAndTailMoments
public import P.Auxiliary.M.MomentTransferAndEvenMomentBounds
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Uniform2
variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → Γ}

theorem Uniform2.one2 (hE : Uniform2 fun ω α => E α ω) (α : σ) : Uniform2 (E α) := (nondegenerate_family_iff.1 hE).1 α

theorem Uniform2.reindex3 [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : Uniform2 fun ω α => E α ω) {i : τ → σ}
    (hi : Function.Injective i) : Uniform2 fun ω t => E (i t) ω :=
  hE.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun t => Pi.evalAddMonoidHom (fun _ => Γ) (i t)) (hi.surjective_comp_right))

theorem Uniform2.indep_of_avoiding_coordinate (hE : Uniform2 fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  have split : Uniform2 (pair2 (E a) fun ω (j : {j // j ≠ a}) => E j ω) := hE.comp (uniform_fibers_equiv (Equiv.funSplitAt a Γ))
  (nondegenerate_pair_iff.1 split).2.2.mono (fun _ _ e => e) fun _ _ e => funext fun t => congrFun e ⟨i t, hi t⟩

theorem exists_nondegenerate_family (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → SampleDomain → ZMod p, Uniform2 fun ω α => E α ω :=
  ⟨_, nondegenerate_coord_family (Fact.out : p.Prime).two_le ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem Uniform2.exists_renaming_of_fiberCount_eq {E' : σ → SampleDomain → Γ} (hE : Uniform2 fun ω α => E α ω) (hRenamed : Uniform2 fun ω α => E' α ω) :
    ∃ g : RenamingGroup, ∀ α, PrimeCoordinates.rename2 g (E α) = E' α :=
  (conj' hE.1 hRenamed.1 fun c => (hE.2 c).trans (hRenamed.2 c).symm).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α
end Uniform2

theorem rep_finset_box_sum {L : Type} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Filtration2.Flat L ν}
    {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → Filtration2 L} (h : ∀ α, Φ.Rep (X α) (x α)) :
    Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (coneSum s x) := by
  simp only [← Finset.sum_map_toList, coneSum]
  induction s.toList with
  | nil => exact Φ.topPath
  | cons a l ih => exact Φ.add (h a) ih

section DimensionPreservingMaps
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ S : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit S) = FiniteRankModel.size2 S)

theorem map_filtration_box_sum {σ : Type} (s : Finset σ) (x : σ → M.F) :
    FiniteRankModel.mapFiltration φ hφ (coneSum s x) = coneSum s fun α => FiniteRankModel.mapFiltration φ hφ (x α) := by
  simp only [coneSum]
  induction s.toList with
  | nil => exact FiniteRankModel.isoTransfer_zero φ hφ
  | cons a l ih => exact (FiniteRankModel.isoTransfer_add φ hφ _ _).trans (congrArg _ ih)

theorem isoTransfer_preserves_total (x : M.F) : (FiniteRankModel.mapFiltration φ hφ x).extendedGroupLaw = x.extendedGroupLaw := Filtration2.distribution_map _ _ _ x

theorem tail_second_moment_map_filtration (x y : M.F) (a : ℝ) : Filtration2.tailSecondMoment (FiniteRankModel.mapFiltration φ hφ x) (FiniteRankModel.mapFiltration φ hφ y) a = Filtration2.tailSecondMoment x y a :=
  congrArg (fun m : Measure (ℝ × ℝ) => ∫ q in Set.univ ×ˢ Set.Ici a, q.1 ^ 2 ∂m)
    (Filtration2.joint_measure_map _ _ _ (fun A B => φ.app_inf A B) x y)

theorem map_compatible_opposite_pairs {J : Type} {x x' : J → M.F} (h : Filtration2.CompatibleOppositePairs x x') :
    Filtration2.CompatibleOppositePairs (fun j => FiniteRankModel.mapFiltration φ hφ (x j)) fun j => FiniteRankModel.mapFiltration φ hφ (x' j) :=
  ⟨fun j => (FiniteRankModel.isOpposite_mapFiltration_iff φ hφ).2 (h.of_equiv2 j), fun i j =>
    ⟨FiniteRankModel.mapFiltration_cancelsOnSteps_iff φ hφ (h.of_equiv2 i) (h.eval_pairing_cancels i j).1, FiniteRankModel.mapFiltration_cancelsOnSteps_iff φ hφ (h.of_equiv2 i) (h.eval_pairing_cancels i j).2⟩⟩
end DimensionPreservingMaps

section Model
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

theorem tail_second_moment_smul (g : RenamingGroup) (x y : W.M.F) (a : ℝ) : Filtration2.tailSecondMoment (g • x) (g • y) a = Filtration2.tailSecondMoment x y a :=
  tail_second_moment_map_filtration (W.act.hom g) (W.hActDim g Unit) x y a

theorem Invariant2.fixed_step_inf_sup_indicators {Z : SampleDomain → Γ} {y z : W.M.F} (hy : Invariant2 Z y) (hz : Invariant2 Z z) (a b : ℝ) :
    Invariant2 Z (Filtration2.indicator2 (y.step a ⊓ z.step b) : W.M.F) ∧ Invariant2 Z (Filtration2.indicator2 (y.step a ⊔ z.step b) : W.M.F) := by
  have ind : ∀ (g : RenamingGroup) (S : W.M.Sub Unit), g • (Filtration2.indicator2 S : W.M.F) = Filtration2.indicator2 ((W.act.hom g).app Unit S) :=
    fun g S => Filtration2.map_indicator _ (W.hActDim g Unit) ((W.act.hom g).app Unit).map_top' S
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [ind, SubmoduleModel.Hom.app_inf, ← W.actOn_step, ← W.actOn_step, ← W.smul_eq_actOn, ← W.smul_eq_actOn, hy g hg, hz g hg]
  · rw [ind, SubmoduleModel.Hom.app_sup, ← W.actOn_step, ← W.actOn_step, ← W.smul_eq_actOn, ← W.smul_eq_actOn, hy g hg, hz g hg]

theorem val_partition_inf_of_indep [W.IsDense] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : Indep E Z) {y : W.M.F} (hy : Invariant2 Z y) (a b : ℝ) :
    val ((partitionValue W E).step a ⊓ y.step b) = val ((partitionValue W E).step a) * val (y.step b) := by
  obtain ⟨B, hB, hB'⟩ := h.exists_representative_of_blocks
  have on : CoordIndex.On2 (Setoid.ker (rename2 B.g⁻¹ E)) B.I := fun ω ω' e =>
    hB (x := B.g.1 ω) (y := B.g.1 ω') (by
      change agreeOn B.I (B.g.1.symm (B.g.1 ω)) (B.g.1.symm (B.g.1 ω'))
      simpa only [Equiv.symm_apply_apply] using e)
  have := indicator2 (U := (B.g⁻¹ • partitionValue W E).step a)
    ⟨_, a, partitionPath_isAdapted (h.1.rename2 _), PartitionPath.supported_F on, by rw [smul_partitionElement _ h.1]; rfl⟩ (hy.agreeOff hB' b)
  rw [SubmoduleModel.Sub.pow_unit, W.smul_eq_actOn, W.smul_eq_actOn, W.actOn_step, W.actOn_step, ← SubmoduleModel.Hom.app_inf, W.hActDim, W.hActDim,
    W.hActDim] at this
  rw [inf_comm, mul_comm]
  exact this
end Model

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)
namespace WeightedSupportSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod p} {e : SampleDomain → ZMod p} {γ γ' : ℝ → ℝ≥0}

theorem finite_weight_measure : IsFiniteMeasure D.m := D.measure_finite_support_mass.1
theorem measure_compl_support_eq_zero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.measure_finite_support_mass.2.1

theorem weighted_support_congr_on_ico (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (he : Uniform2 e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) :
    D.fibre_interp_indicator_eq_box_add γ e = D.fibre_interp_indicator_eq_box_add γ' e :=
  D.congr hγ hγ' he (Filter.mem_of_superset (mem_ae_iff.2 D.measure_compl_support_eq_zero) h)

theorem weighted_support_comp_even_power (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.fibre_interp_indicator_eq_box_add (γ ∘ fractionalScale p √q) e = D.fibre_interp_indicator_eq_box_add γ e := by
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have root : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (pow_pos pos n).le]
  rw [root]
  exact D.weighted_support_congr_on_ico (hγ.fractionalScale (pow_pos pos n)) hγ he fun μ hμ => congrArg γ (normalized_scaling_prime_pow n hμ)

theorem dist_sq_eq_integral_shiftOverlap (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (he : Uniform2 e) :
    dist (D.fibre_interp_indicator_eq_box_add γ e) (D.fibre_interp_indicator_eq_box_add γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have := D.finite_weight_measure
  have h := hγ.profile_mem_lp_two D.measure_compl_support_eq_zero
  have h' := hγ'.profile_mem_lp_two D.measure_compl_support_eq_zero
  have i₀ : Integrable (fun μ => (γ μ * γ μ : ℝ)) D.m := h.integrable_mul h
  have i₀' : Integrable (fun μ => (γ' μ * γ' μ : ℝ)) D.m := h'.integrable_mul h'
  have i₁ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) D.m := i₀.add i₀'
  have i₂ : Integrable (fun μ => 2 * (γ μ * γ' μ : ℝ)) D.m := (h.integrable_mul h').const_mul 2
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, D.inner_eq_integral_mul hγ hγ he, D.inner_eq_integral_mul hγ' hγ' he, D.inner_eq_integral_mul hγ hγ' he,
    ← integral_add i₀ i₀', ← integral_const_mul, ← integral_sub i₁ i₂]
  congr 1
  ext μ
  ring

def weightedSupportSum (γ : σ → ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod p) : W.M.F := coneSum Finset.univ fun α => D.fibre_interp_indicator_eq_box_add (γ α) (E α)

omit [W.IsDense] in
theorem weighted_support_fixed_by_stabilizer (hγ : isAdmissibleWeight p γ) (hE : Uniform2 fun ω α => E α ω) (α : σ) :
    Invariant2 (fun ω α => E α ω) (D.fibre_interp_indicator_eq_box_add γ (E α)) :=
  ((D.eqv γ hγ).perm_apply_eq_of_fixes_torsion (hE.one2 α)).mono fun _ _ h => congrFun h α

omit [W.IsDense] in
theorem fixed_weighted_support_sum {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α)) (hE : Uniform2 fun ω α => E α ω) :
    Invariant2 (fun ω α => E α ω) (D.weightedSupportSum γ E) := (stabilizer_fixed_closed_subcone _).1.coneSum fun α _ => D.weighted_support_fixed_by_stabilizer (hγ α) hE α

omit [W.IsDense] in
theorem smul_weighted_support_sum (g : RenamingGroup) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α)) (hE : Uniform2 fun ω α => E α ω) :
    g • D.weightedSupportSum γ E = D.weightedSupportSum γ fun α => rename2 g (E α) := by
  simp only [weightedSupportSum, smul_finset_box_sum, fun α => D.eqv _ (hγ α) g _ (hE.one2 α)]

theorem gram_weighted_support_eq_zero (hγ : isAdmissibleWeight p γ) (hE : Uniform2 fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ} (hi : ∀ t, i t ≠ a)
    {y : W.M.F} (hy : Invariant2 (fun ω t => E (i t) ω) y) : pairing2 (D.fibre_interp_indicator_eq_box_add γ (E a)) y = 0 :=
  gram_eq_zero_of_indep (hE.indep_of_avoiding_coordinate hi) ((D.symmetric2 hγ).outputNode _ (hE.one2 a)) ((D.eqv γ hγ).perm_apply_eq_of_fixes_torsion (hE.one2 a)) hy

theorem exists_flat_coordinate_representation (hE : Uniform2 fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ) (γ : J → ℝ → ℝ≥0)
    (hγ : ∀ j, isAdmissibleWeight p (γ j)) : ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : Filtration2.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.fibre_interp_indicator_eq_box_add (γ j) (E (a j))) := by
  obtain ⟨E', hRenamed⟩ := exists_nondegenerate_family p (Σ _ : σ, Fin 1)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, hx⟩ := D.power2 (fun _ => 1) (fun _ => one_pos) hE hRenamed
  have all := map_compatible_opposite_pairs φ hφ comm
  have sub : Filtration2.CompatibleOppositePairs (fun j => FiniteRankModel.mapFiltration φ hφ (x (a j, ⟨γ j, hγ j⟩)))
      fun j => FiniteRankModel.mapFiltration φ hφ (x' (a j, ⟨γ j, hγ j⟩)) := ⟨fun _ => all.of_equiv2 _, fun _ _ => all.eval_pairing_cancels _ _⟩
  obtain ⟨ν, fin, Φ, rep⟩ := sub.exists_flat_coordinate_representation
  exact ⟨ν, fin, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ rep j⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Filtration2.Flat (W.M.Sub Unit) ν}

theorem integral_weighted_rep_mul_eq_zero (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) {y z : W.M.F}
    (compatibility_of_successive_data : Invariant2 Z y) (hFixedPair : Invariant2 Z z) (hGramYZero : pairing2 (D.fibre_interp_indicator_eq_box_add γ e) y = 0) (hGramZZero : pairing2 (D.fibre_interp_indicator_eq_box_add γ e) z = 0) {f g h : Ω → ℝ}
    (hRepWeightedSupport : Φ.Rep f (D.fibre_interp_indicator_eq_box_add γ e)) (ry : Φ.Rep g y) (hRepZ : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have pos : ∀ u : W.M.F, Invariant2 Z u → 0 ≤ pairing2 u (D.fibre_interp_indicator_eq_box_add γ e) := fun u hu =>
    (gram_nonneg_of_le_self (D.symmetric2 hγ) (D.le hγ hγ fun _ _ => le_rfl) he (hu.fixed_by_finite_coord_stabilizer hDataZ)).trans_eq (inner_comm _ _)
  have steps : ∀ u : W.M.F, Invariant2 Z u → pairing2 (D.fibre_interp_indicator_eq_box_add γ e) u = 0 → ∀ a, pairing2 (Filtration2.indicator2 (u.step a)) (D.fibre_interp_indicator_eq_box_add γ e) = 0 :=
    fun u hu h0 => Filtration2.gram_step_eq_zero_of_gram_eq_zero ((D.symmetric2 hγ).outputNode e he).mean2
      (fun a => by simpa using pos _ (hu.fixed_step_inf_sup_indicators hu a a).1) ((inner_comm _ _).trans h0)
  exact Filtration2.Flat.integral_weighted_rep_mul_eq_zero hRepWeightedSupport ry hRepZ (fun a b => pos _ (compatibility_of_successive_data.fixed_step_inf_sup_indicators hFixedPair a b).1)
    (fun a b => pos _ (compatibility_of_successive_data.fixed_step_inf_sup_indicators hFixedPair a b).2) (steps y compatibility_of_successive_data hGramYZero) (steps z hFixedPair hGramZZero) hF int

theorem tail_second_moment_weighted_box (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) {y z : W.M.F}
    (compatibility_of_successive_data : Invariant2 Z y) (hFixedPair : Invariant2 Z z) (hGramYZero : pairing2 (D.fibre_interp_indicator_eq_box_add γ e) y = 0) (hGramZZero : pairing2 (D.fibre_interp_indicator_eq_box_add γ e) z = 0) {f g h : Ω → ℝ}
    (hRepWeightedSupport : Φ.Rep f (D.fibre_interp_indicator_eq_box_add γ e)) (ry : Φ.Rep g y) (hRepZ : Φ.Rep h z) (a : ℝ) :
    Filtration2.tailSecondMoment (D.fibre_interp_indicator_eq_box_add γ e ⊞₂ y) z a = Filtration2.tailSecondMoment (D.fibre_interp_indicator_eq_box_add γ e) z a + Filtration2.tailSecondMoment y z a := by
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurable_coe_real hRepZ measurableSet_Ici
  have cut : ∀ ω, f ω * (Set.univ ×ˢ Set.Ici a).indicator Prod.fst (g ω, h ω) =
      (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) ω := fun ω => by
    by_cases hω : a ≤ h ω <;> simp [hω]
  have := D.integral_weighted_rep_mul_eq_zero hγ he hDataZ compatibility_of_successive_data hFixedPair hGramYZero hGramZZero hRepWeightedSupport ry hRepZ
    (measurable_fst.indicator (MeasurableSet.univ.prod measurableSet_Ici (t := Set.Ici a)))
    (by simp only [cut]; exact ((Φ.memLp hRepWeightedSupport).integrable_mul (Φ.memLp ry)).indicator hA)
  simp only [cut] at this
  exact Filtration2.Flat.tail_second_moment_weighted_box hRepWeightedSupport ry hRepZ a ((integral_indicator hA).symm.trans this)

theorem integrable_weighted_support_abs_pow (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.fibre_interp_indicator_eq_box_add γ e).extendedGroupLaw := by
  obtain ⟨ϱ, hRho⟩ := hγ.exists_uniform_bound
  have hc : isAdmissibleWeight p ((fun _ => ϱ) - γ) := (isAdmissibleWeight.const ϱ).sub2 hγ.1
  have one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
  have total : D.fibre_interp_indicator_eq_box_add γ e ⊞₂ D.fibre_interp_indicator_eq_box_add ((fun _ => ϱ) - γ) e = ϱ • partitionValue W e := by
    rw [← D.add hγ hc he, ← D.one e he, ← D.smul one he]
    exact D.weighted_support_congr_on_ico (hγ.add hc) (one.smul ϱ) he fun μ hμ => by simp [add_tsub_cancel_of_le (hRho μ hμ)]
  have hProbabilityAll : ∀ x : W.M.F, IsProbabilityMeasure x.extendedGroupLaw := fun x =>
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Filtration2.distribution_univ x).trans W.mass)⟩
  have := hProbabilityAll (D.fibre_interp_indicator_eq_box_add γ e)
  have := hProbabilityAll (ϱ • partitionValue W e)
  have fix := (D.eqv γ hγ).perm_apply_eq_of_fixes_torsion he
  refine integrable_abs_pow_of_posPart_le (μ' := (ϱ • partitionValue W e).extendedGroupLaw) ((Filtration2.memLp_two_id2 _).integrable one_le_two)
    (fun s => ?_) ?_ (fun c => total ▸ Filtration2.integral_pos_part_le_box (fun a => ?_) c) n
  · rw [Filtration2.law_smul, partitionElement_law_gaussian he.1, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, ← mul_assoc] using ProbabilityTheory.integrable_exp_mul_gaussianReal (s * ϱ)
  · exact ((D.symmetric2 hγ).outputNode e he).mean2.trans ((polar_partitionElement he.1).smul ϱ).mean2.symm
  · rw [inner_comm]
    simpa using gram_nonneg_of_le_self (D.symmetric2 hc) (D.le hc hc fun _ _ => le_rfl) he ((fix.fixed_step_inf_sup_indicators fix a a).1.fixed_by_finite_coord_stabilizer he.1)

omit [IsFiniteMeasure ν] in
theorem weighted_support_rep_has_all_moments (hγ : isAdmissibleWeight p γ) (he : Uniform2 e) {f : Ω → ℝ} (hRepWeightedSupport : Φ.Rep f (D.fibre_interp_indicator_eq_box_add γ e)) : HasAllMoments ν f :=
  ⟨Φ.measurable_coe_real hRepWeightedSupport, fun n => (Filtration2.Flat.integrable_law_iff hRepWeightedSupport (by fun_prop)).1 (D.integrable_weighted_support_abs_pow hγ he n)⟩
end WeightedSupportSystem

end AuxiliaryTheory.PrimeCoordinates
