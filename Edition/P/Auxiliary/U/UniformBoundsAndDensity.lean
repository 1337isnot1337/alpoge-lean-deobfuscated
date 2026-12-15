/- Reading edition
Collects monotonicity and invariance of integrality bounds and uniform boundedness, growth
of the scale sequence, and density arguments showing continuous maps agreeing on uniformly
bounded representatives agree everywhere.
-/

module
public import P.Auxiliary.H.HeightFunctionalBasicProperties
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

namespace LimitPoint
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem isIntegerStep_mono (h : LocalModels.IsIntegerStep y ρ) (hρ : ρ ≤ ρ') : LocalModels.IsIntegerStep y ρ' := by
  have hc : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  exact ⟨h.1, top_le_iff.1 (h.2.1.ge.trans (y.anti (by linarith))),
    le_bot_iff.1 ((y.anti (by linarith)).trans h.2.2.le)⟩

theorem isIntegerStep_modularAction {A : EquivariantModel K} {y : A.M.F} (h : LocalModels.IsIntegerStep y ρ) (g : finiteRenamingGroup) : LocalModels.IsIntegerStep (A.modularAction g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (SubmoduleModel.Hom.app_top _),
    (congrArg _ h.2.2).trans (SubmoduleModel.Hom.app_bot _)⟩

theorem uniformlyBounded_mono {A : ArithmeticModel} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.UniformlyBounded lam c y) (hc : c ≤ c') :
    A.UniformlyBounded lam c' y :=
  fun J => ⟨(h J).1, isIntegerStep_mono (h J).2 (Nat.mul_le_mul_right _ hc)⟩

theorem uniformlyBounded_modularAction {A : ArithmeticModel} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.UniformlyBounded lam c y) (g : ProjectiveVarieties2) :
    A.UniformlyBounded lam c fun i => A.toEquivariantModel.modularAction (g i) (y i) :=
  fun J => ⟨(h J).1.modularAction _, isIntegerStep_modularAction (h J).2 (g J)⟩
end LimitPoint

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem tendsto_lam_atTop : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_atTop.mono_left R.hU)

theorem eventually_one_le_lam : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_lam_atTop.eventually_ge_atTop 1

theorem eventually_lam_sq_le_J_rpow : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.eventualGrowthBound, (R.hIndexJ.mono_left R.hU).eventually_ge_atTop 1] with i hi hIndexJ
  refine ⟨?_, by
    simpa using Real.rpow_le_rpow_of_exponent_le hIndexJ (show (1 / 10 : ℝ) ≤ 1 by norm_num)⟩
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num

variable {S}
theorem DegreeCompatible.refine_uniformlyBounded {x : S.ambientCone} {y : ℕ → S.A.M.F} (h : S.DegreeCompatible y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.DegreeCompatible y' x ∧ (∀ i, LocalModels.IsIntegerStep (y' i) (ρ i)) ∧ S.A.UniformlyBounded S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have hRhoIsBigO : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine .of_bound (c : ℝ) ?_
    filter_upwards [S.eventually_lam_sq_le_J_rpow, S.eventually_one_le_lam] with i hi h1
    rw [Real.norm_natCast, Real.norm_eq_abs]
    calc (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
      _ ≤ c * (S.lam i : ℝ) ^ 2 := by gcongr; nlinarith
      _ ≤ c * |R.J i ^ (1 / 10 : ℝ)| := by gcongr; exact hi.1.trans (le_abs_self _)
  obtain ⟨y', adm, component2, hYBound⟩ :=
    S.exists_admissible_eventually_eq y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) hRhoIsBigO h.1.mean h.1.height
  refine ⟨y', h.of_uniform_approx adm ?_, component2,
    fun i => ⟨adm.fin i, LimitPoint.isIntegerStep_mono (component2 i) (hρ i)⟩, hYBound⟩
  exact tendsto_const_nhds.congr' (hYBound.mono fun i hi => by simp only [hi, dist_self, zero_div])

theorem exists_uniformlyBounded_rep_ht_eq_D {a : ℝ≥0} {x : S.X} (hx : x ∈ S.boundedStepPoints a) :
    ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x ∧ S.A.UniformlyBounded S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, rep, ht, component2⟩ := S.exists_integerStep_rep_ht_eq_D hx
  refine ⟨y, rep, ht, fun i => ⟨rep.1.fin i, LimitPoint.isIntegerStep_mono (component2 i) (Nat.ceil_le.2 ?_)⟩⟩
  exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil (a : ℝ)) (Nat.cast_nonneg (S.lam i))

theorem exists_common_bounded_reps {x z : S.X} (hx : x ∈ ⋃ a, S.boundedStepPoints a) (hz : z ∈ ⋃ a, S.boundedStepPoints a) :
    ∃ c y y', 1 ≤ c ∧ S.DegreeCompatible y x.1 ∧ S.DegreeCompatible y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.UniformlyBounded S.lam c y ∧ S.A.UniformlyBounded S.lam c y' := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, ry, hy, hyPolar⟩ := exists_uniformlyBounded_rep_ht_eq_D ha
  obtain ⟨y', hYPrimeAux2, hy', hRelation29⟩ := exists_uniformlyBounded_rep_ht_eq_D hb
  exact ⟨max 1 (max ⌈(a : ℝ)⌉₊ ⌈(b : ℝ)⌉₊), y, y', le_max_left _ _, ry, hYPrimeAux2, hy, hy',
    LimitPoint.uniformlyBounded_mono hyPolar (le_max_of_le_right (le_max_left _ _)),
    LimitPoint.uniformlyBounded_mono hRelation29 (le_max_of_le_right (le_max_right _ _))⟩

theorem mem_iUnion_bounded_of_rep {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.DegreeCompatible y x.1) (sl : S.A.UniformlyBounded S.lam c y) :
    x ∈ ⋃ a, S.boundedStepPoints a :=
  Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => by
    simpa only [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] using (sl i).2⟩

theorem eq_of_eq_on_bounded_reps {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.DegreeCompatible y x.1 → S.A.UniformlyBounded S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  have eq : Set.EqOn f g (⋃ a, S.boundedStepPoints a) := fun x hx => by
    obtain ⟨y, ry, -, hyPolar⟩ := exists_uniformlyBounded_rep_ht_eq_D (Set.mem_iUnion.1 hx).choose_spec
    exact h x _ y ry hyPolar
  exact congrFun (Continuous.ext_on S.dense_iUnion_bounded hf hg eq) x

theorem eq_of_eq_on_bounded_reps_prod {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.DegreeCompatible y x.1 → S.DegreeCompatible y' z.1 → S.A.UniformlyBounded S.lam c y →
      S.A.UniformlyBounded S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  have eq : Set.EqOn f g ((⋃ a, S.boundedStepPoints a) ×ˢ (⋃ a, S.boundedStepPoints a)) := fun p hp => by
    obtain ⟨c, y, y', -, ry, hYPrimeAux2, -, -, hyPolar, hRelation29⟩ := exists_common_bounded_reps hp.1 hp.2
    exact h p.1 p.2 c y y' ry hYPrimeAux2 hyPolar hRelation29
  exact congrFun (Continuous.ext_on (S.dense_iUnion_bounded.prod S.dense_iUnion_bounded) hf hg eq) (x, z)

theorem isometry_smul2 (g : ProjectiveVarieties2) : Isometry fun x : S.X => g • x := by
  refine Isometry.of_dist_eq fun x z => ?_
  show dist (S.renameCone g x.1) (S.renameCone g z.1) = dist x.1 z.1
  refine tendsto_nhds_unique (((S.rep_spec2 x).modularAction g).1.tendsto_dist_ultraproduct ((S.rep_spec2 z).modularAction g).1)
    (((S.rep_spec2 x).tendsto_dist_ultraproduct (S.rep_spec2 z)).congr fun i => ?_)
  exact congrArg (· / (S.lam i : ℝ)) ((S.A.toEquivariantModel.isometry_actOn (g i)).dist_eq _ _).symm

theorem CATZeroModel.BoxEstimates.continuous_map3 {v : S.CATZeroModel} (h : v.BoxEstimates) : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x z => by simpa using h.dist_le3 x z).continuous
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
