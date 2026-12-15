/- Reading edition
Defines shift matrices and place denominators, proves coprimality and depth limits, and
combines eventual fiber inequalities into limiting height comparisons along ultrafilters
at finite and infinite places.
-/

module
public import P.Auxiliary.S.ShearSupportWitnessConstruction
public import P.Auxiliary.U.UniformShearSupportHeightBounds
import P.Auxiliary.S.ScaleGrowthAlongUltrafilter

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoundedRoots
variable {R : GrowthScale} {S : FinitePlace2 R}

def threeBranchMatrices (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem eventually_injective_int_cast (k : ℕ) : Function.Injective (threeBranchMatrices k) := fun v w h => by
  simp only [threeBranchMatrices, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def den : Place2 → IntegerSequence
  | .fin _ => 1
  | .inf u => constantLift u
theorem sum_term_eq_triple_form (𝔭 : Place2) (X Y : IntegerProcess) : 𝔭.tripleForm X Y = den 𝔭 • X + 𝔭.convolveMatrix • Y := by
  cases 𝔭 <;> simp [Place2.tripleForm, Place2.convolveMatrix, den]
theorem numerator_denominator_bounds {𝔭 : Place2} (h : 𝔭.withinBounds R) : R.ExpBounded 𝔭.convolveMatrix ∧ R.ExpBounded (den 𝔭) := by
  cases 𝔭 with
  | fin u => exact ⟨h.2.1, GrowthScale.exponential_bound_const 1⟩
  | inf u => exact ⟨GrowthScale.exponential_bound_const 1, h.2.1⟩
theorem eventually_coprime_avoid_nodes {𝔭 : Place2} (h : 𝔭.withinBounds R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.convolveMatrix i) (den 𝔭 i) ∧ ∀ v, 𝔭.convolveMatrix i ≠ threeBranchMatrices k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v hWitness => ?_⟩
    simp only [Place2.convolveMatrix, den, threeBranchMatrices, constantLift, Place2.u, Pi.one_apply, mul_one] at hWitness hi
    omega
  | inf u =>
    refine ⟨?_, isCoprime_one_left, fun v hWitness => ?_⟩
    · simp only [den, constantLift, Place2.u] at hi ⊢
      omega
    · simp only [Place2.convolveMatrix, den, threeBranchMatrices, constantLift, Place2.u, Pi.one_apply] at hWitness hi
      nlinarith

theorem tendsto_log_div_J {𝔭 : Place2} (h : 𝔭.withinBounds R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.tendsto_log_div

theorem height_inequality_of_normalized_limits {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.DegreeCompatible y x.1) (hz : S.DegreeCompatible z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * MetricCone.norm2 (y i).center2 ^ 2 -
      k * (L i * MetricCone.norm2 (z i).center2 * MetricCone.norm2 (y i).center2) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * norm2 x ^ 2 - k * (l * norm2 c * norm2 x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (FinitePlace2.DegreeCompatible.tendsto_scaled_norm hy).2.1
  have nz := (FinitePlace2.DegreeCompatible.tendsto_scaled_norm hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add (FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg hy.1).1).sub
    ((FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, eventually_lam_pos S, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hl hj
  have hs : 0 < (S.lam i : ℝ) ^ 2 * R.J i := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hs.le)
  field_simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ShearSupportWitness Z α γ w (k + 1) (threeBranchMatrices k) a)

abbrev pieceRange (S : FinitePlace2 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

private theorem norm_centered_rename {A : ArithmeticModel} (g : finiteRenamingGroup) (y : A.M.F) :
    MetricCone.norm2 (A.toEquivariantModel.modularAction g y).center2 = MetricCone.norm2 y.center2 := by
  have e : ∀ z, MetricCone.norm2 (A.toEquivariantModel.modularAction g z) = MetricCone.norm2 z := fun z => by
    rw [MetricCone.norm2, MetricCone.norm2]
    conv_lhs => rw [← A.toEquivariantModel.actOn_zero g]
    exact (A.toEquivariantModel.isometry_actOn g).dist_eq _ _
  simp only [Filtration2.center2]
  rw [EquivariantModel.degree_actOn, ← EquivariantModel.actOn_shift, e]

theorem uniform_support_data (i : ℕ) : UniformShearSupport S.d (F.E i) (pieceRange S a i) (S.d.D (F.seq2 i)) (MetricCone.norm2 (F.seq2 i).center2) where
  mappedLift v := by simp [F.mappedLift, threeBranchMatrices]
  range := F.range i
  height v := by
    rw [F.z]
    exact S.d.D_modularAction _ (F.rep.1.fin i)
  norm v := by
    rw [F.z]
    exact norm_centered_rename _ _

theorem support_zero_eq_base (i : ℕ) : (F.E i).z 0 = F.seq2 i := by
  rw [F.z, F.g_eq_one_of_zero 0 (by simp [threeBranchMatrices])]
  exact one_smul _ _

theorem tendsto_normalized_error_zero : Tendsto (fun i => evaluationError S.c₀ (k + 1) (pieceRange S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.H_eq_map_weight]
  exact tendsto_evaluationError_div_lam_sq_J _ _ _ (eventually_ceil_mul_lambda_le S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem finite_evaluation_height_le_slope {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (hy : S.DegreeCompatible y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (u i, 1))) :
    (Place2.fin u).depth R * norm2 x ^ 2 - k * ((Place2.fin u).depth R * norm2 (S.truncate2 a (S.K Z w)) * norm2 x) + S.ht y -
      (k + 1) * S.ht F.seq2 ≤ (Place2.fin u).depth R * (S.stageFactor _).busemannSlope x ((S.stageFactor (.fin u)).ν (S.truncate2 a (S.K Z w))) := by
  have key := height_inequality_of_normalized_limits hy F.rep (tendsto_log_div_J hu).1 (S.tendsto_finitePair_limit (v := u) hu.2.1 hy F.rep) (tendsto_normalized_error_zero F) k (by
    filter_upwards [e, hu.1] with i fixedTerm hi
    simpa only [fixedTerm, support_zero_eq_base, Place2.u] using (uniform_support_data F i).fin S.hA.localEvaluation hi)
  have one : (Place2.fin fun _ => 1).depth R = 0 := GrowthScale.ultralimit_eq_of_tendsto (by simp [Place2.u])
  rwa [S.finitePair_mul_pow_eq u (fun _ => 1) u 1 x _ (fun i => by simp) hu one (by exact GrowthScale.exponential_bound_const 1)
    (.of_forall fun _ => one_ne_zero), Nat.cast_one, one_smul] at key

theorem infinite_evaluation_height_le_slope {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R) (hy : S.DegreeCompatible y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (1, u i)) ∧ LocalModels.IsIntegerStep (y i) (F.E i).degree2) :
    (Place2.inf u).depth R * norm2 x ^ 2 - k * ((Place2.inf u).depth R * norm2 (S.truncate2 a (S.K Z w)) * norm2 x) + S.ht y -
      (k + 1) * S.ht F.seq2 ≤ (Place2.inf u).depth R * (S.stageFactor _).busemannSlope x ((S.stageFactor (.inf u)).ν (S.truncate2 a (S.K Z w))) := by
  have hac : ∀ i, 0 < (fun _ => 1 : ℕ → ℕ) i ∧ (fun _ => 1 : ℕ → ℕ) i ≤ max (u i) 1 :=
    fun i => ⟨one_pos, le_max_right _ _⟩
  have hc : R.ExpBounded (constantLift fun i => max (u i) 1) := by
    refine hu.2.1.elim fun C hC => ⟨C, ?_⟩
    filter_upwards [hC, hu.1] with i hi h2
    simpa [constantLift, Place2.u, max_eq_left (show 1 ≤ u i by simp only [Place2.u] at h2; omega)] using hi
  have hMaxEq : ∀ᶠ i in (R.U : Filter ℕ), max (u i) 1 = u i :=
    hu.1.mono fun i hi => max_eq_left (by simp only [Place2.u] at hi; omega)
  have size := eventually_ceil_mul_lambda_le S (2 * a)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) ((k + 1) * pieceRange S a i) ∧ LocalModels.IsIntegerStep (F.seq2 i) (pieceRange S a i) ∧
      (((k + 1) * pieceRange S a i : ℕ) : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i ∧
      (pieceRange S a i : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i := by
    filter_upwards [e, size] with i fixedTerm hi
    have hR : (F.E i).degree2 = (k + 1) * pieceRange S a i := by
      simp only [LocalModels.Data2.degree2, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hz := (F.E i).int 0
    rw [support_zero_eq_base, F.range] at hz
    refine ⟨hR ▸ fixedTerm.2, hz, ?_, ?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg k))) (Nat.cast_nonneg _))
  have key := height_inequality_of_normalized_limits hy F.rep (tendsto_log_div_J hu).1 (S.tendsto_laurent_correction_limit hac hc hy F.rep hρ) (tendsto_normalized_error_zero F) k (by
    filter_upwards [e, hu.1, hMaxEq] with i fixedTerm hi hs
    simpa only [fixedTerm.1, hs, Nat.cast_one, div_one, support_zero_eq_base, Place2.u] using (uniform_support_data F i).inf2 S.hA.localEvaluation hi)
  have hξ : R.budget (fun i => Real.log ((max (u i) 1 : ℕ) / ((fun _ => 1 : ℕ → ℕ) i : ℕ))) =
      1 * (Place2.inf u).depth R := by
    rw [one_mul]
    refine GrowthScale.ultralimit_eq_of_tendsto ((tendsto_log_div_J hu).1.congr' (hMaxEq.mono fun i hi => ?_))
    simp [hi, Place2.u]
  rwa [S.laurent_limit_eq_depth_mul_pairing hac hc u 1 x _ hu hξ, one_smul] at key

theorem evaluation_height_le_slope {𝔭 : Place2} (h : 𝔭.withinBounds R) (hy : S.DegreeCompatible y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (𝔭.convolveMatrix i, den 𝔭 i)) ∧ LocalModels.IsIntegerStep (y i) (F.E i).degree2) :
    𝔭.depth R * norm2 x ^ 2 - k * (𝔭.depth R * norm2 (S.K Z w) * norm2 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν (S.truncate2 a (S.K Z w))) := by
  have base : 𝔭.depth R * norm2 x ^ 2 - k * (𝔭.depth R * norm2 (S.truncate2 a (S.K Z w)) * norm2 x) + S.ht y -
      (k + 1) * S.ht F.seq2 ≤ 𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν (S.truncate2 a (S.K Z w))) := by
    cases 𝔭 with
    | fin u => exact finite_evaluation_height_le_slope F h hy (e.mono fun i hi => by simpa [Place2.convolveMatrix, den] using hi.1)
    | inf u => exact infinite_evaluation_height_le_slope F h hy (e.mono fun i hi => by simpa [Place2.convolveMatrix, den] using hi)
  have d0 := (tendsto_log_div_J h).2
  have n0 : 0 ≤ norm2 x := dist_nonneg
  have hc : k * (𝔭.depth R * norm2 (S.truncate2 a (S.K Z w)) * norm2 x) ≤ k * (𝔭.depth R * norm2 (S.K Z w) * norm2 x) := by
    gcongr
    exact S.norm_truncate_le a _
  have hz : (k + 1) * S.ht F.seq2 ≤ (k + 1) * S.D (S.K Z w) := by
    gcongr
    exact F.ht
  linarith [S.D_le_ht hy]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoundedRoots
