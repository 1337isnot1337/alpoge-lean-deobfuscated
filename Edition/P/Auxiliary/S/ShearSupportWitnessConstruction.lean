/- Reading edition
Defines witnesses for shearing one integer process by multiples of another, constructs
them, and computes limits of averaged distances and norms over primes to compare sheared
and truncated combinations.
-/

module

public import P.Auxiliary.L.LevelWitnessModelInstancePart2
import P.Auxiliary.H.HeightModelWeightsAndGramDistances
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.I.IntegerShearFrameEstimates
import P.Auxiliary.P.PrimeFilterPairingLimit

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone ClassWordReduction
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
structure ShearSupportWitness {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerProcess) (α γ : σ)
    (w : σ × Fin R.n → ℝ≥0) (k : ℕ) (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjectiveVarieties2
  g_eq_one_of_zero : ∀ v, N v = 0 → g v = 1
  approx_update : ∀ v δ, R.ApproxEqualProcesses (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : IntegerSequence) • Z γ) δ)
  seq2 : ℕ → S.A.M.F
  rep : S.DegreeCompatible seq2 (S.truncate2 a (S.K Z w)).1
  ht : S.ht seq2 ≤ S.D (S.K Z w)
  E : ℕ → ArithmeticModel.IntegralSupportData S.A k
  mappedLift : ∀ i v, (E i).mappedLift v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • seq2 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  H_eq_map_weight : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem exists_elementary_shear (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) :
    ∃ g : ProjectiveVarieties2, (u = 0 → g = 1) ∧
      ∀ δ, R.ApproxEqualProcesses (g • Z δ) (Function.update Z α (Z α + (fun _ => u : IntegerSequence) • Z γ) δ) := by
  have hb : ∃ C : ℝ, R.ImportedBelow (fun i ω => u * Z γ i ω) fun i => C * Real.exp (z α i) / R.J i := by
    refine ⟨|(u : ℝ)|, GrowthScale.IsInverseScaleError.mono' (hDataZ.coordinate2 γ).le_ack_five_factorial_add
      (.of_forall fun _ => measureReal_nonneg) ?_⟩
    filter_upwards [hz, R.hU (R.hIndexJ.eventually_gt_atTop 0)] with i hi hIndexJ
    refine measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Int.cast_mul, abs_mul] at hω
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hω) (abs_nonneg (u : ℝ))
    rw [le_div_iff₀ hIndexJ, mul_assoc]
    gcongr
    rwa [← Real.exp_log hIndexJ, ← Real.exp_add, Real.exp_le_exp]
  obtain ⟨hLeft, hEvent3⟩ := GrowthScale.box_update_add_small_shift hDataZ α (fun _ x => u * x γ)
    (fun _ x y h => congrArg (u * ·) (h γ hNonzero.symm)) hb
  obtain ⟨g, hg⟩ := GrowthScale.exists_renaming_of_close_laws hDataZ.1 hLeft.1 hEvent3
  refine ⟨if u = 0 then 1 else g, fun h => if_pos h, fun δ => ?_⟩
  split_ifs with h
  · subst h
    convert GrowthScale.ApproxEqualProcesses.refl2 (Z δ) using 2 <;> funext i ω <;> by_cases hδ : δ = α <;> simp [hδ]
  · exact hg δ
theorem exists_shearSupportWitness (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w)
    (hN : Function.Injective N) (a) : Nonempty (S.ShearSupportWitness Z α γ w k N a) := by
  choose g g_eq_one_of_zero approx_update using fun v => exists_elementary_shear hDataZ hNonzero hz (N v)
  let H := Finset.univ.sup fun v => matrixHeight (branchSpace (N v))
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D (S.K Z w)
  obtain ⟨seq2, hRepSecond, le, -, hRepTail⟩ := rep.truncate2 a
  exact ⟨{ g, g_eq_one_of_zero, approx_update, seq2, rep := hRepSecond, ht := le.trans_eq least
           E := fun i =>
             { g := fun v => intMatrixCast ℚ (branchSpace (N v))
               det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
               pairwise_first_rows_independent := fun v v' hNe e => hNe (hN (by simp [intMatrixCast] at e; exact_mod_cast e.symm))
               z := fun v => g v i • seq2 i
               R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
               int := fun v => FiltrationApproximation.isIntegerStep_modularAction (hRepTail i) _
               mappedLift := fun v => branchSpace (N v)
               cast := fun _ => rfl
               one := fun _ => by simp [Matrix.det_fin_two]
               fin := fun v => (hRepSecond.1.fin i).modularAction _
               H
               bound := fun v => Finset.le_sup (f := fun v => matrixHeight (branchSpace (N v)))
                 (Finset.mem_univ v) }
           mappedLift := fun _ _ => rfl, z := fun _ _ => rfl, range := fun _ _ => rfl
           H, H_eq_map_weight := fun _ => rfl }⟩
namespace ShearSupportWitness
variable {S} (F : S.ShearSupportWitness Z α γ w k N a)

private theorem rep_orbit (v : Fin k) :
    S.DegreeCompatible (fun i => (F.E i).z v) (F.g v • S.truncate2 a (S.K Z w)).1 := by
  have e : (fun i => (F.E i).z v) = fun i => F.g v i • F.seq2 i := funext fun i => F.z i v
  rw [e]
  exact (F.rep.modularAction (F.g v)).1
private theorem to_classWord : AdmissibleFamily S F.E N F.H (k * (2 * a + 1)) where
  mappedLift := F.mappedLift
  adm v := (F.rep_orbit v).1
  range := by
    filter_upwards [ClassWordReduction.eventually_ceil_mul_lambda_le S (2 * a)] with i hi
    simp only [LocalModels.Data2.degree2, F.range, Fin.sum_const, smul_eq_mul]
    push_cast at hi ⊢
    nlinarith [hi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  H_eq_map_weight := F.H_eq_map_weight
private theorem models_orbit (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) {E} (hE : R.PrimePowerApproximation Z E) (v : Fin k) :
    S.IntegralChangeOfBasis (F.g v • S.K Z w) (integerShearFrame S E α γ w (N v)) := by
  rw [S.smul_combination Z (F.g v) w fun δ => ⟨_, hDataZ.coordinate2 δ⟩]
  exact S.combination_integralChange (fun δ => ⟨_, (hDataZ.smul (F.g v)).coordinate2 δ⟩)
    ((rep_update_integer_shear hE hNonzero (N v)).of_small_disagreement fun δ => (F.approx_update v δ).symm) w
private theorem tendsto_sum_div_lam {f : Fin k → ℕ × Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ v, Tendsto (fun p => f v p / S.lam p.1) R.indexedPrimeFilter (𝓝 c)) :
    Tendsto (fun p => (∑ v, f v p) / S.lam p.1) R.indexedPrimeFilter (𝓝 (k * c)) := by
  simpa only [Finset.sum_div, Fin.sum_const, nsmul_eq_mul] using
    tendsto_finset_sum Finset.univ fun v _ => h v
private theorem tendsto_sum_dist_reduce (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) {E} (hE : R.PrimePowerApproximation Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.restrictValue p.2 ((F.E p.1).z v)) (integerShearFrame S E α γ w (N v) p)) /
      S.lam p.1) R.indexedPrimeFilter (𝓝 (k * dist (S.K Z w) (S.truncate2 a (S.K Z w)))) := by
  refine tendsto_sum_div_lam fun v => ?_
  rw [dist_comm, ← HeightModel.dist_action_action S.exists_geometric_base_change (F.g v)]
  exact (S.reduction_rep_of_representative (F.rep_orbit v)).tendsto_dist_ultraproduct (F.models_orbit hDataZ hNonzero hE v)
private theorem tendsto_sum_norm_reduce : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, MetricCone.norm2 (S.A.restrictValue p.2 ((F.E p.1).z v))) / S.lam p.1) R.indexedPrimeFilter
      (𝓝 (k * norm2 (S.truncate2 a (S.K Z w)))) := by
  refine tendsto_sum_div_lam fun v => ?_
  have e := HeightModel.dist_action_action S.exists_geometric_base_change (F.g v) (S.truncate2 a (S.K Z w)) 0
  rw [HeightModel.action_zero] at e
  simpa only [e] using (S.reduction_rep_of_representative (F.rep_orbit v)).tendsto_scaled_norm
end ShearSupportWitness

theorem coprime_combination_bound (hn : 0 < R.n) (F : S.ShearSupportWitness Z α γ w k N a)
    (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : IntegerSequence) (h₁ : R.ExpBounded s₁)
    (h₂ : R.ExpBounded s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ levelProfile, R.BoxLaw (s₂ • Z α + s₁ • Z γ) levelProfile) :
    let z₀ := S.K Z w
    let hTLeL := dist z₀ (S.truncate2 a z₀)
    let m := mass2 R.n S.κ (fun j => w (α, j)) - mass2 R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.DegreeCompatible y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).eval2 (intPairToRat (s₁ i, s₂ i)) ∧
        LocalModels.IsIntegerStep (y i) (F.E i).degree2) ∧
      k * norm2 z₀ ^ 2 - m - k * hTLeL * norm2 z₀ ≤ norm2 x * norm2 z₀ ∧ norm2 x ≤ k * norm2 z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤
        hTLeL + √(2 * m / k) := by
  intro z₀ hTLeL m
  have unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 := hs.mono fun _ hi => hi.1
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness hDataZ.1 hDataZ.prime_power_equidistribution
  have hUnit := hE.shearMatrix hNonzero (χ := s₁) h₂ unit
  have sizes : ∀ δ, ∃ sz2, R.BoxLaw (Function.update Z α (s₂ • Z α + s₁ • Z γ) δ) sz2 :=
    fun δ => by by_cases hδ : δ = α <;> simp [hδ, hL, Exists.intro _ (hDataZ.coordinate2 δ)]
  have hzs := S.combination_integralChange sizes hUnit w
  have hNormEq : norm2 (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = norm2 z₀ := by
    refine tendsto_nhds_unique hzs.tendsto_scaled_norm
      ((S.combination_integralChange (fun δ => ⟨_, hDataZ.coordinate2 δ⟩) hE w).tendsto_scaled_norm.congr' ?_)
    filter_upwards [S.scheme_tensor_admissible, hE.1, hUnit.1] with p zeta exists_uniform_multiplier_of_lifts point
    rw [frame_norm_eq_of_nondegenerate zeta exists_uniform_multiplier_of_lifts point w]
  obtain ⟨x, y, rep, hEvent3⟩ := F.to_classWord.exists_point_of_approx h₁ h₂ hs
  have red := F.to_classWord.reduce2 hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep
    (hEvent3.mono fun _ hi => hi.1)
  have hRed := ClassWordReduction.exists_extension_preserving_asymp hk red hzs ((eventually_eval_dist_and_norm_le S hN _ _ s₁ s₂).mono fun _ hp => hp.1)
    (F.tendsto_sum_dist_reduce hDataZ hNonzero hE)
    (((tendsto_mass S _).sub (tendsto_mass S _)).congr fun p => (sub_div _ _ _).symm)
    (eventually_shear_eval_norm_le S w hE hNonzero hN h₂ unit) (eventually_shear_eval_gram_lower S w hn hE hNonzero hN hw h₂ unit)
  rw [hNormEq] at hRed
  refine ⟨x, y, rep, hEvent3, hRed.1.trans ((le_abs_self _).trans
    ((GramCone.abs_inner_le_norm_mul_norm x _).trans_eq (by rw [hNormEq]))), ?_, hRed.2⟩
  refine (le_of_tendsto_of_tendsto red.tendsto_scaled_norm F.tendsto_sum_norm_reduce
    ((eventually_eval_dist_and_norm_le S hN _ 0 s₁ s₂).mono fun p hp =>
      div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (S.norm_truncate_le a _) (Nat.cast_nonneg k))
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
