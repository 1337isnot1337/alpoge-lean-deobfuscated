/- Reading edition
Constructs admissible subspace sequences squeezed between filtration steps with controlled
adjusted degree, shows adjusted degree is nonpositive at top points, and produces flat
sequences with prescribed level class by a limiting argument.
-/

module

public import P.Auxiliary.H.HeightPairingAdditivityDefects
import P.Auxiliary.B.BusemannBasePairingAndHeightBounds
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice UnitIntervalModel

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}

theorem exists_approx_step_lift (x : S.X) (β : ℝ) {ϱ : ℝ} (hGammaLe10 : 0 < ϱ) : ∃ T, S.AdmissibleSubspaceSequence T ∧
    (S.copyIndex x).step (β + 2 * ϱ) ≤ S.weightLevelSet T ∧ S.weightLevelSet T ≤ (S.copyIndex x).step (β - ϱ) ∧
    ∀ z, S.exists_geometric_base_change.Top (P₀ R) z → S.basePairing x z = S.D x →
      -(norm2 z * √(val ((S.copyIndex x).step (β - ϱ)) - val ((S.copyIndex x).step (β + 2 * ϱ)))) ≤
        S.adjustedDegree z T := by
  lift ϱ to ℝ≥0 using hGammaLe10.le
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨ρ, hRhoMem, -⟩ := rep.1.range
  set a : ℕ → ℤ := fun i => ⌈β * S.lam i⌉
  have ha : ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 := fun i => abs_le.2
    ⟨by linarith [Int.le_ceil (β * S.lam i)], by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩
  set k : ℕ → ℕ := fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1
  have hRhoLamLe : ∀ i, ϱ * S.lam i ≤ (k i : ℝ) := fun i => by
    simpa [k] using (Nat.lt_floor_add_one ((ϱ : ℝ) * S.lam i)).le
  have hkLe : ∀ i, (k i : ℝ) ≤ ϱ * S.lam i + 1 := fun i => by
    simpa [k] using Nat.floor_le (by positivity : (0 : ℝ) ≤ ϱ * S.lam i)
  have hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i =>
    abs_le.2 ⟨by linarith [hRhoLamLe i], by linarith [hkLe i]⟩
  have up := rep.scaled_step_le_class_of_lt (tendsto_sequence ha) (sub_le_self β hGammaLe10.le)
  have down := rep.copy_step_le_of_limit_lt (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendsto_sequence ha).add (tendsto_sequence hk)) (by linarith)
  obtain ⟨midPoint, hm, hHeightLe⟩ := centeredMid_height_le_basePairing (k := k) (c := 2 * ϱ + 3) rep least a
    (S.eventually_one_le_lam.mono fun i hi => by push_cast; linarith [hkLe i])
  choose j hj hj' hWeightRelation2 using fun i =>
    exists_step_degree_le_centered (a i) (k i) (rep.1.fin i) (hRhoMem i) (Nat.succ_pos _)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := admissible_and_degree_bound_of_height hm.1 hGammaLe10 word fun i =>
    (mul_le_mul_of_nonneg_right (hRhoLamLe i) (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (hWeightRelation2 i)
  refine ⟨_, tm, down.trans (OrderHomClass.mono S.weightLevelSet fun i =>
      (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.weightLevelSet fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans up,
    fun z top e => ?_⟩
  have close := (dist_centeredMid_step_le hm (fun i => ⟨hj i, hj' i⟩) hk tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (val_mono up) (val_mono down))) hGammaLe10.le)
  have hDistLe := (basePairing_sub_le_dist_mul_norm midPoint _ z).trans (mul_le_mul_of_nonneg_right close dist_nonneg)
  rw [basePairing_smul_left] at hDistLe
  exact le_of_mul_le_mul_left (by rw [adjustedDegree]; linarith [hHeightLe z top e]) hGammaLe10

private theorem AdmissibleSubspaceSequence.adjusted_degree_nonpos (h : S.AdmissibleSubspaceSequence T) (top : S.exists_geometric_base_change.Top (P₀ R) z) : S.adjustedDegree z T ≤ 0 := by
  unfold adjustedDegree basePairing; linarith [top (S.valClosure T), h.D_le_neg_degree]

private theorem AdmissibleSubspaceSequence.adjusted_degree_sub_norm_le_degree (h : S.AdmissibleSubspaceSequence T) (z : S.X) : S.adjustedDegree z T - norm2 z ≤ S.degree4 T := by
  have hd : dist (S.valClosure T) 0 ≤ 1 := by
    refine (copyIndex_preservesGram.norm2 _).ge.trans (h.copy_eq_centered_indicator ▸ (Filtration2.norm_truncation_le limitLattice_mass_eq_one _).trans ?_)
    exact (sq_le_one_iff₀ (normOf_nonneg _)).1
      ((Filtration2.norm_indicator_sq _).trans_le ((Filtration2.val_le_total _).trans_eq limitLattice_mass_eq_one))
  have h0 : S.basePairing 0 z = 0 := by
    simpa only [GramCone.zero_smul', NNReal.coe_zero, zero_mul] using basePairing_smul_left 0 0 z
  have h1 := (basePairing_sub_le_dist_mul_norm (S.valClosure T) 0 z).trans (mul_le_of_le_one_left dist_nonneg hd)
  rw [adjustedDegree]; linarith

private theorem exists_admissible_limit_of_degree_bdd_below {T : ℕ → S.SubmoduleSequence} (tm : ∀ n, S.AdmissibleSubspaceSequence (T n)) {s : S.LimitLattice}
    (lim : Tendsto (fun n => dist2 (S.weightLevelSet (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.degree4 (T n)) :
    ∃ V, S.AdmissibleSubspaceSequence V ∧ S.weightLevelSet V = s ∧ ∀ δ, Tendsto (fun n => S.degree4 (T n)) atTop (𝓝 δ) → S.degree4 V = δ := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, hmCutoff, hm⟩ := exists_nat_cutoff_of_le_atTop R.U R.hU (fun n i =>
      dist (S.degree4 (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ e n ∧
      dist2 (T n i) (S.outputMatrix s i) ≤ dist2 (S.weightLevelSet (T n)) s + e n) fun n => by
    have pos : 0 < e n := by positivity
    have conv := S.latticeUltralimit.tendsto_dist (T n) (S.outputMatrix s)
    rw [S.class_representative] at conv
    exact ((Metric.tendsto_nhds.1 (tm n).tendsto_normalized_degree _ pos).mono fun i hi =>
      (dist_comm _ _).trans_le hi.le).and (conv.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have hRepresents2 : S.AdmissibleSubspaceSequence fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.eventually_one_le_lam, FiltrationApproximation.eventually_one_le_J R] with i hi h₁ h₂
    have : e (m i) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, hRepresents2, ?_, fun δ hδ =>
    tendsto_nhds_unique hRepresents2.tendsto_normalized_degree ((hδ.comp hmCutoff).congr_dist ?_)⟩
  · refine (eq_of_valDist_eq_zero (tendsto_nhds_unique (S.latticeUltralimit.tendsto_dist _ (S.outputMatrix s)) ?_)).trans (S.class_representative s)
    exact squeeze_zero' (.of_forall fun _ => valDist_nonneg _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add he).comp hmCutoff)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (he.comp hmCutoff)

theorem exists_liftStep (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.copyIndex x).step c)) β)
    {z₀ : S.X} (h₀ : S.exists_geometric_base_change.Top (P₀ R) z₀) (e₀ : S.basePairing x z₀ = S.D x) :
    ∃ T, S.weightLevelSet T = (S.copyIndex x).step β ∧
    ∀ z, S.exists_geometric_base_change.Top (P₀ R) z → S.basePairing x z = S.D x → S.IsFlatAt z T := by
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n, 0 < e n := fun n => by positivity
  choose T tm low high bound using fun n => exists_approx_step_lift x β (pos n)
  set ε : ℕ → ℝ := fun n => val ((S.copyIndex x).step (β - e n)) - val ((S.copyIndex x).step (β + 2 * e n))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have l := hc.tendsto.comp (by simpa only [sub_zero] using he.const_sub β)
    have r := hc.tendsto.comp
      (by simpa only [mul_zero, add_zero] using (he.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using l.sub r
  have hStepLe : ∀ n, dist2 (S.weightLevelSet (T n)) ((S.copyIndex x).step β) ≤ ε n := fun n =>
    sub_le_sub (val_mono (sup_le (high n) ((S.copyIndex x).anti (by linarith [pos n]))))
      (val_mono (le_inf (low n) ((S.copyIndex x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (Filtration2.val_nonneg _)).trans ((Filtration2.val_le_total _).trans_eq limitLattice_mass_eq_one))
  obtain ⟨V, hRepresents2, cls, deg⟩ := exists_admissible_limit_of_degree_bdd_below tm (squeeze_zero (fun _ => valDist_nonneg _ _) hStepLe hε)
    (C := 2 * norm2 z₀) fun n => by
      linarith [(tm n).adjusted_degree_sub_norm_le_degree z₀, bound n z₀ h₀ e₀,
        mul_le_of_le_one_right (dist_nonneg : 0 ≤ norm2 z₀) (one n)]
  refine ⟨V, cls, fun z top e' => ⟨hRepresents2, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.adjustedDegree z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [mul_zero, neg_zero] using (root.const_mul (norm2 z)).neg)
      tendsto_const_nhds (fun n => bound n z top e') fun n => (tm n).adjusted_degree_nonpos top
  have hTendsto : Tendsto (fun n => S.basePairing (S.valClosure (T n)) z) atTop (𝓝 (S.basePairing (S.valClosure V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (norm2 z)))
    have close : dist (S.valClosure (T n)) (S.valClosure V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).dist_sq_le_lattice_dist hRepresents2).trans (cls ▸ hStepLe n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ norm2 z)
    exact abs_sub_le_iff.2 ⟨(basePairing_sub_le_dist_mul_norm _ _ z).trans this,
      (basePairing_sub_le_dist_mul_norm _ _ z).trans (dist_comm (S.valClosure V) _ ▸ this)⟩
  rw [adjustedDegree, deg _ (by simpa only [adjustedDegree, add_sub_cancel_right] using psi.sub hTendsto), zero_sub,
    neg_add_cancel]

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
