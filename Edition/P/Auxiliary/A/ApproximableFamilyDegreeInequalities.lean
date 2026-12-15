/- Reading edition
Uses normalized finite-degree approximations to establish degree bounds, submodularity,
and a strengthened inequality accounting for pointwise meet discrepancies in the trivial
Frobenius case.
-/

module

public import P.Auxiliary.C.CompleteLatticeOfCompatibleFamilies
import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace LipschitzPairing
open ValuedLattice ApproximableFamily
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem Q_succ (Λ : FrobeniusData K) (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by
  simp [FrobeniusData.Q, pow_succ']

theorem coe_Q_pos (Λ : FrobeniusData K) (f : ℕ) : (0 : ℝ) < Λ.Q f := Λ.qpow_pos f

theorem chartMatrix_det_ne_zero (s : OnePoint K) : (chartMatrix s).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero

theorem normalized_degree_pull (𝔟 : SaturatedFamily M) (f : ℕ) : (𝔟.pull Λ).degree4 / Λ.Q (f + 1) = 𝔟.degree4 / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [(𝔟.pull_growth_and_degree Λ).2.2, Q_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem pull_frobeniusPairing_smul (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).normalizedEvalAt Λ (f + 1) s z = 𝔟.normalizedEvalAt Λ f s z := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, Q_succ, mul_smul, SaturatedFamily.localPairing_pull_smul, FrobeniusData.up_one_down_succ, NNReal.coe_mul, NNReal.coe_natCast,
    mul_div_mul_left _ _ hq]

variable [Infinite K]

theorem nonempty_lift_int {f g : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (hfg : f ≤ g) : ∃ 𝔠 hc, gen Λ g 𝔠 hc = gen Λ f 𝔟 h ∧
    𝔠.degree4 / Λ.Q g = 𝔟.degree4 / Λ.Q f ∧ ∀ s z, 𝔠.normalizedEvalAt Λ g s z = 𝔟.normalizedEvalAt Λ f s z := by
  induction hfg with
  | refl => exact ⟨𝔟, h, rfl, rfl, fun _ _ => rfl⟩
  | step _ ih =>
    obtain ⟨𝔠, hc, e, deg, con⟩ := ih
    exact ⟨𝔠.pull Λ, _, (gen_succ_pull _ hc).trans e, (normalized_degree_pull 𝔠 _).trans deg,
      fun s z => (pull_frobeniusPairing_smul 𝔠 _ s z).trans (con s z)⟩

theorem controlledApprox_iff_dist_le {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {ε : ℝ} :
    ControlledApprox Λ x.1 f 𝔟 ε ↔ dist2 x (gen Λ f 𝔟 h) ≤ ε :=
  (and_iff_right h).trans (dist_le_iff_forall x (gen Λ f 𝔟 h) ε).symm

theorem const_eq_gen (S : M.Sub Unit) : constantLift Λ S = gen Λ 0 (SaturatedFamily.const S) (SaturatedFamily.const_finiteDegree_and_degree_zero S).1 :=
  ApproximableFamily.ext fun _ => (SaturatedFamily.eval_const2 S _).symm

def approxDegree (x : ApproximableFamily Λ M) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (f : ℕ) (𝔟 : SaturatedFamily M) (_ : ControlledApprox Λ x.1 f 𝔟 ε), ENNReal.ofReal (𝔟.degree4 / Λ.Q f)

omit [Infinite K] in
theorem degree_eq_iSup_approxDegree (x : ApproximableFamily Λ M) : degree4 x = ⨆ ε ∈ Set.Ioi (0 : ℝ), approxDegree x ε := rfl

theorem approxDegree_le_of_dist_le {x : ApproximableFamily Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {h : 𝔟.HasFiniteDegree} {ε : ℝ} (controlled_approx_of_same_point : dist2 x (gen Λ f 𝔟 h) ≤ ε) :
    approxDegree x ε ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) :=
  iInf_le_of_le f (iInf_le_of_le 𝔟 (iInf_le_of_le ((controlledApprox_iff_dist_le h).2 controlled_approx_of_same_point) le_rfl))

theorem energy_gen_le (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : degree4 (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) :=
  iSup₂_le fun _ hε => approxDegree_le_of_dist_le (h := h) ((valDist_self _).trans_le hε.le)

theorem exists_approx_energy (x : ApproximableFamily Λ M) (hx : degree4 x ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in atTop,
    ∃ 𝔠 hc, dist2 x (gen Λ g 𝔠 hc) ≤ ε ∧ 𝔠.degree4 / Λ.Q g ≤ (degree4 x).toReal + ε := by
  have lt : approxDegree x ε < ENNReal.ofReal ((degree4 x).toReal + ε) :=
    calc approxDegree x ε ≤ degree4 x := le_iSup₂_of_le ε hε le_rfl
      _ = ENNReal.ofReal (degree4 x).toReal := (ENNReal.ofReal_toReal hx).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ hε)
  simp only [approxDegree, iInf_lt_iff] at lt
  obtain ⟨f, 𝔟, controlled_approx_of_same_point, deg⟩ := lt
  filter_upwards [eventually_ge_atTop f] with g hg
  obtain ⟨𝔠, hc, e, hDeg6, -⟩ := nonempty_lift_int (Λ := Λ) controlled_approx_of_same_point.1 hg
  exact ⟨𝔠, hc, e ▸ (controlledApprox_iff_dist_le controlled_approx_of_same_point.1).1 controlled_approx_of_same_point,
    hDeg6 ▸ ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 deg).le⟩

theorem degree_le_of_approx2 {x : ApproximableFamily Λ M} {c : ℝ}
    (h : ∀ ε > 0, ∃ f 𝔟 hb, dist2 x (gen Λ f 𝔟 hb) ≤ ε ∧ 𝔟.degree4 / Λ.Q f ≤ c + ε) : degree4 x ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun ε hε => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔟, hb, controlled_approx_of_same_point, deg⟩ := h (min ε δ) (lt_min hε hδ)
  calc approxDegree x ε ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) := approxDegree_le_of_dist_le (controlled_approx_of_same_point.trans (min_le_left ..))
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right ε δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem energy_le_of_tendsto (x : ℕ → ApproximableFamily Λ M) (y : ApproximableFamily Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => dist2 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, degree4 (x i) ≤ c) : degree4 y ≤ c := by
  rcases eq_or_ne c ∞ with rfl | fin
  · exact le_top
  refine (degree_le_of_approx2 fun ε hε => ?_).trans_eq (ENNReal.ofReal_toReal fin)
  obtain ⟨i, hi⟩ := (h.eventually_lt_const (half_pos hε)).exists
  obtain ⟨f, 𝔟, hb, controlled_approx_of_same_point, deg⟩ := (exists_approx_energy (x i) (ne_top_of_le_ne_top fin (hc i)) (half_pos hε)).exists
  refine ⟨f, 𝔟, hb, ?_, ?_⟩
  · linarith [valDist_triangle y (x i) (gen Λ f 𝔟 hb), valDist_comm y (x i)]
  · linarith [ENNReal.toReal_mono fin (hc i)]

theorem degree_add_degree_le_of_approx {u v : ApproximableFamily Λ M} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ ε > 0, ∃ f 𝔞 𝔟 ha hb, dist2 u (gen Λ f 𝔞 ha) ≤ ε ∧ dist2 v (gen Λ f 𝔟 hb) ≤ ε ∧
      𝔞.degree4 / Λ.Q f + 𝔟.degree4 / Λ.Q f + r ≤ c + ε) : degree4 u + degree4 v + ENNReal.ofReal r ≤ ENNReal.ofReal c := by
  rw [degree_eq_iSup_approxDegree, degree_eq_iSup_approxDegree, add_assoc, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε hε => ?_
  rw [add_left_comm, ENNReal.biSup_add Set.nonempty_Ioi]
  refine iSup₂_le fun ε' hε' => ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb, nu, binaryEncode, deg⟩ := h (min (min ε ε') δ) (lt_min (lt_min hε hε') hδ)
  have hIdealAux := div_nonneg 𝔞.degree_nonneg (coe_Q_pos Λ f).le
  have hFiniteDegree := div_nonneg 𝔟.degree_nonneg (coe_Q_pos Λ f).le
  calc approxDegree v ε' + (approxDegree u ε + ENNReal.ofReal r)
      ≤ ENNReal.ofReal (𝔟.degree4 / Λ.Q f) + (ENNReal.ofReal (𝔞.degree4 / Λ.Q f) + ENNReal.ofReal r) :=
        add_le_add (approxDegree_le_of_dist_le (binaryEncode.trans ((min_le_left ..).trans (min_le_right ..))))
          (add_le_add_left (approxDegree_le_of_dist_le (nu.trans ((min_le_left ..).trans (min_le_left ..)))) _)
    _ = ENNReal.ofReal (𝔟.degree4 / Λ.Q f + (𝔞.degree4 / Λ.Q f + r)) := by
        rw [ENNReal.ofReal_add hFiniteDegree (add_nonneg hIdealAux hr), ENNReal.ofReal_add hIdealAux hr]
    _ ≤ ENNReal.ofReal (c + δ) := ENNReal.ofReal_le_ofReal (by linarith [min_le_right (min ε ε') δ])
    _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])

theorem dist_sup_inf_gen_le {x y : ApproximableFamily Λ M} {f : ℕ} {𝔞 𝔟 : SaturatedFamily M} {ha : 𝔞.HasFiniteDegree} {hb : 𝔟.HasFiniteDegree} {η : ℝ}
    (hxPolar : dist2 x (gen Λ f 𝔞 ha) ≤ η) (ny : dist2 y (gen Λ f 𝔟 hb) ≤ η) :
    dist2 (x ⊔ y) (gen Λ f _ (ha.join2 hb)) ≤ 2 * η ∧ dist2 (x ⊓ y) (gen Λ f _ (ha.inf2 hb)) ≤ 2 * η := by
  have := dist_sup_inf_le_add x (gen Λ f 𝔞 ha) y (gen Λ f 𝔟 hb)
  rw [← gen_sup, ← gen_inf] at this
  constructor <;> linarith [valDist_nonneg (x ⊔ y) (gen Λ f _ (ha.join2 hb)), valDist_nonneg (x ⊓ y) (gen Λ f _ (ha.inf2 hb))]

omit [Infinite K] in
private theorem ofReal_add_toReal_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]

theorem energy_sup_add_inf_le (x y : ApproximableFamily Λ M) : degree4 (x ⊔ y) + degree4 (x ⊓ y) ≤ degree4 x + degree4 y := by
  rcases eq_or_ne (degree4 x + degree4 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  rw [← ofReal_add_toReal_of_ne_top hx hy, ← add_zero (degree4 (x ⊔ y) + _), ← ENNReal.ofReal_zero]
  refine degree_add_degree_le_of_approx le_rfl fun ε hε => ?_
  obtain ⟨f, ⟨𝔞, ha, hxPolar, hxBound3⟩, 𝔟, hb, ny, hyBound2⟩ :=
    ((exists_approx_energy x hx (half_pos hε)).and (exists_approx_energy y hy (half_pos hε))).exists
  obtain ⟨hLow5, secondFactor⟩ := dist_sup_inf_gen_le hxPolar ny
  have drop := div_le_div_of_nonneg_right (SaturatedFamily.drop ha hb ∅) (coe_Q_pos Λ f).le
  rw [Finset.sum_empty, add_zero, add_div, add_div] at drop
  exact ⟨f, _, _, _, _, by linarith, by linarith, by linarith⟩

theorem val_inf_le_val_pointwise_inf (x y : ApproximableFamily Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (val_apply2 s _).ge.trans (val_mono ((ev s).monotone.map_inf_le x y))

theorem drop (x y : ApproximableFamily (FrobeniusData.one2 K) M) (T : Finset (OnePoint K)) :
    degree4 (x ⊔ y) + degree4 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ degree4 x + degree4 y := by
  rcases eq_or_ne (degree4 x + degree4 y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (val_inf_le_val_pointwise_inf x y s)
  rw [← ofReal_add_toReal_of_ne_top hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine degree_add_degree_le_of_approx (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, hxPolar, hxBound3⟩, 𝔟, hb, ny, hyBound2⟩ := ((exists_approx_energy x hx hη).and (exists_approx_energy y hy hη)).exists
  obtain ⟨hLow5, secondFactor⟩ := dist_sup_inf_gen_le hxPolar ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤
      (FiniteRankModel.size2 (M := M) (𝔞.eval2 (point2 s) ⊓ 𝔟.eval2 (point2 s)) - (𝔞.inf2 𝔟).growthRate) + 4 * η := fun s _ => by
    have h₁ := (dist_le_iff_forall ..).1 hxPolar s
    have h₂ := (dist_le_iff_forall ..).1 ny s
    simp only [gen, SaturatedFamily.at, FrobeniusData.one_down] at h₁ h₂
    have h₃ := dist_sup_inf_le_add (x.1 s) (𝔞.eval2 (point2 s)) (y.1 s) (𝔟.eval2 (point2 s))
    have h₄ := (abs_le.1 (abs_val_sub_le_valDist (x.1 s ⊓ y.1 s) (𝔞.eval2 (point2 s) ⊓ 𝔟.eval2 (point2 s)))).2
    have h₅ := (abs_le.1 ((abs_val_sub_le_valDist _ _).trans secondFactor)).1
    rw [val_gen] at h₅
    rw [← FiniteRankModel.val_eq_dim]
    linarith [valDist_nonneg (x.1 s ⊔ y.1 s) (𝔞.eval2 (point2 s) ⊔ 𝔟.eval2 (point2 s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, hLow5.trans (by linarith), secondFactor.trans (by linarith), ?_⟩
  simp only [FrobeniusData.one_qpow, NNReal.coe_one, div_one] at hxBound3 hyBound2 ⊢
  linarith [SaturatedFamily.drop ha hb T]

end LipschitzPairing
end LocalModels
end AuxiliaryTheory
