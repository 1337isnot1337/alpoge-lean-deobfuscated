/- Reading edition
Combines integral identities for antitone step families with norm bounds to produce, under
linear degree bounds on finite filtrations, a filtration whose Gram pairings dominate the
degree function with equality along its steps.
-/

module

public import P.Auxiliary.D.DegreeEnvelopeAndMaximizers
public import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.F.FirstMomentIntegralFormula
public import P.Auxiliary.M.MidpointConvexityAndAntitoneIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FiltrationCost
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L] {P : Sublattice L} {d : L → ℝ}

private theorem antitone_val_comp {s : ℝ → L} (h : Antitone s) : Antitone fun t => val (s t) :=
  fun _ _ e => ValuedLattice.val_mono3 (h e)

theorem sub_le_integral_of_antitone {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have key : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      V (a + n * t) - V a ≤ (∫ b in a..(a + n * t), r b) + t * (r a - r (a + n * t)) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      have e : a + ((n + 1 : ℕ) : ℝ) * t = a + n * t + t := by push_cast; ring
      rw [e, ← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable
        anti.intervalIntegrable]
      have h1 := h (a + n * t) (a + n * t + t) (by linarith)
      have h2 := (intervalIntegral_antitone_bounds anti (show a + n * t ≤ a + n * t + t by linarith)).1
      rw [add_sub_cancel_left] at h1 h2
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) * (r a - r c) / ε)
  have hNAddOnePos : (0 : ℝ) < n + 1 := by positivity
  have k := key (n + 1) (div_nonneg (sub_nonneg.2 hac) hNAddOnePos.le)
  rw [Nat.cast_succ, mul_div_cancel₀ _ hNAddOnePos.ne', add_sub_cancel] at k
  rw [div_lt_iff₀ hε] at hn
  have small : (c - a) / (n + 1) * (r a - r c) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNAddOnePos]
    nlinarith
  linarith

theorem maximizer_sub_eq_integral {s : ℝ → L} (anti : Antitone s) (max : ∀ a, IsMaximizer P d a (s a)) {a c : ℝ}
    (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have k := sub_eq_intervalIntegral_of_antitone (V := fun b => -(d (s b) - b * val (s b)))
    (antitone_val_comp anti) h
    (fun x y _ hxy => by
      have m1 := (max x).2 (s y) (max y).1
      have hMaxAtY := (max y).2 (s x) (max x).1
      constructor <;> linarith)
  linarith

theorem isMaximizer_step (x : Filtration2 L) (a : ℝ) : IsMaximizer ⊤ (fun S => pairing2 (indicator2 S) x) a (x.step a) :=
  ⟨by simp, fun T _ => (step_greatest_maximizer x a T).1⟩

theorem gram_indicator_bot (x : Filtration2 L) : pairing2 (indicator2 ⊥) x = 0 := by
  rw [indicator_bot, gram_zero_left4]

private theorem normFromZero_boolIndicator (S : L) : norm2 (indicator2 S) = √(val S) := by
  rw [← norm_indicator_sq S, Real.sqrt_sq (normOf_nonneg _)]

private theorem interval_integral_congr_of_eq_on_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t, a < t → t ≤ b → f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
    rw [uIoc_of_le hab] at ht; exact h t ht.1 ht.2)

private theorem antitone_val_inf_step2 (x : Filtration2 L) (S : L) : Antitone fun t => val (S ⊓ x.step t) :=
  antitone_val_comp fun _ _ h => inf_le_inf_left _ (x.anti h)

private theorem antitone_nonpos_indicator {v : ℝ} (hWitness : 0 ≤ v) : Antitone fun t : ℝ => if t ≤ 0 then v else 0 := by
  intro a b hab
  dsimp only
  split_ifs <;> linarith

private theorem integral_nonpos_indicator_symm {v : ℝ} (hWitness : 0 ≤ v) {n : ℝ} (hn : 0 ≤ n) :
    ∫ t in (-n)..n, (if t ≤ 0 then v else 0) = n * v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (antitone_nonpos_indicator hWitness).intervalIntegrable (antitone_nonpos_indicator hWitness).intervalIntegrable,
    interval_integral_congr_of_eq_on_Ioc (g := fun _ => v) (by linarith) fun t _ h => by simp [h],
    interval_integral_congr_of_eq_on_Ioc (g := fun _ => 0) hn fun t h _ => by simp [h]]
  simp

theorem gram_indicator_le_norm_mul_sqrt (S : L) (x : Filtration2 L) : pairing2 (indicator2 S) x ≤ norm2 x * √(val S) :=
  (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans (by rw [normFromZero_boolIndicator, mul_comm]))

theorem isFiltration_truncated {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ}
    (hR : 0 ≤ R) :
    IsFiltration fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  have lo : ∀ a ≤ -R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊤ : L) :=
    fun a ha => ite_eq_left ha
  have hi : ∀ a > R, (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = (⊥ : L) := fun a ha =>
    (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))
  have mid : ∀ a, -R < a → a ≤ R → (if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥) = s a :=
    fun a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have hClippedAntitone : Antitone fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else (⊥ : L) := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | exact anti hab | (exfalso; linarith)
  refine ⟨hClippedAntitone, fun a => ?_, ?_, ?_, (integrable_moments hClippedAntitone lo hi).1,
    (integrable_moments hClippedAntitone lo hi).2⟩
  · refine le_antisymm (le_iInf₂ fun b hb => hClippedAntitone (le_of_lt hb)) ?_
    rcases le_or_gt a (-R) with ha | ha
    · rw [lo a ha]; exact le_top
    rcases le_or_gt a R with ha' | ha'
    · rw [mid a ha ha', left a]
      refine le_iInf₂ fun b hb => ?_
      have hc : b ⊔ (a - R) / 2 < a := sup_lt_iff.2 ⟨hb, by linarith⟩
      refine iInf₂_le_of_le _ hc ?_
      rw [mid _ (lt_of_lt_of_le (by linarith) le_sup_right) (by linarith)]
      exact anti le_sup_left
    · exact iInf₂_le_of_le ((R + a) / 2) (by simp only [mem_Iio]; linarith)
        (by rw [hi _ (by linarith), hi a ha'])
  · exact eq_top_iff.2 (le_iSup_of_le (-R) (by rw [lo _ le_rfl]))
  · exact eq_bot_iff.2 (iInf_le_of_le (R + 1) (by rw [hi _ (by linarith)]))

section Cut
variable {s : ℝ → L} (hd : DegreeConditions P d) (anti : Antitone s) (max : ∀ a, IsMaximizer P d a (s a)) {R : ℝ}
  {x : Filtration2 L} (hx : SupportedIn x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem gram_indicator_le_deg {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    pairing2 (indicator2 (s a)) x ≤ d (s a) ∧ pairing2 (indicator2 (s a)) x - pairing2 (indicator2 ⊤) x ≤ d (s a) - d ⊤ := by
  have hR : 0 ≤ R := by linarith
  have F : ∀ S, pairing2 (indicator2 S) x = -R * val S + ∫ b in (-R)..R, val (x.step b ⊓ S) := fun S => by
    rw [inner_comm, inner_eq_integral_of_step_bounds hR (hx.low _ le_rfl) hx.high, degree_indicator]
    simp only [inner_indicator_indicator]
  have ii : ∀ (S : L) (u v : ℝ), IntervalIntegrable (fun b => val (x.step b ⊓ S)) volume u v :=
    fun S u v => (antitone_val_comp fun b c hbc => inf_le_inf_right _ (x.anti hbc)).intervalIntegrable
  have S1 := maximizer_sub_eq_integral anti max h₂
  have hEndpointComparison := maximizer_sub_eq_integral anti max (show -R ≤ R by linarith)
  have hK6 := (max R).2 ⊥ hd.bot_mem
  rw [hd.bot, CompleteValuedLattice.val_bot] at hK6
  have hMaxAtNegR := (max (-R)).2 ⊤ hd.top_mem
  have hFAtStep := F (s a)
  have hFAtTop := F ⊤
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ a) (ii _ a _),
    interval_integral_congr_of_eq_on_Ioc h₁.le (g := fun _ => val (s a)) fun b h1 h2 => by
      rw [mid b h1 (h2.trans h₂), inf_eq_right.2 (anti h2)],
    interval_integral_congr_of_eq_on_Ioc h₂ (g := fun b => val (s b)) fun b h1 h2 => by
      rw [mid b (h₁.trans h1) h2, inf_eq_left.2 (anti h1.le)],
    intervalIntegral.integral_const, smul_eq_mul] at hFAtStep
  rw [interval_integral_congr_of_eq_on_Ioc (by linarith) (g := fun b => val (s b)) fun b h1 h2 => by
    rw [inf_top_eq, mid b h1 h2]] at hFAtTop
  constructor <;> linarith

theorem normFromZero_le_abs_bound (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : Filtration2 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * norm2 y) :
    norm2 x ≤ |B| := by
  have threeStepCost : ∀ c, x.step c ∈ P := fun c => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; exact hd.top_mem
    rcases le_or_gt c R with h2 | h2
    · rw [mid c h1 h2]; exact (max c).1
    · rw [hx.high c h2]; exact hd.bot_mem
  have hGramStepLe : ∀ c, -R < c → pairing2 (indicator2 (x.step c)) x ≤ d (x.step c) := fun c hc => by
    rcases le_or_gt c R with h2 | h2
    · rw [mid c hc h2]; exact (gram_indicator_le_deg hd anti max hx mid hc h2).1
    · rw [hx.high c h2, gram_indicator_bot, hd.bot]
  have hGramDiffLe : ∀ c ≤ R, pairing2 (indicator2 (x.step c)) x - pairing2 (indicator2 ⊤) x ≤ d (x.step c) - d ⊤ := fun c hc => by
    rcases le_or_gt c (-R) with h1 | h1
    · rw [hx.low c h1]; simp
    · rw [mid c h1 hc]; exact (gram_indicator_le_deg hd anti max hx mid h1 hc).2
  have bound : ∀ δ : ℝ, 0 < δ → δ ≤ R →
      norm2 x ^ 2 ≤ |B| * norm2 x + (|B| + norm2 x) * √(2 * (R + δ) * (δ * mass2 L)) := by
    intro δ hδ hDeltaBound
    have fin := hx.finite_range_discretize hδ
    have hDiscretizeStep : ∀ a, (x.discretize δ 0 hδ).step a = x.step (δ * ⌈a / δ⌉) := fun a => by simp
    have hLeDeltaMulCeil : ∀ a, a ≤ δ * ⌈a / δ⌉ := fun a => (div_le_iff₀' hδ).1 (Int.le_ceil _)
    have hDeltaMulCeilLt : ∀ a, δ * ⌈a / δ⌉ < a + δ := fun a => by
      nlinarith [Int.ceil_lt_add_one (a / δ), mul_div_cancel₀ a hδ.ne']
    have hGramDiscretizeLe : pairing2 x (x.discretize δ 0 hδ) ≤ B * norm2 (x.discretize δ 0 hδ) := by
      rw [inner_comm, inner_eq_indicator_extension]
      refine (integratedDegree_le_of_step_le (gram_indicator_bot x) hd.bot fin (fun a ha => ?_) (fun a ha => ?_)).trans
        (hB _ fin fun a => by rw [hDiscretizeStep]; exact threeStepCost _)
      · simp only [hDiscretizeStep]; exact hGramStepLe _ (by linarith [hLeDeltaMulCeil a])
      · simp only [hDiscretizeStep]; exact hGramDiffLe _ (by linarith [hDeltaMulCeilLt a])
    have hTranslateLeDiscretize : ∀ a, (x.translate2 (-δ)).step a ≤ (x.discretize δ 0 hδ).step a := fun a => by
      rw [step_translate, hDiscretizeStep]; exact x.anti (by linarith [hDeltaMulCeilLt a])
    have mdifferentiable2 : x.mean2 - (x.discretize δ 0 hδ).mean2 ≤ δ * mass2 L := by
      have k := firstMoment_mono hTranslateLeDiscretize
      rw [degree_translate] at k
      linarith
    have hIntegralEqMomentDiff : ∫ p, |p.1 - p.2| ∂jointMeasure (x.discretize δ 0 hδ) x = x.mean2 - (x.discretize δ 0 hδ).mean2 := by
      rw [degree_eq_integral_snd (x.discretize δ 0 hδ) x, degree_eq_integral_fst (x.discretize δ 0 hδ) x,
        ← integral_sub (integrable_snd _ _) (integrable_fst _ _)]
      exact integral_congr_ae ((ae_fst_le_snd (discretize_step_le x hδ)).mono fun p hp =>
        (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _))
    have subspaceDistSq : dist (x.discretize δ 0 hδ) x ^ 2 ≤ 2 * (R + δ) * (δ * mass2 L) := by
      have k := (dist_sq_and_norm_sq_sub_le (hx.discretize hδ) (hx.mono (by linarith : R ≤ R + δ))).1
      rw [hIntegralEqMomentDiff] at k
      exact k.trans (mul_le_mul_of_nonneg_left mdifferentiable2 (by linarith))
    have hDistDiscretizeLe : dist x (x.discretize δ 0 hδ) ≤ √(2 * (R + δ) * (δ * mass2 L)) := by
      rw [dist_comm]; exact (le_abs_self _).trans (Real.abs_le_sqrt subspaceDistSq)
    have hGramSelfComparison := inner_sub_le_norm_mul_dist x x (x.discretize δ 0 hδ)
    rw [inner_self] at hGramSelfComparison
    have ny : norm2 (x.discretize δ 0 hδ) ≤ norm2 x + dist x (x.discretize δ 0 hδ) :=
      (dist_triangle_left _ 0 x).trans_eq (add_comm _ _)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) (normOf_nonneg (x.discretize δ 0 hδ)),
      mul_le_mul_of_nonneg_left ny (abs_nonneg B), mul_le_mul_of_nonneg_left hDistDiscretizeLe (normOf_nonneg x),
      mul_le_mul_of_nonneg_left hDistDiscretizeLe (abs_nonneg B)]
  have main : norm2 x ^ 2 ≤ |B| * norm2 x := by
    have cont : Continuous fun δ : ℝ =>
        |B| * norm2 x + (|B| + norm2 x) * √(2 * (R + δ) * (δ * mass2 L)) := by fun_prop
    have T := (cont.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat R)
    simp only [add_zero, zero_mul, mul_zero, Real.sqrt_zero] at T
    refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun k hk => bound _ ?_ ?_⟩)
    · exact div_pos hR (by exact_mod_cast hk)
    · exact div_le_self hR.le (by exact_mod_cast hk)
  nlinarith [normOf_nonneg x, abs_nonneg B]
end Cut

private theorem hFatou {C : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (mF : ∀ n, Measurable (F n))
    (mG : Measurable G) (hGNonneg7 : ∀ t > 0, 0 ≤ G t) (ev : ∀ t, ∀ᶠ n in atTop, F n t = G t)
    (hF : ∀ n, ∫⁻ t in Ioi 0, ENNReal.ofReal (F n t) ≤ ENNReal.ofReal C) :
    IntegrableOn G (Ioi 0) := by
  refine And.intro mG.aestronglyMeasurable ((hasFiniteIntegral_iff_ofReal
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hGNonneg7))).2 (lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := C))))
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (G t)
      = ∫⁻ t in Ioi 0, liminf (fun n => ENNReal.ofReal (F n t)) atTop := lintegral_congr fun t => by
        rw [liminf_congr ((ev t).mono fun n h => congrArg ENNReal.ofReal h), liminf_const]
    _ ≤ _ := lintegral_liminf_le fun n => (mF n).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hF)

theorem integrableOn_moments_of_bounded {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → Filtration2 L}
    (hx : ∀ n, norm2 (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧
      IntegrableOn (fun a => a * (mass2 L - val (s a))) (Iio 0) := by
  have ev : ∀ t, ∀ᶠ n : ℕ in atTop, (x n).step t = s t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun n hn => by
      have := (Nat.le_ceil |t|).trans (Nat.cast_le.2 hn)
      exact mid n t (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
  have sq : ∀ n, ENNReal.ofReal (norm2 (x n) ^ 2) ≤ ENNReal.ofReal (C ^ 2) := fun n =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (normOf_nonneg _) (hx n) 2)
  have hWitness := antitone_val_comp anti
  refine ⟨hFatou (fun n => measurable_id.mul (antitone_val_comp (x n).anti).measurable)
    (measurable_id.mul hWitness.measurable)
    (fun t ht => mul_nonneg ht.le (val_nonneg _)) (fun t => (ev t).mono fun n h => by simp [h])
    fun n => (upper_tail_le_normFromZero_sq _).trans (sq n), ?_⟩
  have hn := hFatou (G := fun t => t * (mass2 L - val (s (-t)))) (fun n => measurable_id.mul
    (measurable_const.sub ((antitone_val_comp (x n).anti).measurable.comp measurable_neg)))
    (measurable_id.mul (measurable_const.sub (hWitness.measurable.comp measurable_neg)))
    (fun t ht => mul_nonneg ht.le (sub_nonneg.2 (ValuedLattice.val_mono3 le_top)))
    (fun t => (ev (-t)).mono fun n h => by simp [h]) fun n => (lower_tail_le_normFromZero_sq _).trans (sq n)
  rw [← integrable_indicator_iff measurableSet_Iio]
  convert ((integrable_indicator_iff measurableSet_Ioi).2 hn).comp_neg.neg using 1
  ext a
  by_cases ha : a < 0 <;> simp [indicator_apply, ha]

private theorem tendsto_integral_gram_bool_indicator (S : L) (h : Filtration2 L) : Tendsto (fun n : ℕ => ∫ t in (-(n : ℝ))..n,
    (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) atTop (𝓝 (pairing2 (indicator2 S) h)) := by
  rw [inner_indicator_eq_integral]
  exact intervalIntegral_tendsto_integral (integrable_centered_val_inf_step S h)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop

section Max
variable (hd : DegreeConditions P d) {h : Filtration2 L} (max : ∀ a, IsMaximizer P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem deg_le_gram_indicator {S : L} (hS : S ∈ P) : d S ≤ pairing2 (indicator2 S) h := by
  have hu := antitone_val_inf_step2 h S
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.infClosed hS (max b).1
  have vS := val_nonneg S
  have comb : ∀ n : ℕ, d S ≤ (∫ t in (-(n : ℝ))..n,
      (val (S ⊓ h.step t) - if t ≤ 0 then val S else 0)) + |B| * √(val (h.step n)) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have w := sub_le_integral_of_antitone
      (V := fun t => -(d (S ⊓ h.step t) - t * val (S ⊓ h.step t))) hu (by linarith : -(n : ℝ) ≤ n)
      fun b c hbc => by
        have scaleChain := hd.sup _ (mem b) _ (max c).1
        have hMax2 := (max c).2 _ (P.supClosed (mem b) (max c).1)
        have e1 : S ⊓ h.step b ⊓ h.step c = S ⊓ h.step c := by
          rw [inf_assoc, inf_eq_right.2 (h.anti hbc)]
        have hValSup2 := ValuedLattice.val_sup_add_val_inf2 (S ⊓ h.step b) (h.step c)
        rw [e1] at scaleChain hValSup2
        linear_combination scaleChain + hMax2 + c * hValSup2
    have scaleChain := hd.sup _ hS _ (max (-n)).1
    have hMax2 := (max (-n)).2 _ (P.supClosed hS (max (-n)).1)
    have hValSup2 := congrArg ((-(n : ℝ)) * ·) (ValuedLattice.val_sup_add_val_inf2 S (h.step (-n)))
    have h1 := hB _ (mem n)
    have h2 : B * √(val (S ⊓ h.step n)) ≤ |B| * √(val (h.step n)) := by
      gcongr <;> first | exact le_abs_self B | exact ValuedLattice.val_mono3 inf_le_right
    have h3 : 0 ≤ n * val (S ⊓ h.step n) := mul_nonneg hn (val_nonneg _)
    rw [intervalIntegral.integral_sub hu.intervalIntegrable (antitone_nonpos_indicator vS).intervalIntegrable,
      integral_nonpos_indicator_symm vS hn]
    linarith
  have T := (tendsto_integral_gram_bool_indicator S h).add
    (((Real.continuous_sqrt.tendsto 0).comp (tendsto_val_step_atTop h)).const_mul |B|)
  rw [Real.sqrt_zero, mul_zero, add_zero] at T
  exact ge_of_tendsto T (Eventually.of_forall comb)

omit hB in
theorem gram_indicator_step_le_deg (a : ℝ) : pairing2 (indicator2 (h.step a)) h ≤ d (h.step a) := by
  have vS := val_nonneg (h.step a)
  refine le_of_tendsto (tendsto_integral_gram_bool_indicator _ h) (eventually_atTop.2 ⟨⌈|a|⌉₊, fun n hn => ?_⟩)
  have hn' : |a| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h1 : -(n : ℝ) ≤ a := by linarith [neg_abs_le a]
  have h2 : a ≤ n := by linarith [le_abs_self a]
  have ii := fun u v => (antitone_val_inf_step2 h (h.step a)).intervalIntegrable (μ := volume) (a := u) (b := v)
  rw [intervalIntegral.integral_sub (ii _ _) (antitone_nonpos_indicator vS).intervalIntegrable,
    integral_nonpos_indicator_symm vS (by linarith), ← intervalIntegral.integral_add_adjacent_intervals (ii _ a)
    (ii a _)]
  have S1 := maximizer_sub_eq_integral h.anti max h2
  have hK6 := (max n).2 ⊥ hd.bot_mem
  rw [hd.bot, CompleteValuedLattice.val_bot] at hK6
  rw [interval_integral_congr_of_eq_on_Ioc h1 (g := fun _ => val (h.step a)) fun t _ ht => by rw [inf_eq_left.2 (h.anti ht)],
    interval_integral_congr_of_eq_on_Ioc h2 (g := fun t => val (h.step t)) fun t ht _ => by rw [inf_eq_right.2 (h.anti ht.le)],
    intervalIntegral.integral_const, smul_eq_mul]
  linarith
end Max

theorem deg_le_bound_mul_sqrt (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : Filtration2 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * norm2 y)
    {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have k := hB (indicator2 S) (FiltrationCost.finite_range_boolIndicator S) (fun a => by
    rw [step_indicator]
    split_ifs <;> assumption)
  rwa [FiltrationCost.integratedDegree_boolIndicator h0, normFromZero_boolIndicator] at k

theorem DegreeConditions.exists_filtration_ultralimit (hd : DegreeConditions P d) {B : ℝ}
    (hB : ∀ y : Filtration2 L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDegree d y ≤ B * norm2 y) :
    ∃ h : Filtration2 L, (∀ S ∈ P, d S ≤ pairing2 (indicator2 S) h) ∧
      (∀ a, h.step a ∈ P ∧ d (h.step a) = pairing2 (indicator2 (h.step a)) h) ∧ norm2 h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.exists_maximizing_filtration
  have hB' : ∀ S ∈ P, d S ≤ B * √(val S) := fun S hS =>
    deg_le_bound_mul_sqrt hd.bot hd.bot_mem hd.top_mem hB hS
  let truncatedFiltrations : ℕ → Filtration2 L := fun n => Filtration2.of_dist_le2 _ (isFiltration_truncated anti left (R := (n : ℝ) + 1) (by positivity))
  have hTruncationBound : ∀ n : ℕ, SupportedIn (truncatedFiltrations n) ((n : ℝ) + 1) := fun n =>
    ⟨fun a ha => ite_eq_left ha,
      fun a ha => (ite_eq_right (by linarith)).trans (ite_eq_right (by linarith))⟩
  have cm : ∀ (n : ℕ) a, -((n : ℝ) + 1) < a → a ≤ (n : ℝ) + 1 → (truncatedFiltrations n).step a = s a :=
    fun n a h1 h2 => (ite_eq_right (by linarith)).trans (ite_eq_left h2)
  have cn : ∀ n, norm2 (truncatedFiltrations n) ≤ |B| := fun n =>
    normFromZero_le_abs_bound hd anti max (hTruncationBound n) (cm n) (by positivity) hB
  have sq := integrableOn_moments_of_bounded anti cn cm
  let h : Filtration2 L := ⟨s, anti, left, top, bot, sq.1, sq.2⟩
  refine ⟨h, fun S hS => deg_le_gram_indicator hd max hB' hS, fun a => ⟨(max a).1,
    le_antisymm (deg_le_gram_indicator hd max hB' (max a).1) (gram_indicator_step_le_deg hd max a)⟩, ?_⟩
  have hIntervalAux2 : ∀ (n : ℕ) a, -((n : ℝ≥0) : ℝ) < a → a ≤ ((n : ℝ≥0) : ℝ) →
      (h.truncate2 n).step a = s a := fun n a h1 h2 => by
    rw [step_truncate]
    simp only [not_le.2 h1, h2, ↓reduceIte]
    try rfl
  have T := (tendsto_dist_truncate h).const_add |B|
  rw [add_zero] at T
  refine ge_of_tendsto T (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hDistZeroLeAbsB : dist (h.truncate2 n) 0 ≤ |B| := normFromZero_le_abs_bound hd anti max (truncate_supportedIn h n) (hIntervalAux2 n)
    (by exact_mod_cast (show 0 < n by omega)) hB
  have t := dist_triangle h (h.truncate2 n) 0
  show dist h 0 ≤ _
  linarith

end FiltrationCost
end AuxiliaryTheory
