/- Reading edition
Shows JointBoxLaw persists under scale-separated shifts to V α. Given separated
log-scales, IsAdmissiblePlace for .inf u, 0 < R.n, InterlacingTails on (p, q), and
equal (α, p) and (q, γ) weights, adding V γ to V α preserves W.ν (.inf u) (W.K V w).
-/

module

public import P.Auxiliary.F.FiniteDepthShearInvariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.Interlacing
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : GrowthScale} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → IntegerProcess} {z : ρ → ℕ → ℝ}

theorem box_family_update_add_dependent (h : R.JointBoxLaw V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.BoxLaw (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.JointBoxLaw (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (GrowthScale.box_update_add_small_shift h α f hf ⟨1, GrowthScale.IsInverseScaleError.mono' hs.bounded_by_exp (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hJPos
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJPos, ← Real.exp_log hJPos, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem box_family_update_add_coord (h : R.JointBoxLaw V z) {α γ : ρ} (hNe : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.JointBoxLaw (update V α (V α + V γ)) z :=
  box_family_update_add_dependent h α (fun _ x => x γ) (fun _ _ _ e => e γ hNe.symm) (h.coordinate2 γ) hle

theorem K_update_add_of_tail_le (W : HeightModel R) (h : HeightModel.BoxLawsWithUniformResidues R V) {α γ : ρ} (hNe : α ≠ γ)
    (hs : ∃ s, R.BoxLaw (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, tailWeight (fun j => b (α, j)) l ≤ tailWeight (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.combination_update_elementary V α γ 1 1 b hNe h.1 h.2 (GrowthScale.exponential_bound_const 1) (GrowthScale.exponential_bound_const 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure SeparatedScalePair (R : GrowthScale) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  alpha_ne_p : α ≠ p
  alpha_ne_q : α ≠ q
  alpha_ne_gamma : α ≠ γ
  p_ne_q : p ≠ q
  q_ne_gamma : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem eventually_log_J_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1).mono fun _ hOneLeJ => Real.log_nonneg hOneLeJ

theorem scale_of_eventually_between {x y w : ℕ → ℝ} (hy : R.AdmissibleLogWidth y) (hw : R.AdmissibleLogWidth w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.AdmissibleLogWidth x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem SeparatedScalePair.shifted_pair_scale (s : SeparatedScalePair R u z α p q γ) (h : R.JointBoxLaw V z) : R.AdmissibleLogWidth fun i => z p i + Real.log (u i) := by
  refine scale_of_eventually_between (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, eventually_log_J_nonneg] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem SeparatedScalePair.eventually_low_gap_top (s : SeparatedScalePair R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, eventually_log_J_nonneg] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem SeparatedScalePair.box_law_linear_form (s : SeparatedScalePair R u z α p q γ) (hu : (Place2.inf u).IsAdmissiblePlace R) (h : R.JointBoxLaw V z) :
    R.BoxLaw (asIntegerSequence u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.p_ne_q, absurd e.symm s.p_ne_q, rfl]⟩
  have hRel : R.AdmissiblePathPair (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → IntegerProcess) (z p) (z q) Empty.elim u :=
    { hCoordFamily := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      eventually_eq_add_log := s.pair.mono fun _ h => h.1
      eventually_log_bound := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      yBound3 := h.2.1 q
      size := s.shifted_pair_scale h }
  exact hRel.box_law_smul_left_add ()

theorem SeparatedScalePair.box_family_update_add_linear_form (s : SeparatedScalePair R u z α p q γ) (hu : (Place2.inf u).IsAdmissiblePlace R) (h : R.JointBoxLaw V z) :
    R.JointBoxLaw (update V α (V α + (asIntegerSequence u • V p + V q))) z :=
  box_family_update_add_dependent h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.alpha_ne_p.symm, e q s.alpha_ne_q.symm])
    (s.box_law_linear_form hu h) s.top

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem nu_K_update_add_linear_form (hn : 0 < R.n) (hu : (Place2.inf u).IsAdmissiblePlace R) (s : SeparatedScalePair R u z α p q γ) (h : R.JointBoxLaw V z)
    (hpq : InterlacingTails (fun j => w (p, j)) fun j => w (q, j)) (hAlphaEqP : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (asIntegerSequence u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.box_family_update_add_linear_form hu h
  have hAux := W.proj_update_tripleForm hn hu (hu.2.2 u rfl) h s.p_ne_q s.pair (s.shifted_pair_scale h) w hpq
  have back := W.proj_update_tripleForm hn hu (hu.2.2 u rfl) h' s.p_ne_q s.pair (s.shifted_pair_scale h) w hpq
  have hUpdate : HeightModel.BoxLawsWithUniformResidues R (update V p (asIntegerSequence u • V p + V q)) := by
    have := (HeightModel.BoxLawsWithUniformResidues.of_joint_box_law h).row_update s.p_ne_q (β := asIntegerSequence u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.box_law_linear_form hu h⟩
    simpa only [one_smul] using this
  have flat := K_update_add_of_tail_le W.toHeightModel hUpdate s.alpha_ne_p (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.alpha_ne_p] using h'.coordinate2 α⟩ fun l => by simp only [hAlphaEqP, le_refl]
  simp only [Place2.combineProcesses, update_of_ne s.alpha_ne_p.symm, update_of_ne s.alpha_ne_q.symm] at hAux back
  rw [update_self, update_of_ne s.alpha_ne_p, update_comm s.alpha_ne_p.symm] at flat
  rw [← back, flat, hAux]

theorem nu_K_update_add_via_pair (hn : 0 < R.n) (hu : (Place2.inf u).IsAdmissiblePlace R) (s : SeparatedScalePair R u z α p q γ) (h : R.JointBoxLaw V z)
    (hpq : InterlacingTails (fun j => w (p, j)) fun j => w (q, j)) (hAlphaEqP : ∀ j, w (α, j) = w (p, j))
    (hQEqGamma : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → IntegerProcess}, R.JointBoxLaw V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    K_update_add_of_tail_le W.toHeightModel (.of_joint_box_law h') s.q_ne_gamma
      ⟨_, by simpa only [update_self] using (box_family_update_add_coord h' s.q_ne_gamma s.low).coordinate2 q⟩ fun l => by simp only [hQEqGamma, le_refl]
  have h' := box_family_update_add_coord h s.alpha_ne_gamma s.eventually_low_gap_top
  rw [← nu_K_update_add_linear_form W hn hu s h' hpq hAlphaEqP, ← low (s.box_family_update_add_linear_form hu h'), ← low h,
    ← nu_K_update_add_linear_form W hn hu s (box_family_update_add_coord h s.q_ne_gamma s.low) hpq hAlphaEqP]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.alpha_ne_p.symm, update_of_ne s.alpha_ne_q.symm, update_of_ne s.alpha_ne_gamma.symm,
    update_of_ne s.alpha_ne_q, update_of_ne s.p_ne_q, update_comm s.alpha_ne_q]
  congr 1
  abel

end AuxiliaryTheory.GrowthScaleModels.Interlacing
