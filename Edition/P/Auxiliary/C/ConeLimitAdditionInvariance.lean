/- Reading edition
Shows adding lower-scale coordinates preserves joint box laws and leaves the weighted map
unchanged under prefix dominance, and introduces a four-index scale configuration giving
projection invariance under such additions.
-/

module
public import P.Auxiliary.F.ForwardStepShearInvariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxFamilyLemmas
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : GrowthScale} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → IntegerProcess} {z : ρ → ℕ → ℝ}

theorem box_family_update_add_dependent (h : R.JointBoxLaw V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i,
    DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.BoxLaw (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.JointBoxLaw (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (GrowthScale.box_update_add_small_shift h α f hf ⟨1, GrowthScale.IsInverseScaleError.mono'
    (GrowthScale.BoxLaw.le_ack_five_factorial_add hs) (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  have : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hIndexJ, ← Real.exp_log hIndexJ, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun _ hω => lt_of_le_of_lt this hω

theorem box_family_update_add_coord (h : R.JointBoxLaw V z) {α γ : ρ} (hNonzero : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.JointBoxLaw (update V α (V α +
        V γ)) z :=
  box_family_update_add_dependent h α (fun _ x => x γ) (fun _ _ _ hx => hx γ hNonzero.symm) (GrowthScale.JointBoxLaw.coordinate2 h γ)
      hle

theorem K_update_add_of_tail_le (W : HeightModel R) (h : HeightModel.StructuralData R V) {α γ : ρ} (hNonzero : α ≠ γ)
    (hs : ∃ s, R.BoxLaw (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, level2 (fun j => b (α, j)) l ≤ level2 (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  simpa only [one_smul] using W.combination_update_elementary V α γ 1 1 b hNonzero h.1 h.2 (GrowthScale.exponential_bound_const 1)
    (GrowthScale.exponential_bound_const 1) (.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb

structure LogWidthSeparation (R : GrowthScale) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  hAlphaNeP : α ≠ p
  hAlphaNeQ : α ≠ q
  hAlphaNeGamma : α ≠ γ
  hPNeQ : p ≠ q
  hQNeGamma : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) +
      Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem eventually_log_J_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1).mono fun _ hi => Real.log_nonneg hi

theorem scale_of_eventually_between {x y w : ℕ → ℝ} (hy : R.AdmissibleLogWidth y) (hw : R.AdmissibleLogWidth w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.AdmissibleLogWidth x := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hwc, h] with i h1 h2 using h2.2.trans h1

omit [DecidableEq ρ] in
theorem LogWidthSeparation.shifted_pair_scale (s : LogWidthSeparation R u z α p q γ) (h : R.JointBoxLaw V z) : R.AdmissibleLogWidth fun i => z p i +
    Real.log (u i) := by
  refine scale_of_eventually_between (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, eventually_log_J_nonneg (R := R)] with i h1 hIndexJ
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  constructor <;> linarith

omit [Fintype ρ] [DecidableEq ρ] in
theorem LogWidthSeparation.eventually_low_gap_top (s : LogWidthSeparation R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤
    z α i := by
  filter_upwards [s.pair, s.top, s.low, eventually_log_J_nonneg (R := R)] with i h1 h2 h3 hIndexJ
  have hu : 0 ≤ Real.log (u i) := Real.log_natCast_nonneg _
  linarith [h1.1]

omit [DecidableEq ρ] in
theorem LogWidthSeparation.coordinate2 (s : LogWidthSeparation R u z α p q γ) (hu : (Place2.inf u).withinBounds R) (h : R.JointBoxLaw V z) :
    R.BoxLaw (constantLift u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ (Unit ⊕ Empty) ↪ ρ :=
    ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
      rintro (_ | _ | x) (_ | _ | y) hx <;>
        first | rfl | exact absurd hx s.hPNeQ | exact absurd hx.symm s.hPNeQ | exact x.elim | exact
            y.elim⟩
  have hc := h.comp e
  have hP : R.AdmissiblePathPair (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty →
      IntegerProcess) (z p) (z q) Empty.elim u :=
    { hCoordFamily := by
        convert hc using 1 <;> funext x <;> rcases x with _ | _ | x <;> first | rfl | exact x.elim
      hXEq8 := s.pair.mono fun _ hi => hi.1
      hLowerBound32 := by filter_upwards [hu.1, s.pair] with i h1 h2 using ⟨h1, h2.2⟩
      depth := hu.2.2 u rfl
      yBound3 := h.2.1 q
      size := s.shifted_pair_scale h }
  exact hP.box_law_smul_left_add ()

theorem LogWidthSeparation.box_family_update_add_linear_form (s : LogWidthSeparation R u z α p q γ) (hu : (Place2.inf u).withinBounds R) (h : R.JointBoxLaw V z) :
    R.JointBoxLaw (update V α (V α + (constantLift u • V p + V q))) z :=
  box_family_update_add_dependent h α (fun i x => (u i : ℤ) * x p + x q)
    (fun _ _ _ hx => by simp only [hx p s.hAlphaNeP.symm, hx q s.hAlphaNeQ.symm]) (s.coordinate2 hu h) s.top

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem nu_K_update_add_linear_form (hn : 0 < R.n) (hu : (Place2.inf u).withinBounds R) (s : LogWidthSeparation R u z α p q γ) (h : R.JointBoxLaw V z)
    (hpq : InterlacingTails (fun j => w (p, j)) fun j => w (q, j)) (hAlphaEqP : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (constantLift u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have hV' := s.box_family_update_add_linear_form hu h
  have e1 := HeightEstimateModel.proj_update_tripleForm W hn hu (hu.2.2 u rfl) h s.hPNeQ s.pair (s.shifted_pair_scale h) w hpq
  have e2 := HeightEstimateModel.proj_update_tripleForm W hn hu (hu.2.2 u rfl) hV' s.hPNeQ s.pair (s.shifted_pair_scale h) w hpq
  rw [update_of_ne s.hAlphaNeP.symm, update_of_ne s.hAlphaNeQ.symm] at e2
  change W.ν _ (W.K (update V p (constantLift u • V p + V q)) w) = _ at e1
  change W.ν _ (W.K (update _ p (constantLift u • V p + V q)) w) = _ at e2
  have hG : HeightModel.StructuralData R (update V p (constantLift u • V p + V q)) := by
    simpa only [one_smul] using HeightModel.StructuralData.shearMatrix (HeightModel.StructuralData.of_joint_box_law h) s.hPNeQ (β := constantLift u) (χ :=
        1)
      hu.2.1 (hu.1.mono fun i (hi : 2 ≤ u i) => by simp only [constantLift]; omega) ⟨_,
          by rw [one_smul]; exact s.coordinate2 hu h⟩
  have hUpdateWitness := K_update_add_of_tail_le W.toHeightModel hG s.hAlphaNeP ⟨z α, by
    rw [update_of_ne s.hAlphaNeP, update_self]
    simpa using GrowthScale.JointBoxLaw.coordinate2 hV' α⟩
    (b := w) (fun l => by simp only [hAlphaEqP, le_refl])
  rw [update_of_ne s.hAlphaNeP, update_self, update_comm s.hAlphaNeP.symm] at hUpdateWitness
  rw [← e2, hUpdateWitness, e1]

theorem nu_K_update_add_via_pair (hn : 0 < R.n) (hu : (Place2.inf u).withinBounds R) (s : LogWidthSeparation R u z α p q γ) (h : R.JointBoxLaw V z)
    (hpq : InterlacingTails (fun j => w (p, j)) fun j => w (q, j)) (hAlphaEqP : ∀ j, w (α, j) = w (p, j))
    (hWeightEq13 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have hA := box_family_update_add_coord h s.hAlphaNeGamma s.eventually_low_gap_top
  have hV₁ := box_family_update_add_coord h s.hQNeGamma s.low
  have hsq : R.BoxLaw (V q + V γ) (z q) := by simpa using GrowthScale.JointBoxLaw.coordinate2 hV₁ q
  rw [← nu_K_update_add_linear_form W hn hu s hA hpq hAlphaEqP,
    ← K_update_add_of_tail_le W.toHeightModel (HeightModel.StructuralData.of_joint_box_law (s.box_family_update_add_linear_form hu hA)) s.hQNeGamma
      ⟨z q, by simpa [update_of_ne s.hAlphaNeQ.symm, update_of_ne s.hAlphaNeGamma.symm] using hsq⟩ (fun l => by simp
          only [hWeightEq13, le_refl]),
    ← K_update_add_of_tail_le W.toHeightModel (HeightModel.StructuralData.of_joint_box_law h) s.hQNeGamma ⟨z q, hsq⟩ (fun l => by simp only [hWeightEq13,
        le_refl]),
    ← nu_K_update_add_linear_form W hn hu s hV₁ hpq hAlphaEqP]
  congr 2
  funext δ i ω
  by_cases hDeltaEq13 : δ = α
  · subst hDeltaEq13
    simp [update_of_ne, s.hAlphaNeQ, s.hPNeQ, s.hAlphaNeQ.symm, s.hAlphaNeP.symm]
    ring
  by_cases hDeltaBound9 : δ = q
  · subst hDeltaBound9
    simp [update_of_ne, s.hAlphaNeQ, s.hAlphaNeQ.symm, s.hAlphaNeGamma.symm]
  simp [update_of_ne, hDeltaEq13, hDeltaBound9]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BoxFamilyLemmas
