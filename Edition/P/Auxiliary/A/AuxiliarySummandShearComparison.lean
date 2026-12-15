/- Reading edition
Relates combined vectors of single components to scaled embeddings, proves orthogonality
across components, handles shears V + βX of two-component families, and bounds distances
via linear comparison data and Busemann terms.
-/

module

public import P.Auxiliary.C.ChainMoveDistanceBounds
public import P.Auxiliary.D.DifferenceQuotientAndLogShiftLemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.Density2
open GrowthScale HeightModel

variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then top n t p.2 else 0

theorem K_only_eq_zeta [DecidableEq σ] {Z : σ → IntegerProcess} (h : StructuralData R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) :=
  W.combination_single_block h α (top R.n t)

theorem zeta_mem_range_K {Z : σ → IntegerProcess} (h : StructuralData R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, K_only_eq_zeta W h t α⟩

theorem gram_zeta_eq_zero_of_ne {Z : σ → IntegerProcess} (h : StructuralData R Z) {α γ : σ} (hNonzero : α ≠ γ) (s t : ℝ≥0) :
    pairing2 (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← K_only_eq_zeta W h s α, ← K_only_eq_zeta W h t γ, W.gram_combination_eq_sum h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp_all [only]

theorem K_pair_top_eq_zeta_sum {X Y : IntegerProcess} (h : StructuralData R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y :=
  W.combination_pair_eq_box h _

theorem update_pair_linear_form (X V : IntegerProcess) (β : IntegerSequence) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : IntegerSequence) • ![X, V] 1) = ![V + β • X, V] := by
  funext j
  fin_cases j <;> simp [add_comm]

private theorem batched_box_rep_one : R.ExpBounded 1 := ⟨0, Eventually.of_forall fun i => by simp⟩

theorem graded_pair_add_smul {X V : IntegerProcess} (h : StructuralData R ![X, V]) {β : IntegerSequence} (hβ : R.ExpBounded β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.BoxLaw (V + β • X) z) :
    StructuralData R ![V + β • X, V] := by
  have := h.shearMatrix (α := 0) (γ := 1) (by decide) (χ := 1) hβ h0 ⟨z, by simpa [add_comm] using hs⟩
  rwa [update_pair_linear_form] at this

theorem zeta_sum_add_smul_eq {X V : IntegerProcess} (h : StructuralData R ![X, V]) {β : IntegerSequence} (hβ : R.ExpBounded β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.BoxLaw (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← K_pair_top_eq_zeta_sum W (graded_pair_add_smul h hβ h0 hs) t, ← K_pair_top_eq_zeta_sum W h t, ← update_pair_linear_form X V β]
  exact W.combination_update_elementary _ 0 1 β 1 _ (by decide) h.1 h.2 hβ batched_box_rep_one h0
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem lex_key_smul_left {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (t : ℝ≥0) (z x : W.X) :
    W.lexKey 𝔭 (t • z) x = t * W.lexKey 𝔭 z x := by
  simp only [lexKey, W.busemann_smul_shift 𝔭 t z _ hWithinBounds3, GramCone.gram_smul_right]
  ring

theorem dist_sq_add_common_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {x' x'' ω : W.X} (h : pairing2 x' ω ≤ pairing2 x'' ω)
    {δ : ℝ} (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * norm2 ω + 4 * δ ^ 2 + 8 * W.lexKey 𝔭 ω x' := by
  nlinarith [W.dist_proj_box_sq_le hWithinBounds3 x' x'' ω h,
    mul_le_mul_of_nonneg_right hδ (dist_nonneg : 0 ≤ norm2 ω),
    pow_le_pow_left₀ dist_nonneg hδ 2]

structure LinearComparisonData (R : GrowthScale) (𝔭 : Place2) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : IntegerProcess) (hXAux levelProfile : ℕ → ℝ)
    (β : IntegerSequence) : Prop where
  boxX : R.BoxLaw X hXAux
  boxL : R.BoxLaw L levelProfile
  loc3 : ∀ i, Loc (Y i)
  exp : R.ExpBounded β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.ApproxEqualProcesses L (β • X + (𝔭.convolveMatrix ^ r) • Y)
  below : R.ImportedBelow Y fun i => Real.exp (z r i) / R.J i
  hundred_le_lam : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (hXAux i) ≤ Real.exp (z 0 i)

variable {𝔭 : Place2} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : IntegerProcess} {hXAux levelProfile : ℕ → ℝ}
  {β : IntegerSequence}

theorem LinearComparisonData.compare_of_coordinate_dependence (d : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.boxX.1 () i, d.boxL.1 () i, d.loc3 i]

theorem LinearComparisonData.box_and_indep_add_smul (d : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile β) (hV : R.BoxLaw V (z 0))
    (hi : R.ApproxIndependent V ![X, L, Y]) : R.BoxLaw (V + β • X) (z 0) ∧ R.ApproxIndependent (V + β • X) ![X, L, Y] := by
  refine box_indep_add_small_smul hV d.compare_of_coordinate_dependence hi β 0 (imported_below_smul d.boxX.le_ack_five_factorial_add ?_)
  filter_upwards [d.hundred_le_lam, tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  rw [le_div_iff₀ hIndexJ]
  push_cast at hi ⊢
  linarith

theorem LinearComparisonData.add_approx_linear_form (d : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile β) (V : IntegerProcess) :
    R.ApproxEqualProcesses (V + L) (V + β • X + (𝔭.convolveMatrix ^ r) • Y) := by
  rw [add_assoc]
  exact approx_eq_add_left V d.form

theorem LinearComparisonData.box_add_linear_form (d : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile β) (hl : W.ForwardChain 𝔭 𝔖 r z)
    (hV : R.BoxLaw V (z 0)) (hi : R.ApproxIndependent V ![X, L, Y]) :
    R.BoxLaw (V + β • X + (𝔭.convolveMatrix ^ r) • Y) (z 0) := by
  obtain ⟨hs, hn⟩ := d.box_and_indep_add_smul hV hi
  refine (box_indep_add_small_smul hs d.compare_of_coordinate_dependence hn (𝔭.convolveMatrix ^ r) 2 (imported_below_smul d.below ?_)).1
  filter_upwards [eventually_pow_mul_exp_le (rank_multiplier_nonneg 𝔭) fun α hα => (hl.2 α hα).2,
    tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hIndexJ.le

private theorem loc_add {A B : IntegerProcess} (hA : ∀ i, Loc (A i)) (hB : ∀ i, Loc (B i)) (i : ℕ) :
    Loc ((A + B) i) :=
  ((hA i).pair2 (hB i)).comp fun p : ℤ × ℤ => p.1 + p.2

theorem LinearComparisonData.exists_power_series_correction (d : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile β) (hWithinBounds3 : 𝔭.withinBounds R) (hc : W.DefectFreeFamilies 𝔭 𝔖)
    (hl : W.ForwardChain 𝔭 𝔖 r z) (hV : R.BoxLaw V (z 0)) (hi : R.ApproxIndependent V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.topGram + 8 * r * W.lexKey 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hs, hn⟩ := d.box_and_indep_add_smul hV hi
  have hS := d.box_add_linear_form W hl hV hi
  have hAddSmulLaw : R.BoxLaw (V + (1 : IntegerSequence) • L) (z 0) := by
    rw [one_smul]
    exact box_of_approx_eq hS (loc_add (fun i => hV.1 () i) fun i => d.boxL.1 () i)
      (d.add_approx_linear_form V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSequence) i ≠ 0 := .of_forall fun _ => one_ne_zero
  have hX : StructuralData R ![X, V] := StructuralData.of_joint_box_law (box_family_pair_swap (box_pair_of_indep_family hV d.compare_of_coordinate_dependence hi 0 d.boxX))
  have hL : StructuralData R ![L, V] := StructuralData.of_joint_box_law (box_family_pair_swap (box_pair_of_indep_family hV d.compare_of_coordinate_dependence hi 1 d.boxL))
  have eA : W.ζ r (V + (1 : IntegerSequence) • L) = W.ζ r (V + β • X + (𝔭.convolveMatrix ^ r) • Y) :=
    W.combination_congr_of_equiv _ _ _ (fun _ => ⟨_, hAddSmulLaw⟩) (fun _ i => hS.1 () i) fun _ => by
      rw [one_smul]
      exact d.add_approx_linear_form V
  have hGramZeroX := gram_zeta_eq_zero_of_ne W (graded_pair_add_smul hX d.exp d.ne hs) (α := 0) (γ := 1) (by decide) r r
  have hGramZeroL := gram_zeta_eq_zero_of_ne W (graded_pair_add_smul hL batched_box_rep_one h1 hAddSmulLaw) (α := 0) (γ := 1) (by decide) r r
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eA] at hGramZeroX hGramZeroL
  have key := dist_sq_add_common_le W hWithinBounds3 (hGramZeroX.trans hGramZeroL.symm).le
    (W.dist_map_zeta_indep_perturbation_le hWithinBounds3 hc hl hs d.loc3 (linear_form_error_isBigO_inv_J (fun i => hs.1 () i) d.compare_of_coordinate_dependence hn 2) d.below)
  rw [zeta_sum_add_smul_eq W hX d.exp d.ne hs, ← eA, zeta_sum_add_smul_eq W hL batched_box_rep_one h1 hAddSmulLaw, W.norm_zeta hV, W.zeta_eq_smul_one hV r,
    lex_key_smul_left W hWithinBounds3, NNReal.coe_natCast] at key
  rw [W.zeta_eq_smul_one hV r]
  have hz := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg R.n) W.growth.le)
  exact key.trans_eq (by unfold topGram; linear_combination (32 * R.n * r + 64 * R.n ^ 2 : ℝ) * hz)

theorem lex_key_independent_of_auxiliary (hWithinBounds3 : 𝔭.withinBounds R) {V' : IntegerProcess} {v} (h : R.JointBoxLaw ![V, X] ![v, hXAux])
    (h' : R.JointBoxLaw ![V', X] ![v, hXAux]) (hs : R.BoxLaw (V + β • X) v) (t : ℝ≥0) :
    W.lexKey 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.lexKey 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.inv2 h.1 h'.1 (h.close_laws h')
  have e1 := hg (ρ := Unit) (fun _ _ y => y 0) (fun _ => ⟨v, h.coordinate2 0⟩) fun p => top R.n 1 p.2
  have e2 := hg (ρ := Unit) (fun _ i y => y 0 + β i * y 1) (fun _ => ⟨v, hs⟩) fun p => top R.n t p.2
  calc W.lexKey 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.lexKey 𝔭 (g • W.ζ 1 V) (g • W.ζ t (V + β • X)) :=
        (congrArg₂ (W.lexKey 𝔭) e1 e2).symm
    _ = _ := W.defect_smul2 hWithinBounds3 g _ _

theorem dist_le_of_auxiliary_sum_bound (hWithinBounds3 : 𝔭.withinBounds R) (hc : W.DefectFreeFamilies 𝔭 𝔖) (hX : R.BoxLaw X hXAux) (hL : R.BoxLaw L levelProfile)
    (hX' : hXAux ∈ 𝔖) (hL' : levelProfile ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hWitness : R.AdmissibleLogWidth v) (hv' : v ∈ 𝔖)
    (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.BoxLaw V v → R.ApproxIndependent V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := by
    intro α i
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.dist_map_le_of_orthogonal_shifts hWithinBounds3 _ _ e (t * √W.topGram) fun m => ?_
  obtain ⟨C, hC, hind, hCSpec⟩ := exists_independent_box_extension l (τ := Fin m) (w := fun _ => v) fun _ => hWitness
  have hLimitX := hCSpec (ρ := Unit) (fun _ _ y => y 0) (fun _ => hXAux) hX
  have hLimitL := hCSpec (ρ := Unit) (fun _ _ y => y 1) (fun _ => levelProfile) hL
  have gradedFamilyX := StructuralData.of_joint_box_law hLimitX
  have fL := StructuralData.of_joint_box_law hLimitL
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun k => only R.n t (.inr k), fun k => only R.n t (.inr k), gradedFamilyX, fL,
    hc _ _ hLimitX (Sum.forall.2 ⟨fun _ => hX', fun _ => hv'⟩),
    hc _ _ hLimitL (Sum.forall.2 ⟨fun _ => hL', fun _ => hv'⟩),
    K_only_eq_zeta W gradedFamilyX t _, K_only_eq_zeta W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [K_only_eq_zeta W gradedFamilyX, K_only_eq_zeta W fL]
    rfl
  · rw [K_only_eq_zeta W gradedFamilyX]
    exact (W.norm_zeta (hC.coordinate2 k) t).le
  · dsimp only
    rw [K_only_eq_zeta W gradedFamilyX, K_only_eq_zeta W gradedFamilyX]
    exact gram_zeta_eq_zero_of_ne W gradedFamilyX (by simpa using hk) t t
  · dsimp only
    rw [W.combination_add gradedFamilyX, W.combination_add fL, K_only_eq_zeta W gradedFamilyX, K_only_eq_zeta W gradedFamilyX, K_only_eq_zeta W fL, K_only_eq_zeta W fL]
    exact h (C k) (hC.coordinate2 k) (approx_indep_of_indepFun (fun i => hC.1 k i) l fun i =>
      (hind i).comp (measurable_pi_apply k) measurable_id)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.Density2
