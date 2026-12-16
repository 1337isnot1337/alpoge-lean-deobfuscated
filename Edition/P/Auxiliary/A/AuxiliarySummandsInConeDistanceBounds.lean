/- Reading edition
Combines orthogonality, invariance under linear updates, and distance estimates with an
independent auxiliary summand to compare cone images of two weighted variables.
-/

module

public import P.Auxiliary.O.OrthogonalChainShiftStability
public import P.Auxiliary.S.SmallPerturbationsAndCongruenceQuotients

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.AuxiliarySummandComparison
open GrowthScale HeightModel

variable {R : GrowthScale} (W : HeightModel R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem K_only_eq_zeta [DecidableEq σ] {Z : σ → IntegerProcess} (h : BoxLawsWithUniformResidues R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.combination_single_block h α (top R.n t)

theorem zeta_mem_range_K {Z : σ → IntegerProcess} (h : BoxLawsWithUniformResidues R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, K_only_eq_zeta W h t α⟩

theorem gram_zeta_eq_zero_of_ne {Z : σ → IntegerProcess} (h : BoxLawsWithUniformResidues R Z) {α γ : σ} (hNe : α ≠ γ) (s t : ℝ≥0) :
    pairing2 (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← K_only_eq_zeta W h, ← K_only_eq_zeta W h, W.gram_combination_eq_sum h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, hNe]
  · simp [only, hδ]

theorem K_pair_top_eq_zeta_sum {X Y : IntegerProcess} (h : BoxLawsWithUniformResidues R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.combination_pair_eq_box h _

theorem update_pair_linear_form (X V : IntegerProcess) (β : IntegerSequence) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : IntegerSequence) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem graded_pair_add_smul {X V : IntegerProcess} (h : BoxLawsWithUniformResidues R ![X, V]) {β : IntegerSequence} (hβ : R.ExpBounded β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.BoxLaw (V + β • X) z) : BoxLawsWithUniformResidues R ![V + β • X, V] := by
  rw [← update_pair_linear_form]
  exact h.row_update zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem zeta_sum_add_smul_eq {X V : IntegerProcess} (h : BoxLawsWithUniformResidues R ![X, V]) {β : IntegerSequence} (hβ : R.ExpBounded β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.BoxLaw (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← K_pair_top_eq_zeta_sum W h, ← K_pair_top_eq_zeta_sum W (graded_pair_add_smul h hβ h0 hs), ← update_pair_linear_form]
  exact W.combination_update_elementary _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (exponential_bound_const 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem busemannDefect_smul_left {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (t : ℝ≥0) (z x : W.X) : W.busemannDefect 𝔭 (t • z) x = t * W.busemannDefect 𝔭 z x := by
  rw [busemannDefect, busemannDefect, W.busemann_smul _ _ _ _ hWithinBounds3, GramCone.gram_smul_right, mul_sub]

theorem dist_sq_add_common_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {x' x'' ω : W.X} (h : pairing2 x' ω ≤ pairing2 x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * norm2 ω + 4 * δ ^ 2 + 8 * W.busemannDefect 𝔭 ω x' := by
  refine (W.dist_proj_box_sq_le hWithinBounds3 x' x'' ω h).trans ?_
  gcongr

structure LinearComparisonData (R : GrowthScale) (𝔭 : Place2) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : IntegerProcess) (xProfile lProfile : ℕ → ℝ) (β : IntegerSequence) : Prop where
  boxX : R.BoxLaw X xProfile
  boxL : R.BoxLaw L lProfile
  locY : ∀ i, Loc (Y i)
  exp : R.ExpBounded β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.ApproxEqualProcesses L (β • X + (𝔭.multiplier ^ r) • Y)
  below : R.BoundedWithInverseScaleError Y fun i => Real.exp (z r i) / R.J i
  beta_scale_le : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (xProfile i) ≤ Real.exp (z 0 i)

variable {𝔭 : Place2} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : IntegerProcess} {xProfile lProfile : ℕ → ℝ} {β : IntegerSequence}

theorem LinearComparisonData.loc_triple (d : LinearComparisonData R 𝔭 r z X L Y xProfile lProfile β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.boxX.1 () i, d.boxL.1 () i, d.locY i]

theorem LinearComparisonData.box_and_indep_add_smul (d : LinearComparisonData R 𝔭 r z X L Y xProfile lProfile β) (hV : R.BoxLaw V (z 0))
    (hi : R.ApproxIndependent V ![X, L, Y]) : R.BoxLaw (V + β • X) (z 0) ∧ R.ApproxIndependent (V + β • X) ![X, L, Y] := by
  refine box_indep_add_small_smul hV d.loc_triple hi β 0 (bounded_with_inverse_scale_error_smul d.boxX.bounded_by_exp ?_)
  filter_upwards [d.beta_scale_le, ModularEquidistribution.eventually_J_pos] with i hi hJPos
  rw [le_div_iff₀ hJPos]
  push_cast at hi
  linarith

theorem LinearComparisonData.add_approx_linear_form (d : LinearComparisonData R 𝔭 r z X L Y xProfile lProfile β) (V : IntegerProcess) :
    R.ApproxEqualProcesses (V + L) (V + β • X + (𝔭.multiplier ^ r) • Y) := by
  rw [add_assoc]
  exact approx_eq_add_left V d.form

theorem LinearComparisonData.box_add_linear_form (d : LinearComparisonData R 𝔭 r z X L Y xProfile lProfile β) (hl : W.ForwardChain 𝔭 𝔖 r z) (hV : R.BoxLaw V (z 0))
    (hi : R.ApproxIndependent V ![X, L, Y]) : R.BoxLaw (V + β • X + (𝔭.multiplier ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.box_and_indep_add_smul hV hi
  refine (box_indep_add_small_smul hW d.loc_triple hi' _ 2 (bounded_with_inverse_scale_error_smul d.below ?_)).1
  filter_upwards [eventually_pow_mul_exp_le (multiplier_nonneg 𝔭) fun α hα => (hl.2 α hα).2, ModularEquidistribution.eventually_J_pos] with i hi hJPos
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hJPos.le

theorem LinearComparisonData.dist_sq_add_aux_le (d : LinearComparisonData R 𝔭 r z X L Y xProfile lProfile β) (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (hc : W.DefectFreeFamilies 𝔭 𝔖)
    (hl : W.ForwardChain 𝔭 𝔖 r z) (hV : R.BoxLaw V (z 0)) (hi : R.ApproxIndependent V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.topGram + 8 * r * W.busemannDefect 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.box_and_indep_add_smul hV hi
  have hsum := d.box_add_linear_form W hl hV hi
  have hLocAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).pair2 (d.boxL.1 () i)).comp fun c => c.1 + c.2
  have hAddSmulLaw : R.BoxLaw (V + (1 : IntegerSequence) • L) (z 0) := by
    rw [one_smul]
    exact box_of_approx_eq hsum hLocAdd (d.add_approx_linear_form V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSequence) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have hGradedFamily4 : BoxLawsWithUniformResidues R ![X, V] := .of_joint_box_law (box_family_pair_swap (box_pair_of_indep_family hV d.loc_triple hi 0 d.boxX))
  have fL : BoxLawsWithUniformResidues R ![L, V] := .of_joint_box_law (box_family_pair_swap (box_pair_of_indep_family hV d.loc_triple hi 1 d.boxL))
  have h5 := W.dist_map_zeta_indep_perturbation_le hWithinBounds3 hc hl hW d.locY (approx_indep_coord (hW.1 ()) d.loc_triple hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.multiplier ^ r) • Y) = W.ζ r (V + (1 : IntegerSequence) • L) := by
    rw [one_smul]
    exact W.combination_congr_of_equiv _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocAdd) fun _ => (d.add_approx_linear_form V).symm
  rw [e] at h5
  have p₁ : pairing2 (W.ζ r (V + β • X)) (W.ζ r V) = 0 := gram_zeta_eq_zero_of_ne W (graded_pair_add_smul hGradedFamily4 d.exp d.ne hW) zero_ne_one r r
  have p₂ : pairing2 (W.ζ r (V + (1 : IntegerSequence) • L)) (W.ζ r V) = 0 :=
    gram_zeta_eq_zero_of_ne W (graded_pair_add_smul fL (exponential_bound_const 1) h1 hAddSmulLaw) zero_ne_one r r
  have h4 := dist_sq_add_common_le W hWithinBounds3 (p₁.trans p₂.symm).le h5
  rw [zeta_sum_add_smul_eq W hGradedFamily4 d.exp d.ne hW, zeta_sum_add_smul_eq W fL (β := 1) (exponential_bound_const 1) h1 hAddSmulLaw, W.norm_zeta hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.topGram ^ 2 = W.topGram := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.kappa_pos.le)
  rw [W.zeta_eq_smul_one hV r, busemannDefect_smul_left W hWithinBounds3, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem busemannDefect_independent_of_auxiliary (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) {V' : IntegerProcess} {v} (h : R.JointBoxLaw ![V, X] ![v, xProfile]) (h' : R.JointBoxLaw ![V', X] ![v, xProfile])
    (hs : R.BoxLaw (V + β • X) v) (t : ℝ≥0) :
    W.busemannDefect 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.busemannDefect 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.exists_renaming_of_approxEqualJointLaws h.1 h'.1 (h.close_laws h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.coordinate2 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.defect_smul2 hWithinBounds3]

theorem dist_le_of_auxiliary_sum_bound (hWithinBounds3 : 𝔭.IsAdmissiblePlace R) (hc : W.DefectFreeFamilies 𝔭 𝔖) (hX : R.BoxLaw X xProfile) (hL : R.BoxLaw L lProfile)
    (hX' : xProfile ∈ 𝔖) (hL' : lProfile ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hWitness : R.AdmissibleLogWidth v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.BoxLaw V v → R.ApproxIndependent V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.dist_map_le_of_orthogonal_shifts hWithinBounds3 _ _ e (t * √W.topGram) fun m => ?_
  obtain ⟨V, hV, hi, hVProp⟩ := exists_independent_box_extension l (w := fun _ : Fin m => v) fun _ => hWitness
  have hJointBoxXV : R.JointBoxLaw (Sum.elim (fun _ : Unit => X) V) _ := hVProp (fun _ _ x => x 0) _ hX
  have hJointBoxLV : R.JointBoxLaw (Sum.elim (fun _ : Unit => L) V) _ := hVProp (fun _ _ x => x 1) _ hL
  have hGradedFamily4 := BoxLawsWithUniformResidues.of_joint_box_law hJointBoxXV
  have fL := BoxLawsWithUniformResidues.of_joint_box_law hJointBoxLV
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), hGradedFamily4, fL,
    hc _ _ hJointBoxXV (by rintro (_ | _) <;> assumption), hc _ _ hJointBoxLV (by rintro (_ | _) <;> assumption),
    K_only_eq_zeta W hGradedFamily4 t _, K_only_eq_zeta W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [K_only_eq_zeta W hGradedFamily4, K_only_eq_zeta W fL]
    rfl
  · rw [K_only_eq_zeta W hGradedFamily4]
    exact (W.norm_zeta (hV.coordinate2 k) t).le
  · simp only [K_only_eq_zeta W hGradedFamily4]
    exact gram_zeta_eq_zero_of_ne W hGradedFamily4 (Sum.inr_injective.ne hk) t t
  · rw [W.combination_add hGradedFamily4, W.combination_add fL, K_only_eq_zeta W hGradedFamily4, K_only_eq_zeta W hGradedFamily4, K_only_eq_zeta W fL, K_only_eq_zeta W fL]
    exact h (V k) (hV.coordinate2 k) (approx_indep_of_indepFun (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end AuxiliaryTheory.GrowthScaleModels.AuxiliarySummandComparison
