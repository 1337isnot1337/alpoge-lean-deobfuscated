/- Reading edition
Shows the canonical combination attached to integer processes is integrally compatible
with reductions, vanishes without uniform residues, is equivariant, invariant under
approximate equality and shears, and has controlled height.
-/

module
public import P.Auxiliary.C.ControlledApproximationOfReductions
public import P.Auxiliary.J.JointBoxLawShiftAndResidues
import P.Auxiliary.T.TaggedLimitApproximations

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone TaggedLimits
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem zeta_controlledApprox_of_tags [DecidableEq σ] {Z : σ → IntegerProcess} {E E'} (h : R.PrimePowerApproximation Z E) (h' : R.PrimePowerApproximation Z E') (a) :
    S.ControlledApprox (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  induction a using Pi.single_induction with
  | zero =>
    refine controlled_approx_of_eventually_eq ?_
    filter_upwards [S.scheme_tensor_admissible, h.1, h'.1] with p hz hu hu'
    rw [TaggedLimits.zeta_zero hz hu, TaggedLimits.zeta_zero hz hu']
  | add a b ha hb =>
    refine ((controlled_approx_of_eventually_eq ?_).trans (TaggedLimits.controlledApprox_box ha hb)).trans
      (controlled_approx_of_eventually_eq ?_)
    · filter_upwards [S.scheme_tensor_admissible, h.1] with p hz hu using hz.add _ a b hu
    · filter_upwards [S.scheme_tensor_admissible, h'.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    have one := TaggedLimits.controlledApprox_tags_unit (S := S) (h.comp (TaggedLimits.only q.1))
      (h'.comp (TaggedLimits.only q.1)) (Pi.single ((), q.2) t)
    refine ((controlled_approx_of_eventually_eq ?_).trans one).trans (controlled_approx_of_eventually_eq ?_)
    · filter_upwards [S.scheme_tensor_admissible, h.1] with p hz hu using TaggedLimits.zeta_single hz hu q t
    · filter_upwards [S.scheme_tensor_admissible, h'.1] with p hz hu using (TaggedLimits.zeta_single hz hu q t).symm

theorem exists_point_single_bound {Z : IntegerProcess} {z} (h : R.BoxLaw Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.budget z ∧
    ∀ E, R.PrimePowerApproximation (fun _ : Unit => Z) E → S.IntegralChangeOfBasis x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, hD, hLiftAction, hLiftWitness⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, hx⟩ := TaggedLimits.exists_point_of_approx adm hLiftAction.1 hLiftWitness
  obtain ⟨g, hg⟩ := GrowthScale.exists_renaming_of_close_laws (Z := fun _ : Unit => L) (Z' := fun _ : Unit => Z) hL.1 h.1
    (GrowthScale.JointBoxLaw.close_laws hL h)
  refine ⟨g • x, (S.D_act_eq g x).trans_le ((S.D_le_ht hx).trans hD), fun E hE => ?_⟩
  have hSmulLift := (hLiftAction.smul hL.1 g).of_small_disagreement hg
  refine ((IntegralChangeOfBasis.modularAction ⟨y, hx, hLiftWitness⟩ g).congr (controlled_approx_of_eventually_eq ?_)).congr
    (TaggedLimits.controlledApprox_tags_unit hSmulLift hE _)
  filter_upwards [S.scheme_tensor_admissible, hLiftAction.1] with p hz hu using hz.hEquivariant _ _ _ hu

private theorem exists_point_combination_bound [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.BoxLaw (Z α) (z α)) {E} (hE : R.PrimePowerApproximation Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.budget (z q.1)) ∧ S.IntegralChangeOfBasis x fun p => S.ζ p (E p) a := by
  induction a using Pi.single_induction with
  | zero =>
    have hDZero : S.D 0 = 0 := by simpa [GramCone.zero_smul'] using S.D_smul_translate 0 0
    refine ⟨0, by simp [hDZero], zero_reduction_rep.congr (controlled_approx_of_eventually_eq ?_)⟩
    filter_upwards [S.scheme_tensor_admissible, hE.1] with p hz hu using (TaggedLimits.zeta_zero hz hu).symm
  | add a b ha hb =>
    obtain ⟨x, hx, hxEq4⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.height_box_le_add x y).trans ?_, (hxEq4.box ry).congr (controlled_approx_of_eventually_eq ?_)⟩
    · simpa [add_mul, Finset.sum_add_distrib] using add_le_add hx hy
    · filter_upwards [S.scheme_tensor_admissible, hE.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    obtain ⟨x, hx, hxEq4⟩ := S.exists_point_single_bound (h q.1) q.2
    have hq := hE.comp (TaggedLimits.only q.1)
    refine ⟨t • x, ?_, ((hxEq4 _ hq).smul t).congr (controlled_approx_of_eventually_eq ?_)⟩
    · rw [S.D_smul_translate, Finset.sum_eq_single q
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, NNReal.coe_zero, zero_mul]) (by simp),
        Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.2
    · filter_upwards [S.scheme_tensor_admissible, hE.1, hq.1] with p hz hu hu'
      rw [TaggedLimits.zeta_single hz hu q t, ← hz.smul _ t _ hu']
      congr 1
      ext r
      simp [Pi.single_apply]

omit [Fintype σ] in
private theorem loc_of_exists_level {Z : σ → IntegerProcess} (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).elim fun _ hz => hz.1 () i

private theorem kernel_preserves_constraint [DecidableEq σ] {Z : σ → IntegerProcess} (l : ∀ α i, Loc (Z α i)) {E} (hE : R.PrimePowerApproximation Z E) {a}
    {x : S.X} (hx : S.IntegralChangeOfBasis x fun p => S.ζ p (E p) a) : S.IntegralChangeOfBasis (S.K Z a) fun p => S.ζ p (E p) a := by
  unfold K
  split_ifs with hc
  · obtain ⟨E', hRenamed, hx'⟩ := hc.2.choose_spec
    exact hx'.congr (S.zeta_controlledApprox_of_tags (TaggedLimits.rep_independent_of_decidableEq _ _ hRenamed) hE a)
  · exact absurd ⟨l, x, E, TaggedLimits.rep_independent_of_decidableEq _ _ hE, hx⟩ hc

private theorem combination_eq_zero_of_not_equidist {Z : σ → IntegerProcess} (hi : ¬ R.UniformPrimePowerResidues Z) (a) : S.K Z a = 0 := by
  classical
  unfold K
  split_ifs with hc
  · obtain ⟨-, E, hE, -⟩ := hc.2
    exact absurd ((TaggedLimits.rep_independent_of_decidableEq _ (Classical.decEq σ) hE).modular_equidistribution hc.1) hi
  · rfl

private theorem smul_zero4 (g : ProjectiveVarieties2) : g • (0 : S.X) = 0 := by
  have e : g • ((0 : ℝ≥0) • (0 : S.X)) = (0 : ℝ≥0) • (g • 0) := Subtype.ext (S.renameCone_smul g 0 _)
  rwa [GramCone.zero_smul', GramCone.zero_smul'] at e

theorem combination_integralChange [DecidableEq σ] {Z : σ → IntegerProcess} (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) {E} (hE : R.PrimePowerApproximation Z E) (a) :
    S.IntegralChangeOfBasis (S.K Z a) fun p => S.ζ p (E p) a := by
  choose z hz using h
  obtain ⟨x, -, hx⟩ := S.exists_point_combination_bound hz hE a
  exact S.kernel_preserves_constraint (fun α i => (hz α).1 () i) hE hx

theorem exists_comb_eq_combination [DecidableEq σ] (Z : σ → IntegerProcess) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (hi : R.UniformPrimePowerResidues Z) :
    ∃ c : GramCombination S.X (σ × Fin R.n) (blockMinGram σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
  have red := fun a => S.combination_integralChange h hE a
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · refine (red (a + b)).unique2 (((red a).box (red b)).congr (controlled_approx_of_eventually_eq ?_))
    filter_upwards [S.scheme_tensor_admissible, hE.1] with p hz hu using (hz.add _ a b hu).symm
  · refine (red (t • a)).unique2 (((red a).smul t).congr (controlled_approx_of_eventually_eq ?_))
    filter_upwards [S.scheme_tensor_admissible, hE.1] with p hz hu using (hz.smul _ t a hu).symm
  · exact tendsto_nhds_unique ((red a).tendsto_scaled_inner (red b)) (TaggedLimits.tendsto_inner_zeta hE.1 a b)

theorem combination_comp_embedding (Z : σ → IntegerProcess) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z)
    (hi : R.UniformPrimePowerResidues Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
  refine (S.combination_integralChange h hE a).unique2
    ((S.combination_integralChange (fun β => h (e β)) (hE.comp e) _).congr (controlled_approx_of_eventually_eq ?_))
  filter_upwards [S.scheme_tensor_admissible, hE.1] with p hz hu using (hz.sub _ e a hu ha).symm

theorem smul_combination (Z : σ → IntegerProcess) (g : ProjectiveVarieties2) (a) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have l := loc_of_exists_level h
  by_cases hi : R.UniformPrimePowerResidues Z
  · obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness l hi
    have hs : ∀ α, ∃ z, R.BoxLaw (g • Z α) z :=
      fun α => (h α).imp fun _ hz => GrowthScale.JointBoxLaw.smul hz g
    refine ((S.combination_integralChange h hE a).modularAction g).unique2
      ((S.combination_integralChange hs (hE.smul l g) a).congr (controlled_approx_of_eventually_eq ?_))
    filter_upwards [S.scheme_tensor_admissible, hE.1] with p hz hu using (hz.hEquivariant _ a _ hu).symm
  · have hi' : ¬ R.UniformPrimePowerResidues fun α => g • Z α := fun h' =>
      hi (h'.of_close_laws (fun α i => (l α i).rename2 (g i)) l (GrowthScale.close_laws_renaming l g))
    rw [S.combination_eq_zero_of_not_equidist hi, S.combination_eq_zero_of_not_equidist hi', S.smul_zero4]

theorem combination_congr_of_equiv (Z Z' : σ → IntegerProcess) (a) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  by_cases hi : R.UniformPrimePowerResidues Z
  · obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
    exact (S.combination_integralChange h hE a).unique2 (S.kernel_preserves_constraint l (hE.of_small_disagreement e) (S.combination_integralChange h hE a))
  · have hi' : ¬ R.UniformPrimePowerResidues Z' := fun h' => hi (h'.of_close_laws l (loc_of_exists_level h)
      (GrowthScale.close_laws_of_small_disagreement l (loc_of_exists_level h) fun α => (e α).symm))
    rw [S.combination_eq_zero_of_not_equidist hi, S.combination_eq_zero_of_not_equidist hi']

theorem combination_update_elementary [DecidableEq σ] (Z : σ → IntegerProcess) (α γ : σ) (β χ : IntegerSequence) (a) (hNonzero : α ≠ γ)
    (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (hi : R.UniformPrimePowerResidues Z) (hβ : R.ExpBounded β) (hChi : R.ExpBounded χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.BoxLaw (β • Z α + χ • Z γ) z)
    (hl : ∀ l, level2 (fun j => a (α, j)) l ≤ level2 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
  have l' : ∀ δ i, Loc (Function.update Z α (β • Z α + χ • Z γ) δ i) := fun δ i => by
    by_cases hδ : δ = α
    · rw [hδ, Function.update_self]
      exact hs.elim fun _ hz => hz.1 () i
    · rw [Function.update_of_ne hδ]
      exact loc_of_exists_level h δ i
  have hRenamed := hE.shearMatrix (χ := χ) hNonzero hβ h0
  refine (S.kernel_preserves_constraint l' hRenamed ((S.combination_integralChange h hE a).congr (controlled_approx_of_eventually_eq ?_))).unique2
    ((S.combination_integralChange h hE a).congr (controlled_approx_of_eventually_eq ?_)) <;>
  · filter_upwards [S.scheme_tensor_admissible, hE.1, ModularEquidistribution.eventually_isUnit_mod hβ h0] with p hz hu hb
    exact (hz.shearMatrix _ a α γ _ _ hNonzero hb hu hl).symm

theorem height_combination_single_le (Z : IntegerProcess) (z) (a : Fin R.n → ℝ≥0) (h : R.BoxLaw Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ mass2 R.n S.κ a * R.budget z := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness h.1 (GrowthScale.JointBoxLaw.prime_power_equidistribution h)
  obtain ⟨x, hD, hx⟩ := S.exists_point_combination_bound (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.combination_integralChange (fun _ => ⟨z, h⟩) hE _).unique2 hx]
  refine hD.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, mass2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
