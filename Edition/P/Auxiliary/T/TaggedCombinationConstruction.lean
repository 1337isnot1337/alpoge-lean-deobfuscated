/- Reading edition
Builds points from tagged random families, showing they satisfy integral change-of-basis
conditions with height bounded by mass times budget, and proves equivariance, reindexing,
congruence and elementary-update invariance of the combination map.
-/

module

public import P.Auxiliary.P.PrimeReductionApproximationAndLimits
public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution
import P.Auxiliary.T.TaggedZetaLimitEstimates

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
  have both := S.scheme_tensor_admissible.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact controlled_approx_of_eventually_eq (both.mono fun p hp => (zeta_zero hp.1 hp.2.1).trans (zeta_zero hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((controlled_approx_of_eventually_eq (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (controlledApprox_box ha hb)).trans
      (controlled_approx_of_eventually_eq (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((controlled_approx_of_eventually_eq (both.mono fun p hp => zeta_single hp.1 hp.2.1 q t)).trans
      (controlledApprox_tags_unit (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (controlled_approx_of_eventually_eq (both.mono fun p hp => (zeta_single hp.1 hp.2.2 q t).symm))

private theorem integralChange_smul [DecidableEq σ] {Z : σ → IntegerProcess} {E} (hE : R.PrimePowerApproximation Z E) {x : S.X} {a}
    (h : S.IntegralChangeOfBasis x fun p => S.ζ p (E p) a) (g : ProjectiveVarieties2) :
    S.IntegralChangeOfBasis (g • x) fun p => S.ζ p (fun α => rename2 (g p.1) (E p α)) a :=
  (h.modularAction g).congr (controlled_approx_of_eventually_eq ((S.scheme_tensor_admissible.and hE.1).mono fun p hp => hp.1.hEquivariant _ a (g p.1) hp.2))

theorem exists_point_single_bound {Z : IntegerProcess} {z} (h : R.BoxLaw Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.budget z ∧
    ∀ E, R.PrimePowerApproximation (fun _ : Unit => Z) E → S.IntegralChangeOfBasis x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, controlled_approx_of_same_point⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := exists_point_of_approx adm hat.1 controlled_approx_of_same_point
  obtain ⟨g, hg⟩ := GrowthScale.exists_renaming_of_close_laws hL.1 h.1 (GrowthScale.JointBoxLaw.close_laws hL h)
  refine ⟨g • x, (S.D_act_eq g x).trans_le ((S.D_le_ht rep).trans height), fun E hE => ?_⟩
  exact (S.integralChange_smul hat ⟨y, rep, controlled_approx_of_same_point⟩ g).congr (S.zeta_controlledApprox_of_tags ((hat.smul hL.1 g).of_small_disagreement hg) hE _)

private theorem exists_point_combination_bound [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.BoxLaw (Z α) (z α)) {E} (hE : R.PrimePowerApproximation Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.budget (z q.1)) ∧ S.IntegralChangeOfBasis x fun p => S.ζ p (E p) a := by
  have both := S.scheme_tensor_admissible.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, zero_reduction_rep.congr (controlled_approx_of_eventually_eq (both.mono fun p hp => (zeta_zero hp.1 hp.2).symm))⟩
    simpa using (S.D_smul_translate 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, hRep4⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.height_box_le_add x y).trans ((add_le_add hx hy).trans_eq ?_),
      (hRep4.box ry).congr (controlled_approx_of_eventually_eq (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, hRep4⟩ := S.exists_point_single_bound (h q.1) q.2
    refine ⟨t • x, ?_, ((hRep4 _ (hE.comp (only q.1))).smul t).congr (controlled_approx_of_eventually_eq (both.mono fun p hp => ?_))⟩
    · rw [S.D_smul_translate, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← zeta_single hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem loc_of_exists_level {Z : σ → IntegerProcess} (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem combination_integralChange [DecidableEq σ] {Z : σ → IntegerProcess} (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) {E} (hE : R.PrimePowerApproximation Z E) (a) :
    S.IntegralChangeOfBasis (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.exists_point_combination_bound (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hEPrime, red⟩ := good.2.choose_spec
    exact red.congr (S.zeta_controlledApprox_of_tags (rep_independent_of_decidableEq _ _ hEPrime) hE a)
  · exact absurd ⟨loc_of_exists_level h, x, E, rep_independent_of_decidableEq _ _ hE, hx⟩ good

private theorem combination_eq_zero_of_not_equidist {Z : σ → IntegerProcess} (hi : ¬ R.UniformPrimePowerResidues Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@GrowthScale.PrimePowerApproximation.modular_equidistribution _ _ _ (_) _ _ hE l)

theorem exists_comb_eq_combination [DecidableEq σ] (Z : σ → IntegerProcess) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (hi : R.UniformPrimePowerResidues Z) :
    ∃ c : GramCombination S.X (σ × Fin R.n) (blockMinGram σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
  have both := S.scheme_tensor_admissible.and hE.1
  have red := S.combination_integralChange h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (controlled_approx_of_eventually_eq (both.mono fun p hp => hp.1.add _ a b hp.2))).unique2
      ((red a).box (red b))
  · exact ((red _).congr (controlled_approx_of_eventually_eq (both.mono fun p hp => hp.1.smul _ t a hp.2))).unique2 ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendsto_scaled_inner (red b)) (tendsto_inner_zeta hE.1 a b)
theorem combination_comp_embedding (Z : σ → IntegerProcess) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z)
    (hi : R.UniformPrimePowerResidues Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
  exact ((S.combination_integralChange h hE a).congr (controlled_approx_of_eventually_eq ((S.scheme_tensor_admissible.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).unique2 (S.combination_integralChange (fun β => h (e β)) (hE.comp e) _)
theorem smul_combination (Z : σ → IntegerProcess) (g : ProjectiveVarieties2) (a) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.BoxLaw (g • Z α) z := fun α => (h α).imp fun z hz => GrowthScale.JointBoxLaw.smul hz g
  by_cases hi : R.UniformPrimePowerResidues Z
  · obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
    exact (S.integralChange_smul hE (S.combination_integralChange h hE a) g).unique2 (S.combination_integralChange h' (hE.smul (loc_of_exists_level h) g) a)
  · rw [S.combination_eq_zero_of_not_equidist hi, S.combination_eq_zero_of_not_equidist fun hi' => hi
      (hi'.of_close_laws (loc_of_exists_level h') (loc_of_exists_level h) (GrowthScale.close_laws_renaming (loc_of_exists_level h) g))]
    have zero : S.renameCone g 0 = 0 := by simpa only [MetricCone.zero_smul'] using S.renameCone_smul g 0 0
    exact Subtype.ext zero
theorem combination_congr_of_equiv (Z Z' : σ → IntegerProcess) (a) (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.ApproxEqualProcesses (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.BoxLaw (Z' α) z := fun α => (h α).imp fun z hz =>
    GrowthScale.JointBoxLaw.of_close_laws hz (fun _ => l α) (GrowthScale.close_laws_of_small_disagreement hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.UniformPrimePowerResidues Z
  · obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
    exact (S.combination_integralChange h hE a).unique2 (S.combination_integralChange h' (hE.of_small_disagreement e) a)
  · rw [S.combination_eq_zero_of_not_equidist hi, S.combination_eq_zero_of_not_equidist fun hi' => hi
      (hi'.of_close_laws l (loc_of_exists_level h) (GrowthScale.close_laws_of_small_disagreement (loc_of_exists_level h) l e).symm)]
theorem combination_update_elementary [DecidableEq σ] (Z : σ → IntegerProcess) (α γ : σ) (β χ : IntegerSequence) (a) (hNonzero : α ≠ γ)
    (h : ∀ α, ∃ z, R.BoxLaw (Z α) z) (hi : R.UniformPrimePowerResidues Z) (hβ : R.batchedBoxRep β) (hChi : R.batchedBoxRep χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.BoxLaw (β • Z α + χ • Z γ) z)
    (hl : ∀ l, level2 (fun j => a (α, j)) l ≤ level2 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness (loc_of_exists_level h) hi
  have h' : ∀ δ, ∃ z, R.BoxLaw (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.combination_integralChange h' (hE.shearMatrix hNonzero hβ h0) a).congr (controlled_approx_of_eventually_eq ?_)).unique2 (S.combination_integralChange h hE a)
  filter_upwards [S.scheme_tensor_admissible, hE.1, ModularEquidistribution.eventually_isUnit_mod hβ h0] with p hζ hu unit using hζ.shearMatrix _ a α γ _ _ hNonzero unit hu hl
theorem height_combination_single_le (Z : IntegerProcess) (z) (a : Fin R.n → ℝ≥0) (h : R.BoxLaw Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ mass2 R.n S.κ a * R.budget z := by
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness h.1 (GrowthScale.JointBoxLaw.prime_power_equidistribution h)
  obtain ⟨x, hx, red⟩ := S.exists_point_combination_bound (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.combination_integralChange (fun _ => ⟨z, h⟩) hE _).unique2 red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, mass2, Finset.sum_mul, mul_assoc]
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
