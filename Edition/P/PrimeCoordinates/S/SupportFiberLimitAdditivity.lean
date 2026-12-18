/- Reading edition
Via scaled limits, supportFiberLimit is norm2-nondecreasing under DimensionPreservingMap,
preserves CancelsOnSteps, sums cancelling shifts, and splits independent sums.
-/

module

public import P.PrimeCoordinates.S.SupportFiberLimitProperties
public import P.Auxiliary.I.IndependentSupportFiltrationAdditivity
import P.PrimeCoordinates.C.ConeContinuityAndPrimePowerRounding

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels SupportFiberApproximation
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → UnitFiltration M) (s : OnePoint K)
theorem norm_support_fiber_le_of_map {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (s') :
    norm2 (supportFiberLimit p N z s) ≤ norm2 (supportFiberLimit p N (fun v => d.toFiltration3 (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.toFiltration3 (c • x) = c • d.toFiltration3 x := Filtration2.map_smul2 _ _ _
  have cont : Continuous d.toFiltration3 := (Filtration2.lipschitz_map _ (d.rank_split_eq Unit) (d.split_top Unit)).continuous
  have lim := tendsto_supportFiberLimit2 p N (fun v _ => (cont.tendsto _).comp (tendsto_rescaled_truncation p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((tendsto_rescaledTrunc_support_fiber p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := exists_rescaledTrunc_representation p N f z
  obtain ⟨D', hD'⟩ := exists_rep_of_scaled_integer_steps p N f (y := fun v => d.toFiltration3 (rescaledTrunc p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ is_integer_step_to_filtration d (isIntegerStep_smul_rescaledTrunc p f (z v))⟩
  have level := norm_support_genericFiber_le_of_map d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (pointToModel_ne_zero (invFrobenius p f s)) (pointToModel_ne_zero (invFrobenius p f s'))
  rw [hD.fib, hD'.fib, normOf_smul, normOf_smul] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (prime_pow_nnreal_ne_zero p f).bot_lt)
theorem support_fiber_cancels_on_steps {n n' : UnitFiltration M} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) :
    Filtration2.CancelsOnSteps n n' (supportFiberLimit p N z s) :=
  have hCompatClosed := hn.compatible_elements_closed
  supportFiberLimit_step_mem p N (𝒟 := {S | Filtration2.IsCellSplit n n' S}) hCompatClosed.2.1 hCompatClosed.1 hCompatClosed.2.2.2.2 (cancelsOnSteps_support_genericFiber n n' hn) hk s
private theorem support_fiber_add_discrete_shifts {n n' : UnitFiltration M} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    supportFiberLimit p N (fun v => rescaledTrunc p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • rescaledTrunc p f n) s =
      supportFiberLimit p N (fun v => rescaledTrunc p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • rescaledTrunc p f n := by
  obtain ⟨c, -, hc, hcEq⟩ := exists_cellDecomposition hn (inv_ne_zero (prime_pow_nnreal_ne_zero p f)) 0 (p ^ f * f)
  rw [inv_inv, Filtration2.translate_zero, ← smul_rescaledTrunc] at hc
  have hCompatClosed := hn.compatible_elements_closed
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • rescaledTrunc p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (prime_pow_nnreal_ne_zero p f), mul_comm]
  have int : ∀ v, IsIntegerStep ((p : ℝ≥0) ^ (f + f) • rescaledTrunc p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (isIntegerStep_smul_rescaledTrunc p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := exists_rep_of_scaled_integer_steps p N (f + f) (y := fun v => rescaledTrunc p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := exists_rep_of_scaled_integer_steps p N (f + f)
    (y := fun v => rescaledTrunc p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • rescaledTrunc p f n) fun v _ =>
      ⟨_, by rw [smul_box, mult]; exact (int v).box (c.int.smul _)⟩
  have hCancelsAll : ∀ v, Filtration2.CancelsOnSteps c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, Filtration2.smul_step_of_ne_zero (prime_pow_nnreal_ne_zero p _)]
    exact hcEq _ (rescaledTrunc_step_mem p (𝒟 := {S | Filtration2.IsCellSplit n n' S}) hCompatClosed.2.1 hCompatClosed.1 (hk _ (nodeIndex_mem N v)) f _)
  have level := support_genericFiber_box_sum c D D' (hD'.g.trans hD.g.symm) hCancelsAll (fun v => m (enumeratedNode N v))
    (fun v => by rw [hD'.z, hD.z, smul_box, mult]) _ (pointToModel_ne_zero (invFrobenius p (f + f) s))
  rw [hD.fib, hD'.fib, sum_nodeIndex N m, ← mult, ← smul_box, Nat.cast_sum, Finset.sum_div] at level
  exact smul_cancel_of_ne_zero (prime_pow_nnreal_ne_zero p _) level
theorem support_fiber_add_smul {n n' : UnitFiltration M} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    supportFiberLimit p N (fun v => z v ⊞₂ a v • n) s = supportFiberLimit p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := tendsto_supportFiberLimit2 p N
    (fun v _ => tendsto_box_add2 (tendsto_rescaled_truncation p (z v)) (tendsto_cone_smul (tendsto_floor_mul_pow_div_pow p (a v)) (tendsto_rescaled_truncation p n))) s
  have right := tendsto_box_add2 (tendsto_rescaledTrunc_support_fiber p N z s)
    (tendsto_cone_smul (tendsto_finsetSum N fun v _ => tendsto_floor_mul_pow_div_pow p (a v)) (tendsto_rescaled_truncation p n))
  exact tendsto_nhds_unique left (right.congr fun f => (support_fiber_add_discrete_shifts p N z s hn hk f _).symm)
theorem support_fiber_add_of_independent {𝒰 𝒰' : Set (UnitSubobject M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, SubmoduleModel.Generated 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, SubmoduleModel.Generated 𝒰' Unit ((z' v).step a)) :
    supportFiberLimit p N (fun v => z v ⊞₂ z' v) s = supportFiberLimit p N z s ⊞₂ supportFiberLimit p N z' s := by
  refine tendsto_nhds_unique
    (tendsto_supportFiberLimit2 p N (fun v _ => tendsto_box_add2 (tendsto_rescaled_truncation p (z v)) (tendsto_rescaled_truncation p (z' v))) s)
    ((tendsto_box_add2 (tendsto_rescaledTrunc_support_fiber p N z s) (tendsto_rescaledTrunc_support_fiber p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := exists_rescaledTrunc_representation p N f z
  obtain ⟨E', hRep⟩ := exists_rescaledTrunc_representation p N f z'
  obtain ⟨E'', hRepSum⟩ := exists_rep_of_scaled_integer_steps p N f (y := fun v => rescaledTrunc p f (z v) ⊞₂ rescaledTrunc p f (z' v)) fun v _ =>
    ⟨_, by rw [smul_box]; exact (isIntegerStep_smul_rescaledTrunc p f _).box (isIntegerStep_smul_rescaledTrunc p f _)⟩
  have hStepClosed : ∀ {𝒱 : Set (UnitSubobject M)} {y : UnitFiltration M}, (∀ a, SubmoduleModel.Generated 𝒱 Unit (y.step a)) →
      ∀ a, SubmoduleModel.Generated 𝒱 Unit (((p : ℝ≥0) ^ f • rescaledTrunc p f y).step a) := fun hy a => by
    rw [Filtration2.smul_step_of_ne_zero (prime_pow_nnreal_ne_zero p _)]
    exact rescaledTrunc_step_mem p (𝒟 := {A | SubmoduleModel.Generated _ Unit A}) (SubmoduleModel.Generated.top _) (.bot _) hy f _
  have level := LocalModels.add h E E' E'' (fun v => hE.z v ▸ hStepClosed (hz _ (nodeIndex_mem N v)))
    (fun v => hRep.z v ▸ hStepClosed (hz' _ (nodeIndex_mem N v))) ⟨hRep.g.trans hE.g.symm, hRepSum.g.trans hE.g.symm⟩
    (fun v => by rw [hRepSum.z, hE.z, hRep.z, smul_box]) _ (pointToModel_ne_zero (invFrobenius p f s))
  rw [hE.fib, hRep.fib, hRepSum.fib, ← smul_box] at level
  exact (smul_cancel_of_ne_zero (prime_pow_nnreal_ne_zero p _) level).symm
end AuxiliaryTheory.PrimeCoordinates
