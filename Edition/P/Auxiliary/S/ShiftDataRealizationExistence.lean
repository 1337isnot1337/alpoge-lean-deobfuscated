/- Reading edition
Proves 0 ≤ τ.r φ v l for ShiftData τ and builds a Realization2 as an ultrafilter
limit of finite-rank models realizing τ.r on finite label sets and bounded levels.
-/

module

public import P.Auxiliary.S.ShiftDataAndRealizations
import P.Auxiliary.D.DimensionModelsForFiniteLabelSets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

theorem r_nonneg (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  GradedRankModels.r_nonneg τ φ v l

theorem realization_nonempty : Nonempty τ.Realization2 := by
  classical
  choose M U mono level using fun p : Finset T × ℕ => GradedRankModels.exists_model_realizing_rank τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := FiniteRankModel.exists_strict_limit_rel 𝒰 (fun p => (M p).toMeasuredSystem)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (SubmoduleModel.piSub fun p => U p l),
    fun l l' h => ψ.mono (SubmoduleModel.piSub_le_iff.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← GradedRankModels.app_span, ← ψ.app_pow, GradedRankModels.span_pi_sub, GradedRankModels.pi_sub_pow]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end ShiftData

end AuxiliaryTheory
