/- Reading edition
Constructs ultralimits of uniformly bounded complete valued lattices and proves that
values, relative distances and order pass to the limit, top and bottom are preserved, and
uniformly Lipschitz monotone maps descend.
-/

module

public import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness
public import P.Auxiliary.U.UltrafilterLimitsOfRealSequences
import P.Auxiliary.U.UltraproductOfValuedLatticesPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

structure CompleteValuedLattice.UltraLimit {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]
    (N : Type u) [CompleteValuedLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  bounded7 : ∀ a, val (cls a) = exists_ultrafilter_limit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), mass2 (L i) ≤ C

theorem CompleteValuedLattice.exists_ultraproduct_of_eventually_bdd {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]
    (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), mass2 (L i) ≤ C) :
    ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraLimit 𝒰 L N) := by
  let _ := UltraproductTheory.ModThreeReduction.completeValuedLattice h
  exact ⟨_, inferInstance, ⟨⟨UltraproductTheory.ModThreeReduction.weightLevelSet 𝒰 L, UltraproductTheory.ModThreeReduction.mk_surjective3,
    fun _ => rfl, C, h⟩⟩⟩

theorem CompleteValuedLattice.exists_ultraproduct_of_bdd {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]
    (C : ℝ)
    (h : ∀ i, mass2 (L i) ≤ C) : ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraLimit 𝒰 L N) :=
  CompleteValuedLattice.exists_ultraproduct_of_eventually_bdd 𝒰 L C (.of_forall h)

namespace CompleteValuedLattice.UltraLimit
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraLimit 𝒰 L N)

theorem tendsto_val_of_dist_tendsto_zero (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) := by
  obtain ⟨C, hC⟩ := U.bdd
  exact U.bounded7 a ▸ tendsto_ultrafilterLimit_of_bounded 𝒰 (hC.mono fun i hi =>
    (abs_of_nonneg (CompleteValuedLattice.val_nonneg _)).trans_le ((CompleteValuedLattice.val_le_total _).trans hi))

theorem tendsto_rel (a b : ∀ i, L i) :
    Tendsto (fun i => ValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 (ValuedLattice.rel (U.cls a) (U.cls b))) := by
  simpa only [ValuedLattice.rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.tendsto_val_of_dist_tendsto_zero a).sub (U.tendsto_val_of_dist_tendsto_zero (a ⊓ b))

theorem tendsto_dist (a b : ∀ i, L i) :
    Tendsto (fun i => ValuedLattice.dist2 (a i) (b i)) 𝒰 (𝓝 (ValuedLattice.dist2 (U.cls a) (U.cls b))) := by
  simpa only [ValuedLattice.dist2, InfHomClass.map_inf, SupHomClass.map_sup, Pi.inf_apply,
    Pi.sup_apply] using
    (U.tendsto_val_of_dist_tendsto_zero (a ⊔ b)).sub (U.tendsto_val_of_dist_tendsto_zero (a ⊓ b))

theorem class_le_iff_tendsto_rel_zero {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => ValuedLattice.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [ValuedLattice.rel_eq_zero_of_le h] using U.tendsto_rel a b,
    fun h => ValuedLattice.le_of_rel_nonpos (tendsto_nhds_unique (U.tendsto_rel a b) h).le⟩

theorem class_eq_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  ValuedLattice.eq_of_valDist_eq_zero <| tendsto_nhds_unique (U.tendsto_dist a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi, ValuedLattice.valDist_self])

theorem class_top : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem class_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
theorem tendsto_mass : Tendsto (fun i => mass2 (L i)) 𝒰 (𝓝 (mass2 N)) := by
  simpa [mass2, U.class_top] using U.tendsto_val_of_dist_tendsto_zero ⊤

theorem exists_hom_of_kernel_preserving {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N']
    (U' : CompleteValuedLattice.UltraLimit 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b : ValuedLattice.rel (U'.cls fun i => f i (a i)) (U'.cls fun i => f i (b i)) ≤
      C * ValuedLattice.rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.tendsto_rel _ _) ((U.tendsto_rel a b).const_mul C)
      (hf.mono fun i hi => by
        unfold ValuedLattice.rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, ValuedLattice.val_mono (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) : U'.cls (fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) :=
    ValuedLattice.le_of_rel_nonpos ((key a b).trans (by rw [ValuedLattice.rel_eq_zero_of_le h, mul_zero]))
  have mono : Monotone fun x => U'.cls fun i => f i (rep x i) :=
    fun y x h => le (rep y) (rep x) (by rwa [hrep, hrep])
  refine ⟨⟨_, mono⟩, fun a => le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h => ?_⟩
  simpa only [OrderHom.coe_mk, hrep, ValuedLattice.rel_eq_val_sup_sub, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end CompleteValuedLattice.UltraLimit

end AuxiliaryTheory
