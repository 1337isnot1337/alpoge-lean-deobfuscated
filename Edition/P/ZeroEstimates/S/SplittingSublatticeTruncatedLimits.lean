/- Reading edition
Expresses relative distance in a splitting sublattice as the supremum of joins with scaled
origin powers and proves that finite-distance elements approach scaled origin bounds
asymptotically.
-/

module
public import P.ZeroEstimates.S.SplittingSublatticeScaling

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SplittingSublattice
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {actionData2 : ScalarInvariantTransfer T ω f} {B : DirectSplitting T ω f}

theorem rel_eq_iSup_trunc_sup_scale (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ supportedSublattice actionData2 B ι, ∀ S' ∈ supportedSublattice actionData2 B ι,
    actionData2.Q.rel S S' = ⨆ φ : ℕ, actionData2.Q.rel (S ⊔ S' ⊔ tensorPowShift actionData2 (φ : ℝ) ((actionData2.unitSubmodule2 B).pow ι))
      (S' ⊔ tensorPowShift actionData2 (φ : ℝ) ((actionData2.unitSubmodule2 B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (actionData2.J ι S ⊔ actionData2.J ι S' ⊔ T.scale2 (φ : ℝ) (T.o.pow (ι × D)))
      (actionData2.J ι S' ⊔ T.scale2 (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (actionData2.J ι (S ⊔ S' ⊔ tensorPowShift actionData2 (φ : ℝ) ((actionData2.unitSubmodule2 B).pow ι)))
        (actionData2.J ι (S' ⊔ tensorPowShift actionData2 (φ : ℝ) ((actionData2.unitSubmodule2 B).pow ι))) := by
    intro φ
    have hu : B.Support2 (T.scale2 (φ : ℝ) (B.u ι)) := DirectSplitting.Support2.scale2 B B.u_mem_class (DirectSplitting.supported_on_u B) _
    rw [actionData2.J_sup, actionData2.J_sup, actionData2.J_sup, embed_scale_pow_eq_tensorPow_u, B.app_tensorPow_base]
    simp only [← sup_assoc]
    exact B.rel_sup_shift_u_prime (DirectSplitting.Support2.sup2 B (DirectSplitting.Support2.sup2 B hS.2 hS'.2) hu)
      (DirectSplitting.Support2.sup2 B hS'.2 hu) _
  rw [actionData2.rel_eq_scaled_rel hf S S', T.rel_span_sup_level_pow (actionData2.J ι S) hS.1 (actionData2.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  rw [actionData2.rel_eq_scaled_rel hf, key φ]

theorem tendsto_rel_scale_origin_zero (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ finiteRelSublattice actionData2 B ι, Tendsto (fun φ : ℝ =>
    actionData2.Q.rel A (tensorPowShift actionData2 (-φ) ((actionData2.unitSubmodule2 B).pow ι)) + actionData2.Q.rel (tensorPowShift actionData2 φ ((actionData2.unitSubmodule2 B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXC : actionData2.J ι A ∈ T.C (ι × D) := hA.1.1
  have hXI : B.Support2 (actionData2.J ι A) := hA.1.2
  have hZC : actionData2.J ι A ⊔ B.u' ι ∈ T.C (ι × D) := (T.C _).sup_mem hXC B.u_prime_mem_C
  have hSupMem : actionData2.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [Closed2.mem_lattice_iff_rel_ne_top hZC, ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (rel_sup_left_le3 _ _ _)
    rw [T.rel_eq_zero_of_le (le_sup_right : B.u' ι ≤ actionData2.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (rel_anti_right2 _ le_sup_left)
  have h2 : Tendsto (fun φ : ℝ => T.rel (T.scale2 φ (B.u ι)) (actionData2.J ι A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hSupMem)
      (fun _ => zero_le) (fun φ => ?_)
    show T.rel (T.scale2 φ (B.u ι)) (actionData2.J ι A) ≤ _
    calc T.rel (T.scale2 φ (B.u ι)) (actionData2.J ι A)
        = T.rel (T.scale2 φ (B.u ι) ⊔ T.scale2 0 (B.u' ι)) (actionData2.J ι A ⊔ T.scale2 0 (B.u' ι)) :=
          (B.rel_sup_shift_u_prime (DirectSplitting.Support2.scale2 B B.u_mem_class (DirectSplitting.supported_on_u B) φ) hXI 0).symm
      _ = T.rel (T.scale2 φ (B.u ι)) (actionData2.J ι A ⊔ B.u' ι) := by
          rw [Closed2.shift_zero B.u_prime_mem_C, rel_sup_eq_of_le _ le_sup_right]
      _ ≤ T.rel (T.scale2 φ (T.o.pow (ι × D))) (actionData2.J ι A ⊔ B.u' ι) := by
          apply rel_mono_left2
          rw [B.app_tensorPow_base]
          exact le_sup_left
      _ ≤ _ := le_add_self
  have h1 : Tendsto (fun φ : ℝ => T.rel (actionData2.J ι A) (T.scale2 (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := actionData2.tendsto_rel hf (fun _ : ℝ => A) (fun φ : ℝ => tensorPowShift actionData2 (-φ) ((actionData2.unitSubmodule2 B).pow ι))
    (by simpa only [embed_scale_pow_eq_tensorPow_u] using h1)
  have e2 := actionData2.tendsto_rel hf (fun φ : ℝ => tensorPowShift actionData2 φ ((actionData2.unitSubmodule2 B).pow ι)) (fun _ : ℝ => A)
    (by simpa only [embed_scale_pow_eq_tensorPow_u] using h2)
  simpa only [add_zero] using e1.add e2

end SplittingSublattice

end ZeroEstimates.Field
