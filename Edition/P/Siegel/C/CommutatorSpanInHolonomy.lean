/- Reading edition
Proves that the real span of commutators of a rational matrix set, complexified, lies in
any complex Lie subalgebra satisfying arithmetic conjugation invariance and commutator
span hypotheses.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

theorem algebraic_size_bounds_holds2 : hMulLe17 := by
  intro g Γ 𝔥 N hLie hΓ hN z hz
  set ι : MatrixFamily g ℝ →ₐ[ℝ] MatrixFamily g ℂ := Complex.ofRealAm.mapMatrix
  have hIotaMap : ∀ x : MatrixFamily g ℝ, ι x = x.map ofReal := fun x => rfl
  have hgen : ∀ a ∈ N, ∀ b ∈ norm2 𝔥,
      a.map (Rat.cast : ℚ → ℂ) * b - b * a.map (Rat.cast : ℚ → ℂ) ∈ 𝔥 := by
    intro a ha b hb
    obtain ⟨s, c, hs, hc⟩ := hN a ha
    rw [hc b]
    exact Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ (hΓ γ (hs γ hγ) b hb)
  have hCommutatorMem : ∀ x ∈ realSpan2 N, ∀ b ∈ norm2 𝔥, ι x * b - b * ι x ∈ 𝔥 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have hcast : ι (a.map (Rat.cast : ℚ → ℝ)) = a.map (Rat.cast : ℚ → ℂ) := by
        ext i j
        simp [hIotaMap]
      rw [hcast]
      exact hgen a ha
    | zero =>
      intro b _
      simp
    | add x y _ _ hx hy =>
      intro b hb
      rw [map_add, add_mul, mul_add]
      convert add_mem (hx b hb) (hy b hb) using 1
      abel
    | smul r x _ hx =>
      intro b hb
      rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_of_tower_mem _ r (hx b hb)
  have hImageMem : ∀ x ∈ realSpan2 N, ι x ∈ norm2 𝔥 := by
    intro x hx a ha
    exact hCommutatorMem x hx a fun c hc => hLie a ha c hc
  rw [← hIotaMap]
  unfold minimalBreakpoints at hz
  induction hz using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    rw [map_sub, map_mul, map_mul]
    exact hCommutatorMem x hx _ (hImageMem y hy)
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [map_add]
    exact add_mem h1 h2
  | smul r _ _ h =>
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ r h

end Siegel2.AnalyticUniformization
