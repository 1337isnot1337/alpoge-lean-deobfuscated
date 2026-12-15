/- Reading edition
Shows that every structure admits charts whose field ranges equal subfield closures
adjoining any finite set, and that these charts satisfy the derivation compatibility,
using that the generators adjoin everything.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.A.AnalyticTaylorDeformation
import P.Hypersurfaces.A.AnalyticFlowsFromAlgebraDerivations

set_option autoImplicit false

open Metric SmoothHypersurfaces2.AnalyticDerivationFlows

theorem ProjectiveVarieties2.exists_field_chart_realization : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.LocalAnalyticChartExists := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ
  have top : Algebra.adjoin k (Set.range y) = ⊤ := Subalgebra.map_injective (f := A.val) Subtype.val_injective (by
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    exact hr.gen.symm)
  choose c₀ B₀ hBNonneg14 d using fun j => all (δ j) top
  have hSumNonneg : 0 ≤ ∑ j, B₀ j := Finset.sum_nonneg fun j _ => (hBNonneg14 j).le
  have d' := fun j i => (d j i).mono (Finset.single_le_sum (f := c₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    (Finset.single_le_sum (fun j _ => (hBNonneg14 j).le) (Finset.mem_univ j))
  obtain ⟨B, c, hBSpec, h⟩ := ProjectiveVarieties2.AnalyticTaylorDeformation.exists_holomorphic_family_of_derivations (S := HasDegreeAndCoeffBound k y) (fun j _ _ _ h => h.shiftDerivation hSumNonneg (d' j)) hSumNonneg (fun i => by simpa using (HasDegreeAndCoeffBound.const7 (k := k) (y := y) 1).var i)
    (fun φ R r l _ _ _ h => h.val φ r l) top (τ := τ) fun i j => Subtype.ext ((hδ i _).trans ((hb.dual i j).trans (by split_ifs <;> rfl)))
  refine ⟨B, c, hBSpec, fun φ R r l => ?_⟩
  obtain ⟨Φ, a, z, b⟩ := h φ R r l
  have e : ∀ w ∈ ball (fun i => φ (τ i)) (B * R ^ c)⁻¹, (w - fun i => φ (τ i)) ∈ ball (0 : Fin p → ℂ) (B * R ^ c)⁻¹ := fun w q =>
    mem_ball_zero_iff.2 (mem_ball_iff_norm.1 q)
  refine ⟨fun w => Φ (w - fun i => φ (τ i)), ⟨isOpen_ball, fun x w q => ?_, fun w q i => ((b _ (e w q)).1 i).trans (add_sub_cancel _ _)⟩,
    (congrArg Φ (sub_self _)).trans z, fun w q => (b _ (e w q)).2⟩
  exact AnalyticAt.comp (f := fun w => w - fun i => φ (τ i)) (a x _ (e w q)) (analyticAt_id.sub analyticAt_const)
