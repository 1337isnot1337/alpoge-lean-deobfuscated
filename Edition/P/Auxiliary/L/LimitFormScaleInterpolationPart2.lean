/- Reading edition
Bounds a rescaled matrix rank by interpolating between limit forms at two scales, using a
Hölder-type exponent ratio and the difference caused by appending identity columns.
-/

module

public import P.Auxiliary.L.LimitFormProductAndRowDominancePart2
import P.Auxiliary.A.AmplificationBoundLimitPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

open BlockCalculus in
theorem identity_column_gain_interpolation (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)] (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, Compatibility (𝒜 σ)}
    (hu : VanishingRadius 𝒰 u) {c₀ : C} (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).IsBasis2) {h s : ℝ} (hh : 0 < h) (hs : h < s)
    {DetBound project2 : TaggedMatrixRank C Unit} (poly7 : ConvergesToForm F 𝒰 h u (fun _ σ => Compatibility.basis2 (𝒜 σ)) DetBound)
    (hReduce6 : ConvergesToForm F 𝒰 s u (fun _ σ => Compatibility.basis2 (𝒜 σ)) project2)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ project2.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((DetBound.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          DetBound.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 : 0 < s := hh.trans hs
  have hD := DetBound.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
    (Matrix.fromRows 1 0) (by rintro (i | i) j hq <;> simp_all [Matrix.one_apply])
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hD
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [Real.zero_rpow (sub_pos.2 ((div_lt_one hs0).2 hs)).ne']
  refine le_of_forall_gt2 (div_pos hh hs0) fun p hp => ?_
  have hp0 : 0 < p := (sub_nonneg.2 (NNReal.coe_le_coe.2 hD)).trans_lt hp
  refine le_of_bound_limit (limitValue := DetBound.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0
    (Nat.cast_pos.2 Fintype.card_pos) hp0 fun n => ?_
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).radius2) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i _ => hu (a i).c
  have hG := (hR.const_mul Real.pi).const_add s
  rw [mul_zero, add_zero] at hG
  have hLocalBase := poly7 (fun _ : ρ => ⟨(), 0⟩) a v
  have hLocalExt := poly7 (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have hScaledAux := hReduce6 (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have e (x : ℝ) : s * (h / s * x) = h * x := by field_simp
  simp only [mul_zero, neg_zero, e] at hLocalBase hLocalExt hScaledAux
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    ((tendsto_const_nhds.div hG hs0.ne').rexp)) (tendsto_bound hh hs0 _ p n hR hG hScaledAux hLocalBase) ?_
  filter_upwards [hA, h₀, (hLocalExt.sub hLocalBase).eventually (gt_mem_nhds hp)] with σ hA h₀ hY
  exact exp_le_bound_of_family F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => Compatibility.radius_nonneg _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).radius2) (fun i _ => Compatibility.radius_nonneg _)
      (mem_univ i))
    le_rfl hp0 rfl rfl (by rintro (i | i); exacts [Compatibility.Reaches.refl2 _, h₀.2.up (mul_zero h).ge])
    (sub_lt_iff_lt_add'.1 hY).le n

end AuxiliaryTheory.PlanarValuation
