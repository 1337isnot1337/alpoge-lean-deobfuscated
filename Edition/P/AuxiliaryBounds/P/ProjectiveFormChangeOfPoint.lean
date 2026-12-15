/- Reading edition
Proves differences of distinct residue lifts are units modulo pᵏ and that the projective
form at one point is a unit multiple of the companion at another plus a multiple of the
form.
-/

module
public import P.AuxiliaryBounds.D.DecreasingProfileOverlapOrder

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Order
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem is_window_weight_cut_out {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : SupportedWeight p (ZeroEstimates.cut2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨measurable_cut_out_weight hf, ⟨B, ?_⟩⟩, fun μ hμ => by simp [cut_out_weight_apply, hμ]⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (cut_out_weight_le f μ).trans (hB μ)

theorem isDecreasingProfile_truncatedRamp {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) : IsDecreasingProfile n (prefixProfile n (a 0)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact ha.1 0
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact hB 0 μ
    · exact zero_le
  · unfold prefixProfile; split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · unfold prefixProfile; simp [show ¬ m < n by omega]

theorem isUnit_val_sub_of_ne {v w : ZMod p} (h : v ≠ w) : IsUnit ((w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n))) := by
  have hp := (Fact.out : p.Prime)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  · set x : ZMod (p ^ n) := (w.val : ZMod (p ^ n)) - (v.val : ZMod (p ^ n)) with hx
    have hCastHomEqSub : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x = w - v := by
      rw [hx, map_sub, map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hCastValEqSub : ((x.val : ℕ) : ZMod p) = w - v := by
      rw [← hCastHomEqSub, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hnd : ¬ p ∣ x.val := fun hd =>
      (sub_ne_zero.2 h.symm) (by rw [← hCastValEqSub]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm

theorem exists_projectiveForm_change {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    ∃ (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)),
      projectiveForm E₁ E₂ w = fun ω => β * projectiveCompanion E₁ E₂ v ω + χ * projectiveForm E₁ E₂ v ω := by
  rcases v with _ | v <;> rcases w with _ | w
  · exact absurd rfl hvw
  · exact ⟨1, (w.val : ZMod (p ^ n)), by funext ω; simp [projectiveForm, projectiveCompanion]⟩
  · exact ⟨1, 0, by funext ω; simp [projectiveForm, projectiveCompanion]⟩
  · have hVNeW : v ≠ w := fun h => hvw (h ▸ rfl)
    refine ⟨(isUnit_val_sub_of_ne (n := n) hVNeW).unit, 1, ?_⟩
    funext ω
    simp only [projectiveForm, projectiveCompanion, IsUnit.unit_spec]
    ring

end ZeroEstimates.Cone.Order
