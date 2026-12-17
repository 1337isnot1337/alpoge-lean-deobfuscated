/- Reading edition
Combines three linear inequalities into an explicit upper bound involving the binomial
factor m(m−1)/2, then assembles bounded logarithmic terms into the place sum estimate.
`hzBound11` carries two meanings here: a height factor bound and a coefficient sum bound.
`logAbsDiscriminant2` is a shared archive name for the log absolute discriminant.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.Vojta.B.BoundedRangeSums

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame
open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

private theorem three_step_bound_combination {V m e baseConst hBox ty Y c slope η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : slope ≤ A) (h1 : e * (V - baseConst) ≤ hBox) (h2 : hBox ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + slope * η)) :
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (baseConst + m * (m - 1) / 2 * c) + B + t := by
  have hScaledTyLe : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + slope * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have hScaledEtaLe : m * (m - 1) / 2 * (Y + c + slope * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have hMulLe := mul_le_mul_of_nonneg_left hScaledEtaLe he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem place_sum_estimate : LatticeVolumeReduction := by
  intro pl hAuxInput ch st psum ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩ ⟨c₃, t₃, hc₃⟩
  have t1 : ShiftChainCondition fun n : ℕ => Real.log n.factorial := .log_natCast (by fun_prop)
  refine ⟨fun p => c₃ p.2 * (p.2.1 * p.2.1 + 1) + ∑ s ∈ Finset.range (p.2.2.1 + 1), c₁ (p.2.1, s) +
      (2 * p.1 - 2) * p.2.2.1,
    fun p => c₂ (p.2.2.1, p.2.2.2.2, (2 * p.2.2.2.2 - 1) * (p.1 - 1)) + p.2.2.2.2 * (p.2.2.2.2 - 1) / 2 *
      ((2 * p.1 - 2) * Real.log p.2.2.1.factorial + (2 * p.1 - 2) * (p.2.2.1 * p.2.2.1)),
    .real_add (.real_add (by fun_prop) (BoundedSums.shift_chain_condition_sum_range_real (f := fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.2.1, q.2))
      (by fun_prop) (by fun_prop))) (by fun_prop),
    .real_add (by fun_prop) (.real_mul (by fun_prop) (.real_add (.real_mul (by fun_prop) (t1.comp (by fun_prop)))
      (by fun_prop))), fun g d N₀ J hg => ?_⟩
  obtain ⟨heightConstant, eA, hConstantSpec, hLogTwo⟩ := hc₃ d N₀ J
  choose coef hEvalAux7 hCoefNonneg3 hCoefBound2 using fun s => hc₁ d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), coef s := Finset.sum_nonneg fun s _ => hCoefNonneg3 s
  refine ⟨heightConstant * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), coef s + (2 * g - 2) * N₀, by simp only [eA, hEvalAux7],
    by positivity, fun m hm => ?_⟩
  obtain ⟨baseConst, eL, hleft⟩ := hc₂ N₀ m (dim g m) (by omega)
  refine ⟨baseConst + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), by rw [eL], ?_⟩
  clear eA hEvalAux7 eL hc₁ hc₂ hc₃
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη hEpsilon hmo hExistsZ
    hR hSpanEq hno
  obtain ⟨hStageInput, hStageBound⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ hEpsilon
  obtain ⟨P⟩ := pl.exists_primes_under_ker_containing_and_avoiding F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, hCQEstimate⟩ := hLogTwo F K n C hd P Y s r g n₀ n₁ b u η _ e R hStageInput hmo hgen hg h₀ h₁ hodd
    hEpsilon.rat.2 hStageBound hR
  obtain ⟨Z, hZSpec⟩ := hExistsZ _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f hSpanEq)
  obtain ⟨E', _, _, _, hExtension, hExtensionSpec⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans hExtension)
  choose ι hι using fun a : F => (hFE.trans hExtension) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, hYBound⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT hExtension hStageInput
    (fun j => hSpanEq ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have hHtNonneg : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := hEpsilon.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := hEpsilon.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have hWNonneg : 0 ≤ W := hHtNonneg.trans hW
  have x0 : 0 ≤ W + logAbsDiscriminant2 F + 1 := by positivity
  have x1 : 0 ≤ heightConstant * (d * d + 1) * (W + logAbsDiscriminant2 F + 1) := by positivity
  have hSProductNonneg := mul_nonneg hS x0
  have hGenusProductNonneg : 0 ≤ (2 * g - 2) * N₀ * (W + logAbsDiscriminant2 F + 1) := by positivity
  have hh : heightConstant * (finrank ℚ F * (finrank ℚ F * W) + ht b + logAbsDiscriminant2 F + 1) ≤ η + (heightConstant * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), coef s + (2 * g - 2) * N₀) * (W + logAbsDiscriminant2 F + 1) := by
    have hzBound11 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (logAbsDiscriminant2 F + 1) := by positivity
    have hScaledHeightLe : heightConstant * (finrank ℚ F * (finrank ℚ F * W) + ht b + logAbsDiscriminant2 F + 1) ≤ heightConstant * ((d * d + 1) * (W + logAbsDiscriminant2 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hConstantSpec
    nlinarith
  have key := hZSpec E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l hExtensionSpec
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (hCoefBound2 s F hd b r u η hη hStageInput.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine three_step_bound_combination hE (by exact_mod_cast hm) (slope := (2 * g - 2) * N₀) hη ?_ hlt key (hYBound.trans (le_of_eq (by ring)))
    have : 0 ≤ heightConstant * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' Qbar).mapMatrix ((c ν w).map ι) = (algebraMap F Qbar).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' Qbar).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have hzBound11 : coef s ≤ ∑ s ∈ Finset.range (N₀ + 1), coef s :=
      Finset.single_le_sum (fun s _ => hCoefNonneg3 s) (Finset.mem_range.2 (by omega))
    have y2 : coef s * (ht b + logAbsDiscriminant2 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), coef s) * (W + logAbsDiscriminant2 F + 1) :=
      mul_le_mul hzBound11 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (hAuxInput.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have hRLeNZero : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := hCQEstimate (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.finPow v)
    rw [hyf]
    simpa only [changeBasisFamily, Matrix.map_apply, hι] using this

end ArithmeticCore.Vojta
