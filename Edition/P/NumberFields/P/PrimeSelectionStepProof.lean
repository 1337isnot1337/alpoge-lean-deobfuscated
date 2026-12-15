/- Reading edition
Proves the prime selection step, showing a lifted growth function yields Witt vanishing at
a suitable good prime, using the iterated growth estimate G(4bk)+1 ≤ G⁶(b) for k ≤ b.
-/

import P.NumberFields.A.AuxiliaryRelationReductionInterfaces
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.P.PrimeSelectionByParameterRescaling
import P.Arithmetic.R.RelationDegreeAndHouseBounds

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module
open ArithmeticCore.HeightElimination (logHouse)
open Fintype (card)

private theorem growth_mul_le_iterate_six {G : ℕ → ℕ} (h : ArithmeticCore.V.Vojta.Good G) {b k : ℕ} (hk : k ≤ b) :
    G (4 * b * k) + 1 ≤ G^[6] b := by
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) (h.thousand_le_iterate b)
  have hb2 : b ≤ G^[2] b := h.le_growth_iterate 2 b
  have hFourBLe : 4 * b ≤ G^[3] b := h.val_prod_le_add h4 hb2
  have hkLeIter3 : k ≤ G^[3] b := hk.trans (h.le_growth_iterate 3 b)
  have hK : 4 * b * k ≤ G^[4] b := h.val_prod_le_add hFourBLe hkLeIter3
  have hG : G (4 * b * k) ≤ G^[5] b := h.growth_le_step hK
  have h1 : 1 ≤ G^[5] b := h.up (le_trans (by norm_num) (h.thousand_le_iterate b)) (by norm_num)
  exact h.val_add_le hG h1

private theorem log_norm_zero (F : Type) [Field F] [NumberField F] : logNorm2 (0 : 𝓞 F) = 0 := by
  simp [logNorm2, ArithmeticCore.integerLogHeight]

theorem prime_selection_step : primeSelectionStep := by
  intro hS G G' hL hScale ι κ _ _ n s k hn hk
  set b := card ι + card κ + n + s + k
  obtain ⟨c, hcDef⟩ : ∃ c : ℕ, c = 4 * b := ⟨_, rfl⟩
  have hkLeB : k ≤ b := by omega
  have hc : 0 < c := by omega
  have hkLeCk : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have hbLeCk : b ≤ c * k := by rw [hcDef]; nlinarith
  have hbound : G (c * k) + 1 ≤ G' b := by
    rw [hcDef]
    exact hL.le (growth_mul_le_iterate_six hL.1 hkLeB) (by norm_num)
  set Q := G (c * k)
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hbound
  intro F _ _ J z r u g τ γ M hSmallBound hz hr hg hM hJBound2
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  obtain ⟨-, hSBound⟩ := hS F
  have hScaled := scale _ hSmallBound
  have hOneLeHeight : 1 ≤ logDegreeDiscScale (G' b) F := (hSBound _).1
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJPos : 0 < J := by linarith
  have hcR : (c : ℝ) = 4 * b := by rw [hcDef]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJLeCJ : J ≤ c * J := by nlinarith
  have hKLeB : (k : ℝ) ≤ b := Nat.cast_le.2 hkLeB
  have hkOne : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hCastMul : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  have hHeightLeCJ : parameterBound4 Q F ≤ c * J := by
    obtain ⟨-, hHeightEq, hmono⟩ := hSBound Q
    have hMonoApplied := hmono (G' b) (by omega)
    rw [hHeightEq]
    nlinarith
  obtain ⟨p, hp, σ, hSigmaSpec, hkp, hPrimeBound⟩ := hScale F ι κ n s (c * k) (c * J) (by omega) (by omega) hn (by omega)
    (by omega) hHeightLeCJ z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hkLeCk, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHouse ((r i).coeff a) := ArithmeticCore.HeightElimination.logHouse_nonneg2 _
      have h2 : (Q : ℝ) * logHouse ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans hJLeCJ)
    (fun j hj => by
      obtain ⟨hg1, hNonneg, hγ⟩ := hg j hj
      refine ⟨hg1.trans hkLeCk, fun h0 => ?_, div_nonneg hNonneg hcpos.le, ?_⟩
      · rw [h0, log_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [hCastMul]
          field_simp
        have e₂ : (g j : ℝ) * (logNorm2 (z (u j)) / (c * J)) = (g j * (logNorm2 (z (u j)) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hCastMul]
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) hJLeCJ hJPos.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hSigmaSpec, lt_of_le_of_lt hkLeCk hkp, fun P hP =>
    hPrimeBound P (ArithmeticCore.UniformSelection.Core.null_mono_of_rescale p _ n hkLeCk hcpos _ _ γ _ s hP)⟩

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
