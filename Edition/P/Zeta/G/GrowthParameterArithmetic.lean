/- Reading edition
Records a package of real-parameter inequalities. Under explicit lower and upper bounds on
G, A, ρ, o, θ, e, κ and c, it derives the numeric estimates used to choose growth
parameters.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.ConstantChoice


theorem growth_parameter_constraints {G A ρ o supportedSet θ e κ c : ℝ} (hG : 7 ≤ G) (hA : 1 ≤ A) (hALeG3 : A ≤ G) (hρ : 2 ≤ ρ)
    (hRhoLeG : ρ ≤ G) (ho : 0 < o) (hInvLe5 : G⁻¹ ≤ o) (hOLeInvRho : o ≤ ρ⁻¹) (hHundredLe9 : 100 ≤ supportedSet) (hθ : 0 < θ)
    (hThetaLeRho : θ ≤ ρ) (hNAux14 : θ ≤ 4 * supportedSet * o) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hX : e + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4) (hc : 300 ≤ c) :
    let t := G ^ 6; let r := 2 * G ^ 2; let r' := 4 * G ^ 7; let ε := (100 * G ^ 3)⁻¹
    let γ := c * supportedSet * ρ ^ 2 * o
    (A * ρ) ^ 2 / (2 * t) + (e + κ) + 8 * A * ρ * θ ≤ A * γ ∧
    r * √(2 * (e + κ)) + ε + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    (A * (ρ + θ) + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + A * θ * (20 * ρ + 10 * θ) ≤ A * γ ∧
    2 * ρ * (e + 2 * θ) ≤ γ ∧
    2 * ρ * ((ρ + θ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1)) ≤ γ := by
  intro t r r' ε γ
  have ht : t = G ^ 6 := rfl
  have hr : r = 2 * G ^ 2 := rfl
  have hr' : r' = 4 * G ^ 7 := rfl
  have hε : ε = (100 * G ^ 3)⁻¹ := rfl
  have hγ : γ = c * supportedSet * ρ ^ 2 * o := rfl
  clear_value t r r' ε γ
  subst ht hr hr' hε hγ
  have hGPos : 0 < G := by linarith
  have hAPos : 0 < A := by linarith
  have hRhoPos : 0 < ρ := by linarith
  have hConstPos : 0 < supportedSet := by linarith
  have hThetaLeG : θ ≤ G := hThetaLeRho.trans hRhoLeG
  have hTwoGPowSixPos : 0 < 2 * G ^ 6 := by have := pow_pos hGPos 6; linarith
  have h7 : 1 ≤ G ^ 7 := one_le_pow₀ (by linarith)
  have hSevenGLeGSq : 7 * G ≤ G ^ 2 := by linarith [mul_le_mul_of_nonneg_right hG hGPos.le]
  obtain ⟨u, huDef⟩ : ∃ u : ℝ, u = G⁻¹ := ⟨_, rfl⟩
  rw [← huDef] at hInvLe5
  have hu0 : 0 < u := by rw [huDef]; exact inv_pos.mpr hGPos
  have hu : G * u = 1 := by rw [huDef]; exact mul_inv_cancel₀ hGPos.ne'
  have hGUPowEqOne : ∀ n : ℕ, (G * u) ^ n = 1 := fun n => by rw [hu, one_pow]
  have hSevenULeOne : 7 * u ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hG hu0.le]
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ^ 2 ≤ u := by linarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hUCubePos : 0 < u ^ 3 := pow_pos hu0 3
  have hInvHundredGCube : (100 * G ^ 3)⁻¹ = u ^ 3 / 100 := by rw [huDef]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / 200 := ⟨_, rfl⟩
  have hDeltaEqInv : (200 * G ^ 9)⁻¹ = δ := by rw [hδ, huDef]; ring
  rw [hDeltaEqInv] at hX
  have hDeltaPos : 0 < δ := by rw [hδ]; exact div_pos (pow_pos hu0 9) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := pow_le_one₀ (n := 9) hu0.le hu1
    rw [hδ]; linarith
  have hDeltaLeUSq : δ ≤ u ^ 2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 9)
    rw [hδ]; linarith [pow_pos hu0 9]
  have hδ2 : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left hδ1 hDeltaPos.le]
  have hDeltaPowFourLeSq : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hDeltaPos.le hδ1 (by norm_num)
  have hEAddKappaNonneg : 0 ≤ e + 2 * κ := by linarith
  have hEAddKappaLeDeltaSq : e + 2 * κ ≤ δ ^ 2 := hX.trans hDeltaPowFourLeSq
  have hGDeltaEq : G * δ = u ^ 8 / 200 := by rw [hδ]; linear_combination u ^ 8 / 200 * hGUPowEqOne 1
  have hGSqDeltaEq : G ^ 2 * δ = u ^ 7 / 200 := by rw [hδ]; linear_combination u ^ 7 / 200 * hGUPowEqOne 2
  have hGSixDeltaEq : G ^ 6 * δ = u ^ 3 / 200 := by rw [hδ]; linear_combination u ^ 3 / 200 * hGUPowEqOne 6
  have hGSevenDeltaEq : G ^ 7 * δ = u ^ 2 / 200 := by rw [hδ]; linear_combination u ^ 2 / 200 * hGUPowEqOne 7
  have huSevenLeSq : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hUPowEightLeSq : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hS0 : 0 ≤ √(2 * (e + κ)) := Real.sqrt_nonneg _
  have hSqrtErrNonneg : 0 ≤ √(e + 2 * κ) := Real.sqrt_nonneg _
  have hR : √(e + 2 * κ) ≤ δ :=
    calc √(e + 2 * κ) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt hEAddKappaLeDeltaSq
      _ = δ := Real.sqrt_sq hDeltaPos.le
  have hS : √(2 * (e + κ)) ≤ 2 * δ :=
    calc √(2 * (e + κ)) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      _ = 2 * δ := Real.sqrt_sq (by linarith)
  have hFourthRootNonneg : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hEAddKappaNonneg _
  have hY : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ δ :=
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hEAddKappaNonneg hX (by norm_num)
      _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDeltaPos.le]; norm_num
  have hQ : √(4 * G ^ 7 + 1) ≤ 3 * G ^ 4 :=
    calc √(4 * G ^ 7 + 1) ≤ √((3 * G ^ 4) ^ 2) := Real.sqrt_le_sqrt (by
          linarith [mul_le_mul_of_nonneg_left hG (by linarith : (0:ℝ) ≤ G ^ 7)])
      _ = 3 * G ^ 4 := Real.sqrt_sq (by positivity)
  have hARhoSqDivLe : (A * ρ) ^ 2 / (2 * G ^ 6) ≤ u ^ 2 / 2 := by
    have hARhoLeGSq : A * ρ ≤ G * G := mul_le_mul hALeG3 hRhoLeG hRhoPos.le hGPos.le
    have h := mul_le_mul hARhoLeGSq hARhoLeGSq (mul_pos hAPos hRhoPos).le (mul_pos hGPos hGPos).le
    rw [div_le_iff₀ hTwoGPowSixPos, show u ^ 2 / 2 * (2 * G ^ 6) = G ^ 4 by
      linear_combination G ^ 4 * hGUPowEqOne 2]
    linarith
  have heAddKappaLeUSq : e + κ ≤ u ^ 2 := by linarith
  have hKappaLeUSq : κ ≤ u ^ 2 := by linarith
  have huCubeDivLeSq : u ^ 3 / 100 ≤ u ^ 2 := by linarith
  have hGSqSqrtLeUSq : 2 * G ^ 2 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2 * G ^ 2)
    linarith
  have hSqrtTermLeUSq : 2 * (4 * G ^ 7 + 1) * √(e + 2 * κ) ≤ u ^ 2 := by
    have h := mul_le_mul (show 4 * G ^ 7 + 1 ≤ 5 * G ^ 7 by linarith) hR hSqrtErrNonneg (by linarith)
    linarith
  have hGSevenSqrtLeUSq : 4 * G ^ 7 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 4 * G ^ 7 by linarith)
    linarith
  have hQuadTermLeEightUSq : (A * (ρ + θ) + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h1 : A * (ρ + θ) ≤ G * (2 * G) := mul_le_mul hALeG3 (by linarith) (by linarith) hGPos.le
    have h0 : 0 ≤ A * (ρ + θ) + 2 * G ^ 2 := by
      linarith [mul_nonneg hAPos.le (by linarith : (0:ℝ) ≤ ρ + θ), sq_nonneg G]
    have hb : A * (ρ + θ) + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ hTwoGPowSixPos, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * hGUPowEqOne 2]
    linarith
  have jComplex : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h0 : 0 ≤ ρ + θ + 2 * G ^ 2 := by linarith [sq_nonneg G]
    have hb : ρ + θ + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ hTwoGPowSixPos, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * hGUPowEqOne 2]
    linarith
  have hFourthRootLeUSq : 5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ u ^ 2 := by
    have h := mul_le_mul hQ hY hFourthRootNonneg (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 10 * G ^ 2 by positivity)
    linarith
  have hCombinedSqrtLeUSq : (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) ≤ u ^ 2 := by
    have hb : 2 * G ^ 2 + 2 * (ρ + θ) ≤ 3 * G ^ 2 := by linarith
    have h := mul_le_mul hb hS hS0 (by positivity)
    linarith
  have hTwoRhoELeUSq : 2 * ρ * e ≤ u ^ 2 := by
    have h := mul_le_mul hRhoLeG (show e ≤ δ by linarith) he hGPos.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = supportedSet * ρ ^ 2 * o := ⟨_, rfl⟩
  have hProdEqCK : c * supportedSet * ρ ^ 2 * o = c * K := by rw [hK]; ring
  rw [hInvHundredGCube, hProdEqCK]
  have hFourHundredLeProd : 400 ≤ supportedSet * ρ ^ 2 := by
    linarith [mul_le_mul hHundredLe9 (show (4:ℝ) ≤ ρ ^ 2 by linarith [mul_le_mul hρ hρ (by norm_num) hRhoPos.le]) (by norm_num) hConstPos.le]
  have hKu : 400 * u ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right hFourHundredLeProd hu0.le
    have h2 := mul_le_mul_of_nonneg_left hInvLe5 (mul_nonneg hConstPos.le (sq_nonneg ρ))
    rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hRhoThetaLe : ρ * θ ≤ 2 * K := by
    have h1 := mul_le_mul_of_nonneg_left hNAux14 hRhoPos.le
    have h2 := mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_nonneg hConstPos.le hRhoPos.le) ho.le)
    rw [hK]; linarith
  have hRhoSqThetaLe : ρ ^ 2 * θ ≤ 4 * K := by
    have h1 := mul_le_mul_of_nonneg_left hNAux14 (sq_nonneg ρ)
    rw [hK]; linarith
  have hThetaSq3 : θ ^ 2 ≤ ρ * θ := by linarith [mul_le_mul_of_nonneg_right hThetaLeRho hθ.le]
  have hRhoThetaSqLe : ρ * θ ^ 2 ≤ ρ ^ 2 * θ := by linarith [mul_le_mul_of_nonneg_left hThetaSq3 hRhoPos.le]
  have hARhoThetaLe : A * (ρ * θ) ≤ A * (2 * K) := mul_le_mul_of_nonneg_left hRhoThetaLe hAPos.le
  have hAThetaSqLe : A * θ ^ 2 ≤ A * (2 * K) := mul_le_mul_of_nonneg_left (hThetaSq3.trans hRhoThetaLe) hAPos.le
  have hAK : K ≤ A * K := by linarith [mul_le_mul_of_nonneg_right hA hK0]
  have hThreeHundredKLeCK : 300 * K ≤ c * K := mul_le_mul_of_nonneg_right hc hK0
  have hThreeHundredAKLe : 300 * (A * K) ≤ A * (c * K) := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hAPos.le hK0)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hB : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) + 4 * (u ^ 3 / 100) +
      5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1) ≤
      15 * u ^ 2 + 10 * θ * (ρ + θ + 1) := by linarith
  have hTwoRhoBLe := mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 2 * ρ)
  have hRhoUSqLeU : ρ * u ^ 2 ≤ u := by
    have h := mul_le_mul_of_nonneg_right hRhoLeG (sq_nonneg u)
    linarith [show G * u ^ 2 = u by linear_combination u * hu]
  linarith

end ZetaTheory.ScalarExtensionEquiv.ConstantChoice
