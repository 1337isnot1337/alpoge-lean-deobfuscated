/- Reading edition
Produces a positive scale C so that, for an eventually prime-filtered bounded step
function, rescaling by C⁻¹ yields uniform controlled approximation along torus orbits with
error i/pʲ.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.P.PeriodicEigenboundsForGradings
public import P.CoordinateModels.G.GradingThreePointTorusApprox
public import P.CoordinateModels.I.IndicatorSpanAndScaledFloor
public import P.PrimeCoordinates.P.PrimePowerBinomialReduction
public import P.Auxiliary.E.EndomorphismImagesOfSubobjects

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.UniformScaleControl
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M}

theorem exists_scale_controlled {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.PrimeFiltrationFamily p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ j i : ℕ,
      IsEigen (N.subst_computed_inputs fun a => binomialSequence (PrimeFieldClosure p) (-1) (-1) i (scaledFloor p j a)) (C⁻¹ • y) (C⁻¹ • y) (i / (p : ℝ) ^ j) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨constC, hConstDef⟩ : ∃ constC : ℝ, constC = |c| * p + 2 * |A| * (p : ℝ) ^ (D₀ + 1) + 1 := ⟨_, rfl⟩
  have hConstPos : 0 < constC := by rw [hConstDef]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = constC := ⟨⟨constC, hConstPos.le⟩, rfl⟩
  have hCPos : 0 < C := NNReal.coe_pos.mp (hC ▸ hConstPos)
  refine ⟨C, hCPos, fun j i => ?_⟩
  have hStepScale : ∀ a, (C⁻¹ • y).step a = y.step (constC * a) := by
    intro a
    rw [Filtration2.smul_step_of_ne_zero (inv_ne_zero hCPos.ne')]
    congr 1
    rw [NNReal.coe_inv, hC, div_inv_eq_mul, mul_comm]
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp0 j
  unfold IsEigen
  intro a
  rw [hStepScale, hStepScale]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  ·
    have hφ : (N.subst_computed_inputs fun a => binomialSequence (PrimeFieldClosure p) (-1) (-1) 0 (scaledFloor p j a)) = 1 := by
      rw [show (fun a => binomialSequence (PrimeFieldClosure p) (-1) (-1) 0 (scaledFloor p j a)) =
          fun a => (((1 : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) ^ scaledFloor p j a from funext fun a => by simp [binomialSequence]]
      exact N.calc_zpow_one p j
    rw [hφ, SubmoduleModel.Sub.mapEnd_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log p i + 1 := ⟨_, rfl⟩
  have hik : i < p ^ k := hk ▸ Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt i
  have hki : p ^ (k - 1) ≤ i := by
    rw [hk, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self p hi.ne'
  have hOneLeK : 1 ≤ k := by omega
  have hpk : (p : ℝ) ^ k ≤ p * i := by
    have h : p ^ k ≤ p * i := by
      rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left p hki
    exact_mod_cast h
  by_cases hj : k + D₀ ≤ j
  ·
    obtain ⟨D, hD⟩ : ∃ D, D = j - k := ⟨_, rfl⟩
    have hJEq : j = D + k := by omega
    have hper : ApproxPrimeShift p D fun a => binomialSequence (PrimeFieldClosure p) (-1) (-1) i (scaledFloor p j a) := by
      intro b
      have hfl : scaledFloor p j (b + 1 / (p : ℝ) ^ D) = scaledFloor p j b + ((p ^ k : ℕ) : ℤ) := by
        unfold scaledFloor
        have e : (b + 1 / (p : ℝ) ^ D) * (p : ℝ) ^ j = b * (p : ℝ) ^ j + ((p ^ k : ℕ) : ℝ) := by
          rw [hJEq, pow_add]
          push_cast
          field_simp
        rw [e, Int.floor_add_natCast]
      beta_reduce
      rw [hfl]
      unfold binomialSequence
      have h := FiltrationSteps.cast_choose_add_prime_pow (PrimeFieldClosure p) p (-1 * (scaledFloor p j b + ((p ^ k : ℕ) : ℤ)) + -1) hik
      rw [show -1 * (scaledFloor p j b + ((p ^ k : ℕ) : ℤ)) + -1 + ((p ^ k : ℕ) : ℤ) = -1 * scaledFloor p j b + -1 by ring] at h
      exact h.symm
    have hPer : CountablyValued fun a => binomialSequence (PrimeFieldClosure p) (-1) (-1) i (scaledFloor p j a) :=
      (ScaledFloor.simple_scaledFloor p j).map _
    have hFp := hfp D (by omega) _ hPer hper (constC * a)
    refine hFp.trans (y.anti ?_)
    have hPrimePower : (p : ℝ) ^ j = (p : ℝ) ^ D * (p : ℝ) ^ k := by rw [hJEq, pow_add]
    have hPPowPos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos hp0 D
    have h1 : c / (p : ℝ) ^ D = c * (p : ℝ) ^ k / (p : ℝ) ^ j := by
      rw [hPrimePower]
      field_simp
    have h2 : c * (p : ℝ) ^ k ≤ constC * i := by
      have hc1 : c * (p : ℝ) ^ k ≤ |c| * (p : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      have hCMul : |c| * (p : ℝ) ^ k ≤ |c| * (p * i) := mul_le_mul_of_nonneg_left hpk (abs_nonneg c)
      have hc3 : |c| * p ≤ constC := by rw [hConstDef]; nlinarith [abs_nonneg A, pow_pos hp0 (D₀ + 1)]
      have hINonneg : (0 : ℝ) ≤ i := by positivity
      nlinarith
    have h3 : c / (p : ℝ) ^ D ≤ constC * (i / (p : ℝ) ^ j) := by
      rw [h1, mul_div_assoc']
      exact div_le_div_of_nonneg_right h2 hPowPos.le
    nlinarith
  ·
    have hjk : j ≤ (k - 1) + D₀ := by omega
    have hpj : (p : ℝ) ^ j ≤ i * (p : ℝ) ^ D₀ := by
      have h : p ^ j ≤ i * p ^ D₀ :=
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hjk).trans (by rw [pow_add]; exact Nat.mul_le_mul_right _ hki)
      exact_mod_cast h
    have hTwoALt : 2 * A < constC * (i / (p : ℝ) ^ j) := by
      have hPrimePower : (0 : ℝ) < (p : ℝ) ^ D₀ := pow_pos hp0 D₀
      have hq : (1 : ℝ) / (p : ℝ) ^ D₀ ≤ i / (p : ℝ) ^ j := by
        rw [div_le_div_iff₀ hPrimePower hPowPos]
        linarith
      have hConstDivLe : constC / (p : ℝ) ^ D₀ ≤ constC * (i / (p : ℝ) ^ j) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hq hConstPos.le
      have hCA : 2 * A < constC / (p : ℝ) ^ D₀ := by
        rw [lt_div_iff₀ hPrimePower, hConstDef, pow_succ]
        have hA : 2 * A ≤ 2 * |A| := by linarith [le_abs_self A]
        have e1 : 2 * A * (p : ℝ) ^ D₀ ≤ 2 * |A| * (p : ℝ) ^ D₀ := mul_le_mul_of_nonneg_right hA hPrimePower.le
        have e2 : 0 ≤ 2 * |A| * (p : ℝ) ^ D₀ * ((p : ℝ) - 1) :=
          mul_nonneg (mul_nonneg (by positivity) hPrimePower.le) (by linarith)
        have hCPNonneg : 0 ≤ |c| * (p : ℝ) := by positivity
        nlinarith
      linarith
    by_cases affine_height_le_projection_add_const : constC * (a - i / (p : ℝ) ^ j) < -A
    · rw [htop _ affine_height_le_projection_add_const]
      exact le_top
    · have hALt : A < constC * a := by nlinarith
      rw [hbot _ hALt, SubmoduleModel.Sub.endoMap_bot]
      exact bot_le

end ZetaTheory.ProjectiveLineShells.UniformScaleControl
