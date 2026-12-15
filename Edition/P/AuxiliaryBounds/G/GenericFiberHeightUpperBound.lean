/- Reading edition
Bounds the height of the generic fibre by the sum of component heights plus logarithmic
error terms, assuming components are sandwiched between translates of a finite point.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem height_generic_fiber_le_sum (w : Setup2 L) {k : ℕ} (hk : 1 ≤ k) (E : w.ExpansionData k)
    (h₀ : E.IsAdapted (0, 1)) {u : w.W.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (hFinite32 : w.isFiniteBasic u) (hu : IsBoundedBy u R)
    (hlo : ∀ v a, (u.translate2 (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.translate2 (ρ : ℝ)).step a) :
    w.negativeDegreeIntegral (E.eval2 (0, 1)) ≤ ∑ v, w.negativeDegreeIntegral (E.z v) + w.supportedSet * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      w.supportedSet * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have hRNonneg : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have hTopEqBot : (⊤ : w.W.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := w.W.mass
    simp only [FiniteRankModel.mass2, mass2, hTopEqBot, CompleteValuedLattice.val_bot, FiniteRankModel.dim_bot] at hm1
    norm_num at hm1
  have hOneLeRho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hRhoPos : (0 : ℝ) < ρ := by linarith
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hValNonneg : (0 : ℝ) ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ hRhoPos] at this
    linarith
  have hCRhoLt : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg hRNonneg hRhoPos.le)
    have h2 : (c : ℝ) < R / ρ + 1 := this
    have h3 : (c : ℝ) * ρ < (R / ρ + 1) * ρ := mul_lt_mul_of_pos_right h2 hRhoPos
    rwa [add_mul, div_mul_cancel₀ R hRhoPos.ne', one_mul] at h3
  have hW : w.StepSandwich E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij => u.anti (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right this hRhoPos.le)
      word := fun j => hFinite32.2 _
      pos := fun _ => hρ
      le := fun v j => by
        have h := hlo v ((j : ℝ) * ρ)
        simp only [Filtration2.step_translate] at h
        have e : ((j + 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - -(ρ : ℝ) := by push_cast; ring
        simpa only [e] using h
      ge := fun v j => by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [Filtration2.step_translate] at h
        have e : ((j - 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - (ρ : ℝ) := by push_cast; ring
        simpa only [e] using h }
  have hm : ∀ v, LocalModels.IsIntegerStep (E.z v) ((c + 1) * (fun _ : Fin k => ρ) v) := by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [Filtration2.step_translate] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [Filtration2.step_translate] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith
  have key := w.reduction8.towerSpan E hk h₀ (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) hW (c + 1) hm
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp [Finset.sum_const, Finset.card_univ]
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := Real.log_nonneg (by nlinarith)
  have hLogMulAssoc : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [hLogMulAssoc]
  have hScaledCeilLe : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have h3 : w.supportedSet * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ) ≤
      w.supportedSet * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
    calc w.supportedSet * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ)
        = w.supportedSet * (((((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ)) * Real.log (24 * k * ρ)) := by ring
      _ ≤ w.supportedSet * (((k : ℝ) * (R + 4 * ρ)) * Real.log (24 * k * ρ)) := by gcongr
      _ = w.supportedSet * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by ring
  linarith

end ZeroEstimates.Field.Quantitative2
