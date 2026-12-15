/- Reading edition
Shows that jointly nondegenerate modular coordinate families are mutually independent,
then bounds a norm quantity for the sum of two realized families and a weighted row
mixture by 10 s0 √(|σ| z).
-/

module

public import P.ZeroEstimates.F.FactorizedApproximantNormBounds
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimates

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ConeTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → RectangleRepresentation g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem mutually_indep_of_nondegenerate2 {X : ∀ α, SampleDomain → ZMod (q α)} (hU : Uniform2 fun ω α => X α ω) : mutuallyIndep X := by
  refine ⟨fun α => (nondegenerate_component3 hU α).1, fun c => ?_⟩
  have h1 : prob (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, prob (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(nondegenerate_component3 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

theorem norm_weighted_box_add_mix_rows_le (ST : FactorizationScaleData w sc g S hi q J P s cS)
    (hImported4 : ∀ α, (S α).ImportedBelow (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hSZeroLe : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, SampleDomain → ZMod (ST.hU2 α)) (hU : Uniform2 fun ω α => U α ω)
    (Y : ∀ α, SampleDomain → ZMod (ST.D α * ST.h ^ 2)) (hY : Uniform2 fun ω α => Y α ω)
    (Z : SampleDomain → ∀ α, ZMod (q α)) (hDataZ : Uniform2 Z) :
    norm2 ((w.weightedVanishingSum ST.ballData (fun α => (s α).toNNReal) U ⊞₂ w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) Y) ⊞₂
            mixRows w.A.toEquivariantModel (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := exists_pair_norm_bounds ST hImported4 hf hP hσ hs hs₀ hSZeroLe hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hSPrimeDef
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : Uniform2 fun ω α => (fun α ω => Z ω α) α ω := hDataZ
  have hI : mutuallyIndep (fun α ω => Z ω α) := mutually_indep_of_nondegenerate2 hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (nondegenerate_component3 hZ' α).1
  have hNormFromZeroSqBound : norm2 (mixRows w.A.toEquivariantModel (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← inner_self, gram_weighted_combinations_eq w.A.toEquivariantModel ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = Real.log (q α) := by
            rw [(nondegenerate_component3 hZ' α).H, ZMod.card]
          have hHNonneg : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact Real.log_natCast_nonneg _
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) hHNonneg (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : norm2 (mixRows w.A.toEquivariantModel (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc norm2 (mixRows w.A.toEquivariantModel (fun α ω => Z ω α) s')
        = √(norm2 (mixRows w.A.toEquivariantModel (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt hNormFromZeroSqBound
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have hSqrtTwoCardZLe : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have hScaledSqrtTwoCardZLe : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left hSqrtTwoCardZLe s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ norm2 (w.weightedVanishingSum ST.ballData s' U ⊞₂ w.weightedVanishingSum ST.excluded s' Y) + norm2 (mixRows w.A.toEquivariantModel (fun α ω => Z ω α) s') :=
        AuxiliaryTheory.PrimeCoordinates.LevelStepLifting.norm_box_le_add _ _
    _ ≤ (norm2 (w.weightedVanishingSum ST.ballData s' U) + norm2 (w.weightedVanishingSum ST.excluded s' Y)) + norm2 (mixRows w.A.toEquivariantModel (fun α ω => Z ω α) s') := by
        gcongr; exact AuxiliaryTheory.PrimeCoordinates.LevelStepLifting.norm_box_le_add _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end ZeroEstimates
