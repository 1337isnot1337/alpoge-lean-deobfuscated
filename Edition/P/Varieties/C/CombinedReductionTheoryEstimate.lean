/- Reading edition
Combines monotone computable majorants, transform height estimates, small transforms,
bounded denominators and denominator clearing to establish the final reduction estimate
for forms over number fields.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.M.ModelHeightBoundAssembly

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial NumberField Module
open SmoothHypersurfaces2 (IntegralSize Size2)
open SmoothHypersurfaces2.Vojta (rowSchedule)

theorem combined_reduction_estimate : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant → CoefficientSizeTransport → ReducedFormExists → IntegralConjugatorBound → ConjugatorDenominatorClearing2 → IntegralReducedFormExists := by
  rintro o e cm ⟨growthG, hGComputable, h4⟩ ⟨G₂, hG2Comp, h2⟩ ⟨G₃, hG3Comp, h3⟩ ⟨G₁, hG1Comp, h1⟩
  have hOAux := o.linearSubst4
  obtain ⟨g₁, hg1Comp, hg1Mono, le⟩ := cm G₁ hG1Comp
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.addClosure _ _).2 a b).1
  have hSumComp : Computable fun σ => growthG σ + g₁ σ + G₃ σ + G₂ σ + σ + 2 := ad (ad (ad (ad (ad hGComputable hg1Comp) hG3Comp) hG2Comp) Computable.id) (Computable.const 2)
  refine ⟨G₁, hG1Comp, _, ((e.addClosure _ _).2 hSumComp hSumComp).2.1, ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF hb M H hM H1 hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have hDiscrLe : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 σ s N n d a b K F hσ ha hF M H hM H1 hG ge
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at hDiscrLe hH hg ⊢
  have B := fun c c' k => e.heightBound19 c c' _ (finrank ℚ K) k X X r1 hH
  have hRowOneLe : ∀ c, 1 ≤ rowSchedule c (finrank ℚ K) X := fun c => hH.trans (B c 0 0).1
  have hRowNonneg : ∀ c, 0 ≤ rowSchedule c (finrank ℚ K) X := fun c => zero_le_one.trans (hRowOneLe c)
  have hRowMono : ∀ c c', c ≤ c' → rowSchedule c (finrank ℚ K) X ≤ rowSchedule c' (finrank ℚ K) X := fun c c' l => (B c c' 0).2.2.1 l le_rfl le_rfl
  have hRowAux := fun c c' => ((B c c' 1).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨D, hDPos, hGraded, io⟩ := h3 σ s N n d a b K F hσ ha hF hb M g _ (hRowOneLe _) hG hg
  obtain ⟨γ, t, t0, t1, hGammaAux, hγ⟩ := h1 N N le_rfl K M D g hDPos io
  refine ⟨g * γ, t, t0, t1, hGammaAux, fun α => ?_⟩
  have hF' := (((o.combineInputs s N n d a b K F).1 hF).1 g).1
  replace hGraded := hGraded.trans (hRowAux _ _)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hDPos
  have hMulBound := (mul_le_mul hGraded (hDiscrLe.trans (B 0 0 0).1) (abs_nonneg _) (hRowNonneg _)).trans (B _ 0 0).2.2.2.1
  have hChainBound := ((e.heightBound19 (G₁ N) (g₁ σ) _ _ 0 _ _ r1 (one_le_mul_of_one_le_of_one_le D1 a2)).2.2.1 ((le N).trans (hg1Mono (by omega))) le_rfl hMulBound).trans (hRowAux _ _)
  have q := (h4 σ s N n d a b K _ hσ ha hF' _ (hRowOneLe _)).1 ((D : K) • γ.val) (fun α => BoundedIntegral.mono (hg α) (hRowMono _ _ (by omega))) (fun i j => BoundedIntegral.mono (hγ i j) hChainBound) α
  replace q := BoundedIntegral.mono q ((mul_le_mul (B 0 0 _).2.1 (B _ 0 _).2.2.2.2.1 (pow_nonneg (hRowNonneg _) _) (hRowNonneg _)).trans (B _ _ 0).2.2.2.1)
  rw [((hOAux s N K _).2.2.2.1 d hF'.isMultihomogeneous_action).2.1, (hOAux s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  have n1 : (s + 1) * d ≤ (σ + 1) * σ := Nat.mul_le_mul (by omega) (by omega)
  have hQuadIneq : ∀ A, 2 * A + 4 + (σ + 1) * σ ≤ (A + σ + 2) * (A + σ + 2) := fun A => by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * σ)]
  have hGrowthApply := hQuadIneq (growthG σ + g₁ σ + G₃ σ + G₂ σ)
  refine ⟨⟨_, pow_pos hDPos _, ?_, q.1⟩, fun ι => le_trans ?_ ((q.2 ι).trans (hRowMono _ _ (le_trans (by omega) hGrowthApply)))⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ D.cast_nonneg hGraded _).trans ((B _ 0 _).2.2.2.2.1.trans (hRowMono _ _ (le_trans (by omega) hGrowthApply)))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos hDPos _))

end ProjectiveVarieties2.E
