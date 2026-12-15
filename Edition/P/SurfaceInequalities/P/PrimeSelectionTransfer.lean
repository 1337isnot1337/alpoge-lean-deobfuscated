/- Reading edition
Proves multiplicative functions respect powers and scalar multiples in the cone metric,
that trace polynomials commute with scalars, and assembles a transfer step to prime
selection.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.PrimeSelectionTransfer

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mult_pow_succ (v : k → ℝ) (hm : ∀ a a', v (a * a') = v a * v a') (a : k) (n : ℕ) :
    v (a ^ (n + 1)) = v a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hm, ih]; ring

theorem translate_witt_smul (X : Frame k K) (hx : Transcendental k X.x) (ψ : K) (c : k)
    (h1 : TracePolyRepresents X ψ) (h2 : TracePolyRepresents X (c • ψ)) : translateWitt X (c • ψ) = C c * translateWitt X ψ := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k X.x) : k[X] → k⟮X.x⟯) := by
    intro p q hpq
    have h := congrArg (algebraMap k⟮X.x⟯ K) hpq
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at h
    exact (transcendental_iff_injective.mp hx) h
  apply hinj
  rw [h2, map_mul, aeval_C, h1, LinearMap.map_smul_of_tower, Algebra.smul_def]

theorem coneMetric_C_mul (v : k → ℝ) (hWitness : ∀ a, 0 ≤ v a) (hm : ∀ a a', v (a * a') = v a * v a')
    (a : k) (p : k[X]) (c : k) (ρ : ℝ) : taylorGaussNorm v (C a * p) c ρ = v a * taylorGaussNorm v p c ρ := by
  unfold taylorGaussNorm
  rw [Real.mul_iSup_of_nonneg (hWitness a)]
  congr 1
  ext j
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, hm, mul_assoc]

theorem gauss_norm_nonneg2 (v : k → ℝ) (hWitness : ∀ a, 0 ≤ v a) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ taylorGaussNorm v p c ρ :=
  Real.iSup_nonneg fun j => mul_nonneg (hWitness _) (pow_nonneg hρ j)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.PrimeSelectionTransfer

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial PrimeSelectionTransfer
open scoped NNReal Classical

theorem norm_homogeneity_reduction : NormHomogeneityReduction := by
  intro hO hF k K _ _ _ _ X s b hb v hWitness _ hm w φ hφ a
  have hx : Transcendental k X.x := (hO k K X s b hb).1
  have hfac : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ →
      (0 ≤ ⨆ i : Fin (indexWeight X), taylorGaussNorm v (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) ∧
      (⨆ i : Fin (indexWeight X), taylorGaussNorm v (translateWitt X ((a • φ * exists_conjugating X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) =
        v a * ⨆ i : Fin (indexWeight X), taylorGaussNorm v (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ)) := by
    intro c ρ hρ
    refine ⟨Real.iSup_nonneg fun i => Real.rpow_nonneg (gauss_norm_nonneg2 v hWitness _ c hρ) _, ?_⟩
    rw [Real.mul_iSup_of_nonneg (hWitness a)]
    congr 1
    ext i
    have hSmulPow : (a • φ * exists_conjugating X b ^ w) ^ (i.1 + 1) = a ^ (i.1 + 1) • (φ * exists_conjugating X b ^ w) ^ (i.1 + 1) := by
      rw [smul_mul_assoc, _root_.smul_pow]
    have h1 := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have h2 := (hF k K X s b hb w (a • φ) ((X.R w 0).smul_mem a hφ) (i.1 + 1)).1
    rw [hSmulPow] at h2 ⊢
    rw [translate_witt_smul X hx _ _ h1 h2, coneMetric_C_mul v hWitness hm, mult_pow_succ v hm,
      Real.mul_rpow (pow_nonneg (hWitness a) _) (gauss_norm_nonneg2 v hWitness _ c hρ)]
    congr 1
    have he : (1 / (i.1 + 1 : ℝ)) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [he, Real.pow_rpow_inv_natCast (hWitness a) (Nat.succ_ne_zero _)]
  have hq : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ (ρ / ∏ j, max ρ (v (c - b j))) ^ w := fun c ρ hρ =>
    pow_nonneg (div_nonneg hρ (Finset.prod_nonneg fun j _ => le_max_of_le_left hρ)) w
  have hgs : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ auxiliaryImage v X b w φ c ρ ∧ auxiliaryImage v X b w (a • φ) c ρ = v a * auxiliaryImage v X b w φ c ρ := by
    intro c ρ hρ
    unfold auxiliaryImage
    refine ⟨mul_nonneg (hfac c ρ hρ).1 (hq c ρ hρ), ?_⟩
    rw [(hfac c ρ hρ).2, mul_assoc]
  refine ⟨hgs, Real.iSup_nonneg fun π => (hgs _ _ (hWitness _)).1, ?_⟩
  unfold maxPairwiseEqualityExponent
  rw [Real.mul_iSup_of_nonneg (hWitness a)]
  congr 1
  ext π
  exact (hgs _ _ (hWitness _)).2

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
