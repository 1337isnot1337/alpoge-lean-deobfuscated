/- Reading edition
Shows the twisted action of the derivation f·D has a local symbol given by Laurent
coefficients of f·dz at each place, then packages these into an orbit index statement.
-/

import P.Arithmetic.L.LinearLaurentCoefficientMaps

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical

namespace LocalCoefficients

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem symbol (hL : FunctionFieldInputs) (hC : LaurentExpansionAxioms) (hA : DerivationLiftAxioms) (hO : DerivationPoleBounds) (X : Frame k F) (n : ℤ)
    (z : Place5 k F → F) (hz : ∀ P : Place5 k F, P.order3 (z P) = 1) (Y : Scheme2 k F (Place5 k F))
    (hc : ∀ P i q, Y.c P i q = differentialCoeff X n (z P) P i q) (ht : ∀ P i, Y.t P i = z P ^ i * X.D (z P) ^ n)
    (f : F) : ∃ T : End k F, (∀ q, T q = weightedLieDerivative X n (scaledDerivation2 X f) q) ∧
      Y.LocalCompatibility n T fun P i => P.laurentCoeff (z P) i (f * X.D (z P)) := by
  obtain ⟨hlift, hLiftSpec⟩ := (hA k F X).2.1 f
  obtain ⟨-, hP⟩ := hO k F X 0 (scaledDerivation2 X f) hlift
  have hG : ∀ P i g, Y.G P i g ↔ P.OrderAtLeast3 (i - n * X.K P) g := fun P i g => by
    simp only [Scheme2.G, hc]
    exact coeffs_vanish_iff_orderGe hC X n (hz P) i g
  have hα : ∀ P i, P.laurentCoeff (z P) i (f * X.D (z P)) = differentialCoeff X (-1) (z P) P i f := fun P i => by
    simp only [differentialCoeff, zpow_neg_one, div_inv_eq_mul]
  have hB := finite_poles_of_normalized_differential hL hC X z hz (-1) f
  simp only [zpow_neg_one, div_inv_eq_mul, ← hLiftSpec] at hB
  set N := 1 + ∑ P ∈ hB.toFinset, (-(P.order3 (scaledDerivation2 X f (z P)))).toNat with hNSpec
  have hN : ∀ P : Place5 k F, P.OrderAtLeast3 (1 - N) (scaledDerivation2 X f (z P)) := fun P => by
    by_cases h : P.OrderAtLeast3 0 (scaledDerivation2 X f (z P))
    · exact h.imp_right fun h' => le_trans (by omega) h'
    · have h1 : (-(P.order3 (scaledDerivation2 X f (z P)))).toNat ≤ ∑ P ∈ hB.toFinset, (-(P.order3 (scaledDerivation2 X f (z P)))).toNat :=
        Finset.single_le_sum (f := fun P => (-(P.order3 (scaledDerivation2 X f (z P)))).toNat) (fun _ _ => Nat.zero_le _)
          (hB.mem_toFinset.2 h)
      have h2 := Int.self_le_toNat (-(P.order3 (scaledDerivation2 X f (z P))))
      right
      omega
  let T : End k F :=
    { toFun := weightedLieDerivative X n (scaledDerivation2 X f)
      map_add' := fun a b => by simp only [weightedLieDerivative, map_add]; ring
      map_smul' := fun c a => by
        simp only [weightedLieDerivative, hLiftSpec, RingHom.id_apply, Algebra.smul_def]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
        ring }
  refine ⟨T, fun q => rfl, ⟨⟨hB.toFinset, N, fun P i g hg => ?_, fun P index g hg => ?_⟩, fun P j l => ?_, ?_⟩⟩
  · obtain ⟨h2, -⟩ := hP P (z P) (hz P)
    rw [hG] at hg ⊢
    rw [show i - (N : ℤ) - n * X.K P = i - n * X.K P - N by ring]
    exact (h2 N (hN P) _ g hg).2 n
  · obtain ⟨-, h3, -⟩ := hP P (z P) (hz P)
    have hNodeZero : P.OrderAtLeast3 0 (scaledDerivation2 X f (z P)) := by simpa using index
    rw [hG, zero_sub] at hg ⊢
    exact (h3 hNodeZero g).2 n hg
  · obtain ⟨-, -, -, h5⟩ := hP P (z P) (hz P)
    simp only [Scheme2.m, hc, ht]
    show differentialCoeff X n (z P) P j (weightedLieDerivative X n (scaledDerivation2 X f) _) = _
    rw [h5, hLiftSpec]
  · simpa only [hα] using coeff_support_finite hL hC X z hz (-1) f

end LocalCoefficients

theorem node_derivation_symbol : FrameRealizationStep := by
  intro hL hC hA hO k F _ _ _ _ X n z hz
  let Y : Scheme2 k F (Place5 k F) :=
    { c := fun P i => LocalCoefficients.coeffLinearMap hC X n (hz P) i
      t := fun P i => z P ^ i * X.D (z P) ^ n
      fin := fun q => LocalCoefficients.coeff_support_finite hL hC X z hz n q
      dual := fun P i j => LocalCoefficients.differential_coeff_monomial hC X n (hz P) i j }
  have hG : ∀ P i q, Y.G P i q ↔ P.OrderAtLeast3 (i - n * X.K P) q := fun P i q =>
    LocalCoefficients.coeffs_vanish_iff_orderGe hC X n (hz P) i q
  refine ⟨Y, fun _ _ _ => rfl, hG, fun Q v => ?_,
    LocalCoefficients.symbol hL hC hA hO X n z hz Y (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨q, hq⟩ := LocalCoefficients.approx hL hC X n z hz Q v
  exact ⟨q, fun y hy => by rw [Scheme2.polarPart_apply]; exact hq y hy⟩

end ArithmeticCore.ValuedFunctionFields.Conjugation
