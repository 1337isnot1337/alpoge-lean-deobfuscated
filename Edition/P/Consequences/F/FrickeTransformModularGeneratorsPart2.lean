/- Reading edition
Uses Fricke invariance and matrix reduction modulo p to derive the transformation laws
under the modular generators S and T for a transformed polynomial family.
-/

module
public import P.Consequences.P.PartialFourierModularTransformationsPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma det_modular_reduction_eq_one (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2] at h
  simpa [RingHom.mapMatrix_apply] using h.symm

private lemma map_zmod_mul_adjugate_eq_one (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate = 1 := by
  rw [mul_adjugate, det_modular_reduction_eq_one, one_smul]

private lemma adjugate_mul_map_zmod_eq_one (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [adjugate_mul, det_modular_reduction_eq_one, one_smul]

private def slToZModGL (g : SL(2, ℤ)) : GL (Fin 2) (ZMod p) :=
  ⟨g.1.map ((↑) : ℤ → ZMod p), (g.1.map ((↑) : ℤ → ZMod p)).adjugate,
    map_zmod_mul_adjugate_eq_one g, adjugate_mul_map_zmod_eq_one g⟩

private lemma fricke_transform_by_adjugate (hW : frickeInvariance) (i : Fin 3) (g : SL(2, ℤ)) (u : Fin 2 → ZMod p)
    (τ : ℍ) :
    frickeFunction i p u (g • τ) =
      frickeFunction i p ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ := by
  have h := hW i p g ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ
  rwa [mulVec_mulVec, map_zmod_mul_adjugate_eq_one, one_mulVec] at h

private lemma fricke_polynomial_right_translate (hW : frickeInvariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (g : SL(2, ℤ)) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    twistedFrickeOrbitSum f Y₀ k Y (g • τ) = twistedFrickeOrbitSum f Y₀ k (Y * g.1.map ((↑) : ℤ → ZMod p)) τ := by
  unfold twistedFrickeOrbitSum
  refine Fintype.sum_equiv (Equiv.mulRight (slToZModGL g)) _ _ fun h => ?_
  have hMulRight : ((Equiv.mulRight (slToZModGL g) h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p) := rfl
  rw [hMulRight]
  have hiff : Y * g.1.map ((↑) : ℤ → ZMod p) = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p)) ↔ Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mul_assoc]⟩
    calc Y = Y * g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate := by
          rw [Matrix.mul_assoc, map_zmod_mul_adjugate_eq_one, Matrix.mul_one]
      _ = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, map_zmod_mul_adjugate_eq_one, Matrix.mul_one]
  simp only [hiff, det_mul, det_modular_reduction_eq_one, mul_one]
  split_ifs
  · congr 1
    refine congrArg (fun φ => MvPolynomial.aeval φ f) (funext fun varIndex => ?_)
    rw [fricke_transform_by_adjugate hW, adjugate_mul_distrib, mulVec_mulVec]
  · rfl

theorem fricke_transform_S (hW : frickeInvariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    fourierFrickeOrbitSum f Y₀ k X (ModularGroup.S • τ) =
      matrixFourierTransform (fun Y => fourierFrickeOrbitSum f Y₀ k Y τ) X :=
  partial_fourier_transform_S (fun Y τ => twistedFrickeOrbitSum f Y₀ k Y τ)
    (fun Y τ => fricke_polynomial_right_translate hW f Y₀ k ModularGroup.S Y τ) X τ

theorem fricke_transform_T (hW : frickeInvariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    fourierFrickeOrbitSum f Y₀ k X (ModularGroup.T • τ) =
      ZMod.stdAddChar (-X.det) * fourierFrickeOrbitSum f Y₀ k X τ :=
  partial_fourier_transform_T (fun Y τ => twistedFrickeOrbitSum f Y₀ k Y τ)
    (fun Y τ => fricke_polynomial_right_translate hW f Y₀ k ModularGroup.T Y τ) X τ

end ArithmeticResults
