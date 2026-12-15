/- Reading edition
Defines algebraic formulas for three Fricke functions and packages their values, torsion
coordinates, and Galois transformation laws into a number field frame.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

def frickeCoordinate {K : Type} [Field K] (k : Fin 3) (c₄ c₆ b₂ x : K) : K :=
  match k with
  | 0 => c₄ * c₆ * (x + b₂ / 12) / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 1 => c₄ ^ 2 * (x + b₂ / 12) ^ 2 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 2 => c₆ * (x + b₂ / 12) ^ 3 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)

theorem map_fricke_coordinate {K K' : Type} [Field K] [Field K'] (f : K →+* K') (k : Fin 3) (c₄ c₆ b₂ x : K) :
    f (frickeCoordinate k c₄ c₆ b₂ x) = frickeCoordinate k (f c₄) (f c₆) (f b₂) (f x) := by
  fin_cases k <;> simp [frickeCoordinate, map_div₀, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem fricke_function_zero_vector (k : Fin 3) (τ : ℍ) : frickeFunction k p 0 τ = 0 := by
  fin_cases k <;> simp [frickeFunction, torsionWeierstrassP, torsionPoint, PeriodPair.weierstrassP_zero]

def FrickeCompatible (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ k v, σ (frickeFunction k p v τ₁) = frickeFunction k p (S.mulVec v) τ₂

def CyclotomicFrickeCompatible (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  σ (rootOfUnity p) = rootOfUnity p ^ S.det.val ∧ FrickeCompatible σ τ₁ τ₂ S

structure Frame3 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  twoVarietyResultProof : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : ι ζ = rootOfUnity p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modularJ (τ a)
  compat12 : ∀ a k v, ι (ξ a k v) = frickeFunction k p v (τ a)
  basis : ∀ a, ∃ e : (Fin 2 → ZMod p) →+ (W.map (ι.comp a)).toAffine.Point, Function.Injective e ∧
    (∀ T, p • T = 0 → T ∈ e.range) ∧ ∀ k v, v ≠ 0 →
      frickeFunction k p v (τ a) = frickeCoordinate k (ι (a W.c₄)) (ι (a W.c₆)) (ι (a W.b₂)) ((e v).xRep 0)
  conj : ∀ (s : L ≃ₐ[ℚ] L) a, ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (s x)) ∧
    CyclotomicFrickeCompatible σ (τ a) (τ ((s : L →+* L).comp a)) (S s a)

end ArithmeticResults.DegreeTheory
