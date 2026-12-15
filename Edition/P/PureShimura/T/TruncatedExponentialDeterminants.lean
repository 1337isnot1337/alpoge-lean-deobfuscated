/- Reading edition
Analyzes the truncated exponential 1 + A + A²/2 on eigenspaces of a semisimple element,
computing compressed determinants of products as explicit powers of 1 − t² via idempotent
ranks.
-/

import P.PureShimura.T.TripotentProjectorsAndTruncatedExp
import P.SpecialSubvarieties.B.BoundedFramesAndComplexProjectors

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.L
open Matrix Finset
section
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H X Y h P : 𝔸}

def lowerEigenspace (H : 𝔸) : Submodule ℂ 𝔸 := LinearMap.ker (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H + LinearMap.id)
theorem mem_lowerEigenspace_iff : X ∈ lowerEigenspace H ↔ H * X - X * H = -X := add_eq_zero_iff_eq_neg
theorem triple_product_eq_zero (c : H * H * H = H) {U V W : 𝔸} (a : U ∈ lowerEigenspace H) (b : V ∈ lowerEigenspace H) (d : W ∈ lowerEigenspace H) : U * V * W = 0 := by
  have k : ∀ U ∈ lowerEigenspace H, ∀ V ∈ lowerEigenspace H, U * V * H = U * V := fun U a V b => by
    have e := mem_lowerEigenspace_iff.1 b
    have k1_2 := (weight_relations c (mem_lowerEigenspace_iff.1 a)).1
    have k2 := (weight_relations c e).1
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      U * k2 - k1_2 * V + (2 : ℂ)⁻¹ • (U * H * e + U * e * (H - 1) - U * e)
  linear_combination (norm := noncomm_ring) U * k V b W d - k U a V b * W + U * V * mem_lowerEigenspace_iff.1 d
theorem commute_truncExp (c : Commute X Y) : Commute (quadraticExp X) Y := ((Commute.one_left _).add_left c).add_left ((c.pow_left 2).smul_left _)

theorem exists_projections_compress_truncExp (hh : X * Y - Y * X = h) (hY : h * Y - Y * h = -(Y + Y)) (DomainOrbitGeometry : X * P = 0) (hPY : P * Y = 0) (hP : h * P = P * h)
    (PP : P * P = P) (hYCube : Y * Y * Y = 0) : ∃ p q : 𝔸, (p * p = p ∧ p * P = p) ∧ (q * q = q ∧ q * P = q) ∧ p + q = P * h ∧
      ∀ (t : ℂ) m, Commute m Y → P * (m * (quadraticExp (-(t • X)) * quadraticExp (t • Y))) * P =
        P * m * P * (1 - t ^ 2 • p) * P * (1 - t ^ 2 • q) * P := by
  have s1 : X * (Y * P) = P * h := by linear_combination (norm := noncomm_ring) hh * P + Y * DomainOrbitGeometry + hP
  have s2 : X * (Y * (Y * P)) = Y * (P * h) + Y * (P * h) - Y * P - Y * P := by
    linear_combination (norm := noncomm_ring) hh * Y * P + hY * P + Y * s1 + Y * hP
  have hCubicZero : Y * Y * P * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) = 0 := by
    linear_combination (norm := noncomm_ring) X * hYCube * P - hh * Y * Y * P - (hY * Y + Y * hY) * P - Y * Y * hP - Y * s2
  have hCubeRel : P * (h * (h * h)) = (3 : ℂ) • (P * (h * h)) - (2 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (6 : ℂ)⁻¹ •
      (X * X * hCubicZero - X * s2 * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) - s1 * (h + h - 1 - 1) * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1))
  have hFourthRel : P * (h * (h * (h * h))) = (7 : ℂ) • (P * (h * h)) - (6 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) hCubeRel * h + (3 : ℂ) • hCubeRel
  have r1 : ∀ z, h * (P * z) = P * (h * z) := fun z => by rw [← mul_assoc, hP, mul_assoc]
  have r2 : ∀ z, P * (P * z) = P * z := fun z => by rw [← mul_assoc, PP]
  have x1 : ∀ z, X * (P * z) = 0 := fun z => by rw [← mul_assoc, DomainOrbitGeometry, zero_mul]
  have hXYP : ∀ z, X * (Y * (P * z)) = P * (h * z) := fun z => by rw [← mul_assoc Y, ← mul_assoc, s1, mul_assoc]
  refine ⟨(2 : ℂ)⁻¹ • ((3 : ℂ) • (P * h) - P * (h * h)), (2 : ℂ)⁻¹ • (P * (h * h) - P * h), ⟨?_, ?_⟩, ⟨?_, ?_⟩, by module,
    fun t m c => ?_⟩
  any_goals simp only [quadraticExp, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, hP, PP, r1, r2, hCubeRel, hFourthRel]
  · module
  · module
  · have hPmYZero : ∀ z, P * (m * (Y * z)) = 0 := fun z => by rw [← mul_assoc m, c.eq, mul_assoc, ← mul_assoc, hPY, zero_mul]
    simp only [quadraticExp, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, DomainOrbitGeometry, s1, s2, x1, hXYP, hPmYZero]
    module
end

variable {κ d ι : Type} [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
theorem det_one_sub_smul_idempotent {p : Matrix κ κ ℂ} (h : p * p = p) (τ : ℂ) : (1 - τ • p).det = (1 - τ) ^ p.rank := by
  let b := Module.finBasis ℂ (LinearMap.range (toLin' p))
  obtain ⟨B, C, e1, e2⟩ : ∃ (B : Matrix κ (Fin p.rank) ℂ) (C : Matrix (Fin p.rank) κ ℂ), B * C = p ∧ C * B = 1 :=
    ⟨LinearMap.toMatrix b (Pi.basisFun ℂ κ) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℂ κ) b (toLin' p).rangeRestrict,
      (LinearMap.toMatrix_comp _ b _ _ _).symm.trans (by
        rw [LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' p),
      (LinearMap.toMatrix_comp b _ b _ _).symm.trans ((congrArg _ (LinearMap.ext (by
        rintro ⟨_, x, rfl⟩
        exact Subtype.ext (show p *ᵥ p *ᵥ x = p *ᵥ x by rw [mulVec_mulVec, h])))).trans (LinearMap.toMatrix_id b))⟩
  generalize p.rank = k at B C e1 e2
  rw [← e1, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, e2,
    show (1 : Matrix (Fin k) (Fin k) ℂ) - τ • 1 = (1 - τ) • 1 by rw [sub_smul, one_smul], det_smul, det_one, mul_one,
    Fintype.card_fin]

theorem det_compressed_truncExp_product {H : Matrix κ κ ℂ} {X Y h : ι → Matrix κ κ ℂ} {B : Matrix κ d ℂ} {C : Matrix d κ ℂ} (c : H * H * H = H)
    (e1 : B * C = negProj H) (e2 : C * B = 1) (hX : ∀ a, X a ∈ lowerEigenspace H) (hY : ∀ a, Y a ∈ lowerEigenspace (-H))
    (hh : ∀ a, X a * Y a - Y a * X a = h a ∧ h a * Y a - Y a * h a = -(Y a + Y a))
    (cm : ∀ a b, a ≠ b → Commute (X a) (X b) ∧ Commute (Y a) (Y b) ∧ Commute (X a) (Y b)) :
    ∃ k : ι → ℕ, (∀ a, (negProj H * h a).trace = k a) ∧ ∀ (t : ι → ℂ) (s : Finset ι),
      (C * (quadraticExp (-∑ a ∈ s, t a • X a) * quadraticExp (∑ a ∈ s, t a • Y a)) * B).det = ∏ a ∈ s, (1 - t a ^ 2) ^ k a := by
  classical
  have c' : -H * -H * -H = -H := by linear_combination (norm := noncomm_ring) -c
  have hCBLeftInv : ∀ Z : Matrix d κ ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have hCBInvSq : ∀ Z : Matrix d d ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  choose p q p1 cartanForm_map_one projection_mul_identity z using fun a => exists_projections_compress_truncExp (P := negProj H) (hh a).1 (hh a).2 (weight_relations c (mem_lowerEigenspace_iff.1 (hX a))).1 (by
      linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (weight_relations c' (mem_lowerEigenspace_iff.1 (hY a))).2.1) (by
      have k : Commute (h a) H := by
        rw [← (hh a).1]
        show _ * _ = _ * _
        linear_combination (norm := noncomm_ring) X a * mem_lowerEigenspace_iff.1 (hY a) - mem_lowerEigenspace_iff.1 (hX a) * Y a - mem_lowerEigenspace_iff.1 (hY a) * X a + Y a * mem_lowerEigenspace_iff.1 (hX a)
      exact (((k.mul_right k).sub_right k).smul_right _).eq) (by rw [← e1, Matrix.mul_assoc, hCBLeftInv])
    (triple_product_eq_zero c' (hY a) (hY a) (hY a))
  have dt : ∀ (p : Matrix κ κ ℂ) (τ : ℂ), p * p = p ∧ p * negProj H = p → (C * ((1 - τ • p) * B)).det = (1 - τ) ^ p.rank :=
    fun p τ k => by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, e2, det_one_sub_mul_comm, Matrix.mul_assoc, e1, smul_mul_assoc, k.2,
        det_one_sub_smul_idempotent k.1]
  refine ⟨fun a => (p a).rank + (q a).rank, fun a => by
    rw [← projection_mul_identity, trace_add, HermitianTransfer.FrameCompactness.trace_eq_rank_of_idempotent3 (p1 a).1, HermitianTransfer.FrameCompactness.trace_eq_rank_of_idempotent3 (cartanForm_map_one a).1, Nat.cast_add], fun t s => ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [quadraticExp, e2]
  | insert a s ha ih =>
    have n : ∀ b ∈ s, b ≠ a := fun b m => ne_of_mem_of_not_mem m ha
    have m1 := neg_mem (sum_mem fun b (_ : b ∈ s) => (lowerEigenspace H).smul_mem (t b) (hX b))
    have hNegMem := neg_mem ((lowerEigenspace H).smul_mem (t a) (hX a))
    have hSumMem := sum_mem fun b (_ : b ∈ s) => (lowerEigenspace (-H)).smul_mem (t b) (hY b)
    have hSmulMem := (lowerEigenspace (-H)).smul_mem (t a) (hY a)
    have k1_2 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).1.smul_left (t b)
    have k2 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.1.smul_left (t b)
    have hCommLeft := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.2.smul_left (t b)
    have hCommRight := Commute.sum_left s _ _ fun b m => (cm a b (n b m).symm).2.2.symm.smul_left (t b)
    have := congrArg (fun M => (C * M * B).det) (z a (t a) _ ((commute_truncExp hCommLeft.neg_left).mul_left (commute_truncExp k2)))
    rw [sum_insert ha, sum_insert ha, prod_insert ha, add_comm (t a • X a), add_comm (t a • Y a), neg_add,
      truncExp_add_of_commute (k1_2.smul_right _).neg_left.neg_right.eq (triple_product_eq_zero c m1 hNegMem hNegMem) (triple_product_eq_zero c m1 m1 hNegMem),
      truncExp_add_of_commute (k2.smul_right _).eq (triple_product_eq_zero c' hSumMem hSmulMem hSmulMem) (triple_product_eq_zero c' hSumMem hSumMem hSmulMem),
      (commute_truncExp (commute_truncExp (hCommRight.smul_right (t a)).neg_right).symm).mul_mul_mul_comm, ← ih, pow_add, ← dt _ _ (p1 a), ← dt _ _ (cartanForm_map_one a),
      mul_comm, ← det_mul, ← det_mul]
    simpa only [← e1, Matrix.mul_assoc, hCBLeftInv, hCBInvSq, e2, Matrix.mul_one] using this

end PureShimura2.L
