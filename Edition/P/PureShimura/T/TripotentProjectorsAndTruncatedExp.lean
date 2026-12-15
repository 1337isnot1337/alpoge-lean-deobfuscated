/- Reading edition
Studies the projections (H+H²)/2 and (H²−H)/2 attached to a tripotent H, their conjugation
behavior, and a quadratic truncated exponential for cube-zero elements with inverse and
conjugation identities.
-/

import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def posProj (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def negProj (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def PrimeFieldClosure2 (H v : 𝔸) : Prop := posProj H * v * (1 - posProj H) = 0 ∧ (1 - negProj H) * v * negProj H = 0

theorem mul_negProj (h : H * H * H = H) : H * negProj H = -negProj H := by
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem mul_posProj (h : H * H * H = H) : H * posProj H = posProj H := by
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem weight_relations (h : H * H * H = H) (e : H * W - W * H = -W) : W * negProj H = 0 ∧ posProj H * W = 0 ∧ W ^ 3 = 0 := by
  have k1_2 : W * negProj H = 0 := by
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have k2 : W * W * H = W * W := by
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * k1_2 - k1_2 * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨k1_2, ?_, ?_⟩
  · linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * k2 - k2 * W + W * W * e
theorem projection_relation (h : H * H * H = H) (e : H * H' - H' * H = H - H') : posProj H * posProj H' = posProj H ∧ negProj H' * negProj H = negProj H := by
  obtain ⟨k1_2, k2, -⟩ := weight_relations (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : posProj H * H' = posProj H := by
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k2 + (2 : ℂ)⁻¹ • h
  have b : H' * negProj H = -negProj H := by
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k1_2 + (2 : ℂ)⁻¹ • h
  generalize posProj H = P at a ⊢
  generalize negProj H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem swapLabel (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem PrimeFieldClosure2.translateWitt (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : PrimeFieldClosure2 H v) : PrimeFieldClosure2 H' v := by
  obtain ⟨f1, f2⟩ := projection_relation h e
  obtain ⟨hLeftPart, hRightPart⟩ := projection_relation h' (swapLabel e)
  constructor
  · linear_combination (norm := noncomm_ring) posProj H' * k.1 * (1 - posProj H') - hLeftPart * v * (1 - posProj H') - posProj H' * posProj H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - negProj H') * k.2 * negProj H' - (1 - negProj H') * v * hRightPart - f2 * v * negProj H * negProj H'
theorem conj_tripotent (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem posProj_conj (e : g' * g = 1) : posProj (g * H * g') = g * posProj H * g' := by
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem negProj_conj (e : g' * g = 1) : negProj (g * H * g') = g * negProj H * g' := by
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem preserves_conj_iff (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : PrimeFieldClosure2 (g * H * g') v ↔ PrimeFieldClosure2 H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [PrimeFieldClosure2, PrimeFieldClosure2, posProj_conj e, negProj_conj e, ← z (posProj H * _ * _), ← z ((1 - negProj H) * _ * _)]
  generalize posProj H = P
  generalize negProj H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def quadraticExp (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem truncExp_mul_truncExp_neg {A : 𝔸} (h : A ^ 3 = 0) : quadraticExp A * quadraticExp (-A) = 1 := by
  simp only [quadraticExp]
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem truncExp_add_of_commute {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : quadraticExp (A + B) = quadraticExp A * quadraticExp B := by
  simp only [quadraticExp]
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem truncExp_mul_conj {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    quadraticExp A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * quadraticExp A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [quadraticExp]
  linear_combination (norm := (simp only [posProj, negProj, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end PureShimura2.L
