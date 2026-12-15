/- Reading edition
Establishes symmetry of the Gram pairing and derives one-sided and two-sided quantitative
lower bounds measuring how much the Gram pairing can decrease under metric perturbations
of its arguments.
-/

module
public import P.Zeta.G.GluedChainSetupStructure

@[expose] public section

noncomputable section
namespace ZetaTheory.GluedChainBounds.Construction21
open AuxiliaryTheory MetricCone

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem gram_comm5 (x y : X) : pairing2 x y = pairing2 y x := by
  unfold pairing2; rw [dist_comm]; ring

theorem abs_sub_sq_le_of_abs_sub_le {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem gram_sub_le_of_dist_right {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    pairing2 x y - δ * (norm2 x + 2 * norm2 y + δ) ≤ pairing2 x y' := by
  have hn : |norm2 y - norm2 y'| ≤ δ := by
    unfold norm2; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ norm2 x := dist_nonneg
  have hy : 0 ≤ norm2 y := dist_nonneg
  have h1 := abs_sub_sq_le_of_abs_sub_le hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := abs_sub_sq_le_of_abs_sub_le (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ norm2 x + norm2 y := by
    unfold norm2; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (norm2 x + norm2 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold pairing2
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold norm2 at e1 e2 ⊢
  nlinarith [e1, e2]

theorem gram_sub_le_of_dist_left {x x' y : X} {δ : ℝ} (h : dist x x' ≤ δ) :
    pairing2 x y - δ * (norm2 y + 2 * norm2 x + δ) ≤ pairing2 x' y := by
  rw [gram_comm5 x y, gram_comm5 x' y]; exact gram_sub_le_of_dist_right h

theorem gram_lower_bound_of_dist_both {Φ Φ' y y' : X} {δ₁ δ₂ G ε : ℝ} (h₁ : dist Φ' Φ ≤ δ₁) (h₂ : dist y' y ≤ δ₂)
    (h : G - ε ≤ pairing2 Φ' y') :
    G - ε - δ₂ * (norm2 Φ' + 2 * norm2 y' + δ₂) - δ₁ * (norm2 y + 2 * norm2 Φ' + δ₁) ≤ pairing2 Φ y := by
  have a := gram_sub_le_of_dist_right (x := Φ') h₂
  have b := gram_sub_le_of_dist_left (y := y) h₁
  linarith

end ZetaTheory.GluedChainBounds.Construction21

end
