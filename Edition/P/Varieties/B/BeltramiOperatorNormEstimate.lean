/- Reading edition
Combines anticommutation identities, a Cauchy–Schwarz sum bound and antilinear covector
expansions to bound the quadratic form of the Beltrami-induced operator by (n c)² times
that of the input vector.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
namespace Inputs4
section
variable {A : Type} [Ring A] [Algebra ℂ A]
omit [Algebra ℂ A] in
theorem commutator_sum_mul_of_anticomm {ι : Type} [Fintype ι] {x y t : ι → A} {z : A} (h1 : ∀ k, x k * z + z * x k = 0) (h2 : ∀ k, y k * z + z * y k = t k) :
    (∑ k, x k * y k) * z - z * ∑ k, x k * y k = ∑ k, x k * t k := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h2, ← mul_assoc z, eq_neg_of_add_eq_zero_right (h1 k)]
  noncomm_ring
theorem anticommute_smul_add {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x + β • y) * z + z * α • (x + β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem anticommute_smul_sub {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x - β • y) * z + z * α • (x - β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem signMatrix_mul_swap_weight_vectors (pl : SpectralProjectorFacts) {n : ℕ} {T N P Q a b : A} (hT : T = N - P - Q) (hasSl2Weights_sumNumberOp : HasSl2Weights n T) (h1 : IsAdEigenvector N a 1) (h2 : IsAdEigenvector N b 1) (p1 : P * a - a * P = 0)
    (hQa2 : Q * a - a * Q = b) (p2 : P * b - b * P = a) (hQb3 : Q * b - b * Q = 0) : alternatingProjectorSum n T * a = b * alternatingProjectorSum n T ∧ alternatingProjectorSum n T * b = a * alternatingProjectorSum n T := by
  rw [IsAdEigenvector, one_smul] at h1 h2
  have e1 := ((pl A n T).1 T (a + b) (by rw [hT]; linear_combination (norm := noncomm_ring) h1 + h2 - p1 - hQa2 - p2 - hQb3)).2
  have e2 := (((pl A n T).2.2.1 hasSl2Weights_sumNumberOp).2.2.2.2.2.2.2.1 (a - b) (by
    rw [IsAdEigenvector, two_smul, hT]; linear_combination (norm := noncomm_ring) h1 - h2 - p1 - hQa2 + p2 + hQb3)).2.2
  constructor <;> refine smul_right_injective A (two_ne_zero (α := ℂ)) ?_ <;> simp only [two_smul]
  · linear_combination (norm := noncomm_ring) e1 + e2
  · linear_combination (norm := noncomm_ring) e1 - e2
end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
section
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {σ : V →L[ℂ] V} (hs : ∀ u v, (q u (σ v)).re = (q v (σ u)).re) (hp : ∀ u, 0 ≤ (q u (σ u)).re)
include hs hp
theorem isActiveSlot {P P' : V →L[ℂ] V} {s : ℝ} (ad : ∀ x y, q (P x) (σ y) = q x (σ (P' y))) (e : P * P' + P' * P = (s : ℂ) • 1) (x : V) :
    (q (P x) (σ (P x))).re ≤ s * (q x (σ x)).re := by
  have e0 : P (P' x) + P' (P x) = (s : ℂ) • x := congrArg (fun f : V →L[ℂ] V => f x) e
  have := hp (P' x)
  rw [← ad, hs] at this
  rw [ad, eq_sub_of_add_eq' e0, map_sub, map_sub, map_smul, map_smul, sub_re, smul_eq_mul, re_ofReal_mul]
  linarith
theorem re_form_sum_le_sq_mul {n : ℕ} {v : Fin n → V} {B : ℝ} (h : ∀ j, (q (v j) (σ (v j))).re ≤ B) : (q (∑ j, v j) (σ (∑ j, v j))).re ≤ n ^ 2 * B := by
  have k : ∀ i j, (q (v i) (σ (v j))).re ≤ B := fun i j => by
    have := hp (v i - v j)
    simp only [map_sub, _root_.sub_apply, sub_re] at this
    linarith [h i, h j, hs (v i) (v j)]
  simp only [map_sum, _root_.sum_apply, re_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => k _ _).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end

variable {n : ℕ}
theorem ex {ξ : E n →L[ℝ] ℂ} (h : ∀ w, ξ (I • w) = -I * ξ w) (w : E n) : ξ w = ∑ k, starRingEnd ℂ (w k) * ξ (Pi.single k 1) := by
  have s : ∀ (c : ℂ) (y : E n), ξ (c • y) = starRingEnd ℂ c * ξ y := fun c y => by
    have e : c • y = c.re • y + c.im • I • y := by
      conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
      rfl
    rw [e, map_add, map_smul, map_smul, h]
    apply Complex.ext <;> simp
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp only [s]
theorem hermQuadForm_one_eq_sum_normSq (w : E n) : hermQuadForm 1 w = ∑ k, normSq (w k) := by
  simp [hermQuadForm, dotProduct, mul_conj]
theorem proj_comp_antilinearPart_I_smul (X : E n →L[ℝ] E n) (j : Fin n) (w : E n) : (coordProj2 j ∘L complexLinearPart3 X) (I • w) = -I * (coordProj2 j ∘L complexLinearPart3 X) w := by
  show ((1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w))) j = -I * ((1 / 2 : ℝ) • (X w + I • X (I • w))) j
  rw [smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (2⁻¹ * X (I • w) j) * I_mul_I

theorem re_weighted_form_le_sq_mul [FiniteDimensional ℂ V] (pl : SpectralProjectorFacts) (dl : ContractionIdentities) (fiberModel : HodgeSignPositivity) (G : FormFiberModel n V) (X : E n →L[ℝ] E n) (c : ℝ)
    (hX : ∀ w, hermQuadForm 1 (complexLinearPart3 X w) ≤ c ^ 2 * hermQuadForm 1 w) (u : V) :
    (G.q (G.endoAction X u) (G.σ 1 (G.endoAction X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ 1 u)).re := by
  obtain ⟨c1, -, -, -, -, -, wt, -⟩ := dl n V G
  obtain ⟨hasSl2Weights_sumNumberOp, hGraphSpec, hPermExpansion, -⟩ := fiberModel n V G 1 PosDef.one
  have hs : ∀ u v, (G.q u (G.σ 1 v)).re = (G.q v (G.σ 1 u)).re := fun u v => by rw [← hGraphSpec u v, ← G.hermitian v, conj_re]
  have hp : ∀ u, 0 ≤ (G.q u (G.σ 1 u)).re := fun u => by
    by_cases h : u = 0
    · simp [h]
    · exact (hPermExpansion u h).le
  have A1 : ∀ j w, G.conjLinearPart w * G.a j + G.a j * G.conjLinearPart w = w j • 1 := fun j w => (add_comm _ _).trans ((c1 (coordProj2 j) w).1.trans (by
    congr 1
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-(1 / 2) * w j) * I_mul_I))
  have A2 : ∀ j w, G.a j * G.antiholContraction w + G.antiholContraction w * G.a j = 0 := fun j w => (c1 (coordProj2 j) w).2.1.trans (by
    rw [show 1 / 2 * (coordProj2 j w + I * coordProj2 j (I • w)) = 0 from ?_, zero_smul]
    show 1 / 2 * (w j + I * (I * w j)) = 0
    linear_combination (1 / 2 * w j) * I_mul_I)
  have hAnticommE : ∀ ξ : E n →L[ℝ] ℂ, (∀ w, ξ (I • w) = -I * ξ w) → ∀ w, G.e ξ * G.antiholContraction w + G.antiholContraction w * G.e ξ = ξ w • 1 := fun ξ h w =>
    (c1 ξ w).2.1.trans (by
      congr 1
      rw [h]
      linear_combination (-(1 / 2) * ξ w) * I_mul_I)
  have hAnticommB : ∀ j w, G.b j * G.antiholContraction w + G.antiholContraction w * G.b j = starRingEnd ℂ (w j) • 1 := fun j w => hAnticommE (conjForm (coordProj2 j)) (fun w => by
    show starRingEnd ℂ (I * w j) = -I * starRingEnd ℂ (w j)
    rw [map_mul, conj_I]) w
  have i0 : ∀ Y w, G.i Y * G.antiholContraction w + G.antiholContraction w * G.i Y = 0 := fun Y w => (add_comm _ _).trans (anticommute_smul_add (G.ii _ _) (G.ii _ _))
  have hT : G.T 1 = G.N - ∑ k, G.a k * G.b k - ∑ k, G.b' k * G.a' k := by
    simp only [FormFiberModel.T, FormFiberModel.L, FormFiberModel.Λ, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, neg_smul, sub_neg_eq_add, smul_add, smul_smul, I_mul_I]
    abel
  have S : ∀ j, G.σ 1 * G.a j = G.b' j * G.σ 1 ∧ G.σ 1 * G.b' j = G.a j * G.σ 1 := fun j => signMatrix_mul_swap_weight_vectors pl hT hasSl2Weights_sumNumberOp (wt j).1 (wt j).2.2.2.1
    ((commutator_sum_mul_of_anticomm (fun k => G.wedge_anticomm _ _) fun k => G.wedge_anticomm _ _).trans (by simp))
    ((commutator_sum_mul_of_anticomm (fun k => (add_comm _ _).trans (A2 j _)) fun k => A1 j _).trans (by simp [Pi.single_apply, FormFiberModel.b']))
    ((commutator_sum_mul_of_anticomm (fun k => A2 k _) fun k => hAnticommB k _).trans (by simp [Pi.single_apply, apply_ite (starRingEnd ℂ)]))
    ((commutator_sum_mul_of_anticomm (fun k => anticommute_smul_add (i0 _ _) (i0 _ _)) fun k => anticommute_smul_sub (i0 _ _) (i0 _ _)).trans (by simp))
  rw [FormFiberModel.endoAction, _root_.sum_apply, mul_pow, mul_assoc]
  refine re_form_sum_le_sq_mul hs hp fun j => ?_
  have hActiveA := isActiveSlot hs hp (P := G.a' j) (P' := G.a j) (s := 1)
    (fun x y => ((c1 0 _).2.2.1 x _).trans (congrArg (G.q x) (congrArg (fun f : V →L[ℂ] V => f y) (S j).1).symm)) ((A1 j _).trans (by simp)) u
  have hξ := proj_comp_antilinearPart_I_smul X j
  have hb : ∀ w, normSq ((coordProj2 j ∘L complexLinearPart3 X) w) ≤ c ^ 2 * ∑ k, normSq (w k) := fun w => by
    have := hX w
    rw [hermQuadForm_one_eq_sum_normSq, hermQuadForm_one_eq_sum_normSq] at this
    exact (Finset.single_le_sum (f := fun k => normSq (complexLinearPart3 X w k)) (fun k _ => normSq_nonneg _) (Finset.mem_univ j)).trans this
  generalize coordProj2 j ∘L complexLinearPart3 X = ξ at hξ hb
  have e1 : conjForm ξ = ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • coordProj2 k := ContinuousLinearMap.ext fun w => by
    show starRingEnd ℂ (ξ w) = _
    rw [ex hξ w]
    simp [coordProj2, mul_comm]
  have hActiveE := isActiveSlot hs hp (P := G.e ξ) (P' := ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • G.b' k) (s := ∑ k, normSq (ξ (Pi.single k 1)))
    (fun x y => (G.adjoint_powAct _ _ _).trans (congrArg (G.q x) (by
      simp only [e1, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (congrArg (fun f : V →L[ℂ] V => f y) (S k).2).symm))) (by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, FormFiberModel.b', hAnticommE ξ hξ, smul_smul, normSq_eq_conj_mul_self]) (G.a' j u)
  have h3 := hb fun k => ξ (Pi.single k 1)
  rw [ex hξ] at h3
  simp only [← normSq_eq_conj_mul_self, ← ofReal_sum, normSq_ofReal] at h3
  have s0 : 0 ≤ ∑ k, normSq (ξ (Pi.single k 1)) := Finset.sum_nonneg fun k _ => normSq_nonneg _
  generalize ∑ k, normSq (ξ (Pi.single k 1)) = s at hActiveE h3 s0
  have s1 : s ≤ c ^ 2 := by
    rcases s0.eq_or_lt with h | h
    · exact h ▸ sq_nonneg c
    · exact le_of_mul_le_mul_right h3 h
  exact hActiveE.trans (mul_le_mul s1 (hActiveA.trans_eq (one_mul _)) (hp _) (sq_nonneg c))
end Inputs4

theorem beltrami_operator_norm_bound : SpectralProjectorFacts → ComplexLinearPullFacts → PullbackActionProperties → ContractionIdentities → LefschetzTripleProperties → HodgeSignPositivity → BeltramiActionBound := by
  intro pl hPowLeLam hGlConj dl fl fiberModel n V _ _ _ G g X c p hX u
  obtain ⟨-, -, A, A', a, a', r, l, d, rfl⟩ := (hPowLeLam n).2.1 g p
  obtain ⟨g1, g2, -, -, hConj, -⟩ := hGlConj n V G
  obtain ⟨-, -, -, n1, -, hPowSpec⟩ := (hPowLeLam n).1 A a
  have k := (((dl n V G).2.2.2.1 A (A ∘L X ∘L A') X (by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, l, ContinuousLinearMap.comp_id])).2 a).1
  have s := ((fl n V G 1 PosDef.one).2.2.2.2.2.2.2 A a d.ne').2.2.2.2
  have H : ∀ v, (G.q (G.Γ A v) (G.σ (pull A 1) (G.Γ A v))).re = A.det * (G.q v (G.σ 1 v)).re := fun v => by
    rw [← show G.Γ A (G.σ 1 v) = G.σ (pull A 1) (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) s, hConj, re_ofReal_mul]
  obtain ⟨v, rfl⟩ : ∃ v, G.Γ A v = u := ⟨G.Γ A' u, congrArg (fun f : V →L[ℂ] V => f u) (show G.Γ A * G.Γ A' = 1 by rw [← g2, l, g1])⟩
  rw [← show G.Γ A (G.endoAction (A ∘L X ∘L A') v) = G.endoAction X (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) k, H, H, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (Inputs4.re_weighted_form_le_sq_mul pl dl fiberModel G _ c (fun w => ?_) v) d.le
  have := hX (A' w)
  rw [(hPowSpec 1).2.1, (hPowSpec 1).2.1, show A (A' w) = w from congrArg (fun f : E n →L[ℝ] E n => f w) r] at this
  rw [(n1 _).1, (((hPowLeLam n).1 A' a').2.2.2.1 X).2]
  exact this

end ProjectiveVarieties2.OperatorModel
