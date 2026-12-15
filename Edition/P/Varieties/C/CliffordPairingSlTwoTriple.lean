/- Reading edition
Studies the matrix-weighted bilinear expression ∑ M_jk x_j y_k in an algebra, records
anticommutation rules for creation and annihilation operators, and shows positive-definite
metrics yield sl2-type triples.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

noncomputable section

open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
namespace lefschetzTriple
section ring
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {T x y z : R}

def bilinearSum (M : SquareMatrix n) (x y : Fin n → R) : R := ∑ j, ∑ k, M j k • (x j * y k)

theorem pairing_one_eq_dot (x y : Fin n → R) : bilinearSum 1 x y = ∑ j, x j * y j := by simp [bilinearSum, one_apply]

theorem pairing_eq_sum_mul_right (M : SquareMatrix n) (x y : Fin n → R) : bilinearSum M x y = ∑ j, x j * ∑ k, M j k • y k := by
  simp only [bilinearSum, Finset.mul_sum, mul_smul_comm]

theorem pairing_eq_sum_mul_left (M : SquareMatrix n) (x y : Fin n → R) : bilinearSum M x y = ∑ k, (∑ j, M j k • x j) * y k := by
  rw [bilinearSum, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem sum_smul_sum_smul_eq_mul2 (P Q : SquareMatrix n) (y : Fin n → R) (j : Fin n) : ∑ k, P j k • ∑ m, Q k m • y m = ∑ m, (P * Q) j m • y m := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem bilinearSum_linear_change (P M Q : SquareMatrix n) (x y : Fin n → R) :
    bilinearSum M (fun j => ∑ l, P j l • x l) (fun k => ∑ m, Q k m • y m) = bilinearSum (Pᵀ * M * Q) x y := by
  rw [pairing_eq_sum_mul_right]
  simp only [sum_smul_sum_smul_eq_mul2]
  refine ((pairing_eq_sum_mul_left Pᵀ x fun j => ∑ m, (M * Q) j m • y m).symm.trans (pairing_eq_sum_mul_right _ _ _)).trans ?_
  simp only [sum_smul_sum_smul_eq_mul2, pairing_eq_sum_mul_right, Matrix.mul_assoc]

theorem wt {x y : Fin n → R} {c d : ℂ} (h : ∀ j, IsAdEigenvector T (x j) c) (h' : ∀ j, IsAdEigenvector T (y j) d) (M : SquareMatrix n) (s : ℂ) :
    IsAdEigenvector T (s • bilinearSum M x y) (c + d) := by
  have k : ∀ j k, T * (x j * y k) - x j * y k * T = (c + d) • (x j * y k) := fun j k => by
    rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h j, ← h' k]
    noncomm_ring
  rw [IsAdEigenvector, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (c + d)]
  simp only [bilinearSum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, k]
  simp only [Finset.smul_sum, smul_comm (c + d)]

omit [Algebra ℂ R] in
theorem commute_mul_of_anticommute (h : x * z + z * x = 0) (h' : y * z + z * y = 0) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h', mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]

theorem anticomm_sum_smul {x : Fin n → R} {c : Fin n → ℂ} (h : ∀ j, x j * z + z * x j = c j • 1) (d : Fin n → ℂ) :
    (∑ j, d j • x j) * z + z * ∑ j, d j • x j = (∑ j, d j * c j) • 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, h, smul_smul, Finset.sum_smul]

theorem anticommute_linear_comb_zero {x : Fin n → R} (h : ∀ j, x j * z + z * x j = 0) (d : Fin n → ℂ) : (∑ j, d j • x j) * z + z * ∑ j, d j • x j = 0 := by
  simpa using anticomm_sum_smul (c := 0) (fun j => (h j).trans (zero_smul _ _).symm) d

theorem commutator_bilinearSum_eq_sum {a b a' b' : Fin n → R} (a_conj_anticomm_self : ∀ j k, a j * a' k + a' k * a j = (1 : SquareMatrix n) j k • 1) (b_conj_anticomm_self : ∀ j k, b j * b' k + b' k * b j = (1 : SquareMatrix n) j k • 1)
    (a_b_anticomm : ∀ j k, b' k * a j + a j * b' k = 0) (b_conj_a_conj_anticomm : ∀ j k, b j * a' k + a' k * b j = 0) {g g' : SquareMatrix n} (h : g * g' = 1) :
    bilinearSum g a b * bilinearSum g' b' a' - bilinearSum g' b' a' * bilinearSum g a b = ∑ j, (a j * a' j + b j * b' j - 1) := by
  have e : ∑ j, (∑ k, g' k j • b' k) * ∑ k, g j k • b k = ∑ j, b' j * b j := by
    have := bilinearSum_linear_change g'ᵀ 1 g b' b
    rwa [transpose_transpose, Matrix.mul_one, mul_eq_one_comm.1 h, pairing_one_eq_dot, pairing_one_eq_dot] at this
  have k : ∀ j l, (∑ k, g j k • b k) * (∑ k, g' k l • b' k) + (∑ k, g' k l • b' k) * ∑ k, g j k • b k = (1 : SquareMatrix n) j l • 1 := fun j l => by
    rw [← h, mul_apply]
    refine anticomm_sum_smul (fun k => (add_comm _ _).trans ((anticomm_sum_smul (fun m => (add_comm _ _).trans (b_conj_anticomm_self k m)) _).trans ?_)) _
    simp [one_apply]
  have hAnticommA := fun j l => anticommute_linear_comb_zero (a_b_anticomm j) fun k => g' k l
  have hAnticommB := fun j l => anticommute_linear_comb_zero (fun k => b_conj_a_conj_anticomm k l) (g j)
  rw [pairing_eq_sum_mul_right, pairing_eq_sum_mul_left]
  generalize hβ : (fun j => ∑ k, g j k • b k) = β at k
  generalize hβ' : (fun j => ∑ k, g' k j • b' k) = β' at k
  simp only [congrFun hβ, congrFun hβ'] at e k hAnticommA hAnticommB ⊢
  have t : ∀ j l, a j * β j * (β' l * a' l) - β' l * a' l * (a j * β j) = (1 : SquareMatrix n) j l • (a j * a' l - β' l * β j) := fun j l => by
    calc _ = a j * (β j * β' l + β' l * β j) * a' l - β' l * (a j * a' l + a' l * a j) * β j
        - (β' l * a j + a j * β' l) * (β j * a' l) + β' l * a j * (β j * a' l + a' l * β j) := by noncomm_ring
      _ = _ := by simp only [k, a_conj_anticomm_self, hAnticommA, hAnticommB, mul_smul_comm, smul_mul_assoc, mul_one, zero_mul, mul_zero, sub_zero, add_zero, smul_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l j => β' l * a' l * (a j * β j))]
  simp only [← Finset.sum_sub_distrib, t, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := b_conj_anticomm_self j j
  rw [one_apply_eq, one_smul] at this
  rw [← this]
  abel

theorem isNilpotent_bilinearSum {a b : Fin n → R} (a_conj_anticomm_self : ∀ j k, a j * a k + a k * a j = 0) (b_conj_anticomm_self : ∀ j k, b j * b k + b k * b j = 0)
    (a_b_anticomm : ∀ j k, a j * b k + b k * a j = 0) (M : SquareMatrix n) : IsNilpotent (bilinearSum M a b) := by
  have hCommute : ∀ j k l, Commute (a j * b k) (a l) := fun j k l => commute_mul_of_anticommute (a_conj_anticomm_self j l) ((add_comm _ _).trans (a_b_anticomm l k))
  rw [bilinearSum, ← Fintype.sum_prod_type']
  refine Commute.isNilpotent_sum (fun p _ => IsNilpotent.smul ⟨2, ?_⟩ _) fun p q _ _ =>
    (((hCommute _ _ _).mul_right (commute_mul_of_anticommute (a_b_anticomm _ _) (b_conj_anticomm_self _ _))).smul_left _).smul_right _
  have : b p.2 * b p.2 = 0 := by
    rw [← one_smul ℂ (b p.2 * b p.2), ← add_halves (1 : ℂ), add_smul, ← smul_add, b_conj_anticomm_self, smul_zero]
  rw [sq, ← mul_assoc, (hCommute _ _ _).eq, mul_assoc, mul_assoc, this, mul_zero, mul_zero]

theorem intertwine_lambda_of_sl2Triple (sl : Sl2LowWeightVanishing) {L Λ L' Λ' h P P' : R} (s : IsSl2Triple2 L Λ h) (s' : IsSl2Triple2 L' Λ' h) (p : P * P' = 1) (p' : P' * P = 1)
    (hL : P * L = L' * P) (hh : P * h = h * P) : P * Λ = Λ' * P := by
  have i : ∀ {X Y : R}, P * X = Y * P → P' * Y = X * P' := fun {X Y} e => by
    rw [← mul_one (P' * Y), ← p, mul_assoc, ← mul_assoc Y, ← e, ← mul_assoc, ← mul_assoc, p', one_mul]
  have c : ∀ {X Y : R}, P * X = Y * P → Y * (P * Λ * P') - P * Λ * P' * Y = P * (X * Λ - Λ * X) * P' := fun {X Y} e => by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (P * Λ), i e]
    noncomm_ring
  have := sl R L' Λ' h (P * Λ * P' - Λ') 1 s' (sub_eq_zero.1 (by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, c hL, s.hBracket2, s'.hBracket2, hh, mul_assoc, p, mul_one, sub_self])) (by
    rw [IsAdEigenvector, mul_sub, sub_mul, sub_sub_sub_comm, c hh, s.hΛ, s'.hΛ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    norm_num)
  rw [← sub_eq_zero.1 this, mul_assoc (P * Λ), p', mul_one]
end ring

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

theorem isPairingAdjoint_smul_bilinearSum {x y : Fin n → V →L[ℂ] V} (h : ∀ j, G.IsPairingAdjoint (x j) (y j)) {M : SquareMatrix n} (hM : M.IsHermitian) {s : ℂ} (hs : starRingEnd ℂ s = -s) :
    G.IsPairingAdjoint (s • bilinearSum M x y) (-(s • bilinearSum M x y)) := fun u v => by
  have h' : ∀ j u v, G.q (y j u) v = G.q u (x j v) := fun j u v => by rw [← G.hermitian v, ← h j, G.hermitian]
  have m : ∀ j k, starRingEnd ℂ (M j k) = M k j := fun j k => hM.apply k j
  simp only [bilinearSum, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp,
    map_neg, map_sum, ContinuousLinearMap.map_smulₛₗ, RingHom.id_apply, h _ _ v, h', hs, m, neg_smul]
  rw [Finset.sum_comm]

theorem anticomm_smul_combination_eq_zero (c c' d d' : ℂ) (w w' x x' : E n) : (c • (G.i w + d • G.i x)) * (c' • (G.i w' + d' • G.i x')) +
    (c' • (G.i w' + d' • G.i x')) * (c • (G.i w + d • G.i x)) = 0 := by
  have : _ = (c * c') • (G.i w * G.i w' + G.i w' * G.i w + d' • (G.i w * G.i x' + G.i x' * G.i w) + d • (G.i x * G.i w' + G.i w' * G.i x) +
    (d * d') • (G.i x * G.i x' + G.i x' * G.i x)) := rfl
  conv_lhs at this => simp only [G.ii, smul_zero, add_zero]
  rw [this]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

theorem L_eq_I_smul_bilinearSum (g : SquareMatrix n) : G.L g = I • bilinearSum g G.a G.b := rfl
theorem hSpanImage (g : SquareMatrix n) : G.Λ g = -I • bilinearSum g⁻¹ G.b' G.a' := by rw [FormFiberModel.Λ, bilinearSum, Finset.sum_comm]
theorem a_conj_eq_half_smul (j : Fin n) : G.a' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + -I • G.i (I • Pi.single j 1)) := by
  rw [neg_smul, ← sub_eq_add_neg, FormFiberModel.a', FormFiberModel.conjLinearPart]
theorem b_conj_eq_half_smul (j : Fin n) : G.b' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + I • G.i (I • Pi.single j 1)) := rfl
theorem a_conj_anticomm_self (j k : Fin n) : G.a' j * G.a' k + G.a' k * G.a' j = 0 := by rw [a_conj_eq_half_smul, a_conj_eq_half_smul, anticomm_smul_combination_eq_zero]
theorem b_conj_a_conj_anticomm (j k : Fin n) : G.b' j * G.a' k + G.a' k * G.b' j = 0 := by rw [a_conj_eq_half_smul, b_conj_eq_half_smul, anticomm_smul_combination_eq_zero]
theorem b_conj_anticomm_self (j k : Fin n) : G.b' j * G.b' k + G.b' k * G.b' j = 0 := by rw [b_conj_eq_half_smul, b_conj_eq_half_smul, anticomm_smul_combination_eq_zero]
theorem a_b_anticomm (j k : Fin n) : G.a j * G.b k + G.b k * G.a j = 0 := G.wedge_anticomm _ _

theorem bilinearSum_apply_eq_zero_of_annihilate (M : SquareMatrix n) {x y : Fin n → V →L[ℂ] V} (h : ∀ j k, x j * y k + y k * x j = 0) {u : V} (h' : ∀ j, x j u = 0) : bilinearSum M x y u = 0 := by
  simp [bilinearSum, fun j k => eq_neg_of_add_eq_zero_left (h j k), h']

theorem gamma_conj_L_eq_pull {A : E n →L[ℝ] E n} (l : ∀ w, A w = toMatrix5 A *ᵥ w) (g : SquareMatrix n) : G.Γ A * G.L g = G.L (pull A g) * G.Γ A := by
  have f1 : ∀ j, coordProj2 j ∘L A = ∑ l, toMatrix5 A j l • coordProj2 l := fun j => ContinuousLinearMap.ext fun w => by simp [coordProj2, l w, mulVec, dotProduct]
  have f2 : ∀ j, conjForm (coordProj2 j) ∘L A = ∑ l, (toMatrix5 A).map (starRingEnd ℂ) j l • conjForm (coordProj2 l) := fun j => ContinuousLinearMap.ext fun w => by
    simp [coordProj2, conjForm, l w, mulVec, dotProduct]
  have e1 : ∀ j, G.Γ A * G.a j = (∑ l, toMatrix5 A j l • G.a l) * G.Γ A := fun j => by simp only [FormFiberModel.a, G.conj4, f1, map_sum, map_smul]
  have e2 : ∀ j, G.Γ A * G.b j = (∑ l, (toMatrix5 A).map (starRingEnd ℂ) j l • G.b l) * G.Γ A := fun j => by simp only [FormFiberModel.b, G.conj4, f2, map_sum, map_smul]
  rw [L_eq_I_smul_bilinearSum, L_eq_I_smul_bilinearSum, pull, ← bilinearSum_linear_change, mul_smul_comm, smul_mul_assoc, bilinearSum, bilinearSum, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]

variable [FiniteDimensional ℂ V] (shiftDerivation : ContractionIdentities)
include shiftDerivation

theorem isActiveSlot (j k : Fin n) : G.a j * G.a' k + G.a' k * G.a j = (1 : SquareMatrix n) j k • 1 ∧ G.b j * G.b' k + G.b' k * G.b j = (1 : SquareMatrix n) j k • 1 ∧
    G.a j * G.b' k + G.b' k * G.a j = 0 ∧ G.b j * G.a' k + G.a' k * G.b j = 0 := by
  have d := (shiftDerivation n V G).1
  rw [FormFiberModel.a, FormFiberModel.b, FormFiberModel.a', FormFiberModel.b', (d _ _).1, (d _ _).1, (d _ _).2.1, (d _ _).2.1]
  rcases eq_or_ne j k with rfl | e
  · simp [coordProj2, conjForm]
    norm_num
  · simp [coordProj2, conjForm, e]

theorem sl2_triple_of_posDef {g : SquareMatrix n} (hg : g.PosDef) : IsSl2Triple2 (G.L g) (G.Λ g) G.h := by
  have hProps8 := (shiftDerivation n V G).2.2.2.2.2.2.1
  have hFwd := wt (fun j => (hProps8 j).2.2.2.2.1) (fun j => (hProps8 j).2.2.2.2.2.1) g I
  have hInv21 := wt (fun j => (hProps8 j).2.2.2.2.2.2.2) (fun j => (hProps8 j).2.2.2.2.2.2.1) g⁻¹ (-I)
  rw [one_add_one_eq_two] at hFwd
  rw [← neg_add, one_add_one_eq_two] at hInv21
  rw [L_eq_I_smul_bilinearSum, hSpanImage]
  refine ⟨?_, hFwd, hInv21, (isNilpotent_bilinearSum (b_conj_anticomm_self G) (a_conj_anticomm_self G) (b_conj_a_conj_anticomm G) _).smul _⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I), mul_neg, I_mul_I, neg_neg, one_smul, one_smul, FormFiberModel.h]
  exact commutator_bilinearSum_eq_sum (fun j k => (isActiveSlot G shiftDerivation j k).1) (fun j k => (isActiveSlot G shiftDerivation j k).2.1) (fun j k => (add_comm _ _).trans (isActiveSlot G shiftDerivation j k).2.2.1)
    (fun j k => (isActiveSlot G shiftDerivation j k).2.2.2) (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg.isUnit))

end lefschetzTriple

open lefschetzTriple in
theorem lefschetz_triple_assembly : SpectralProjectorFacts → Sl2LowWeightVanishing → ComplexLinearPullFacts → PullbackActionProperties → ContractionIdentities → LefschetzTripleProperties := by
  intro hBase sl lin hTorusConj shiftDerivation n V _ _ _ G g hg
  obtain ⟨d1, -, -, hWidthBound2, diagScale, hDehomog, hProps8, -, dt, -, d0, -⟩ := shiftDerivation n V G
  have hFwd := wt (fun j => (hProps8 j).1) (fun j => (hProps8 j).2.1) g I
  have hInv21 := wt (fun j => (hProps8 j).2.2.2.1) (fun j => (hProps8 j).2.2.1) g⁻¹ (-I)
  rw [IsAdEigenvector, add_neg_cancel, zero_smul, sub_eq_zero] at hFwd hInv21
  rw [← L_eq_I_smul_bilinearSum] at hFwd
  rw [← hSpanImage] at hInv21
  refine ⟨sl2_triple_of_posDef G shiftDerivation hg, hFwd, hInv21, fun ξ => ?_, ?_, ?_, ?_, fun A hA a0 => ?_⟩
  · rw [FormFiberModel.L]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    exact commute_mul_of_anticommute (G.wedge_anticomm (coordProj2 j) ξ) (G.wedge_anticomm (conjForm (coordProj2 k)) ξ)
  · rw [L_eq_I_smul_bilinearSum]
    exact isPairingAdjoint_smul_bilinearSum G (fun j => G.adjoint_powAct (coordProj2 j)) hg.isHermitian conj_I
  · rw [hSpanImage]
    refine isPairingAdjoint_smul_bilinearSum G (fun j u v => ?_) hg.isHermitian.inv (by rw [map_neg, conj_I])
    rw [← G.hermitian v, FormFiberModel.b', ← (d1 0 _).2.2.1 v u, G.hermitian, FormFiberModel.a']
  · rw [FormFiberModel.T, L_eq_I_smul_bilinearSum, hSpanImage]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, bilinearSum_apply_eq_zero_of_annihilate g (a_b_anticomm G) fun j => (d0 j).1, bilinearSum_apply_eq_zero_of_annihilate g⁻¹ (b_conj_a_conj_anticomm G) fun j => (d0 j).2, dt,
      smul_zero, sub_zero, add_zero]
  obtain ⟨-, hLinSecond, -, -, -, hLinLast⟩ := (lin n).1 A hA
  obtain ⟨g1, g2, -⟩ := hTorusConj n V G
  have pd := (hLinLast g).2.2.2 hg a0
  have hL := gamma_conj_L_eq_pull G hLinSecond g
  obtain ⟨B, hLeftInv, hRightInv⟩ : ∃ B : E n →L[ℝ] E n, B ∘L A = .id ℝ _ ∧ A ∘L B = .id ℝ _ :=
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero a0).coe_symm_comp_coe, (A.toContinuousLinearEquivOfDetNeZero a0).coe_comp_coe_symm⟩
  have hΛ : G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A := by
    refine intertwine_lambda_of_sl2Triple sl (sl2_triple_of_posDef G shiftDerivation hg) (sl2_triple_of_posDef G shiftDerivation pd) (P' := G.Γ B) (by rw [← g2, hLeftInv, g1]) (by rw [← g2, hRightInv, g1]) hL ?_
    rw [hDehomog, mul_sub, sub_mul, (hWidthBound2 A (.id ℝ _) (.id ℝ _) (by simp)).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨pd, (hLinLast g).2.2.1, hL, hΛ, ((hBase _ n (G.T g)).1 (G.T (pull A g)) (G.Γ A) ?_).2.symm⟩
  rw [FormFiberModel.T, FormFiberModel.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hΛ, diagScale, mul_smul_comm, smul_mul_assoc,
    (hWidthBound2 A (complexStructure3 n) (complexStructure3 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1]

end ProjectiveVarieties2.OperatorModel
