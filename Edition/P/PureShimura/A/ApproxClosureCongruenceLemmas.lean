/- Reading edition
Characterizes rational matrices with bounded integral denominators and congruences away
from a prime, proves congruence-subgroup invariance of the approximate closure, and
derives a Galois equivariance statement.
-/

import P.PureShimura.H.HeckeZeroAndThetaComparisonStatements
import P.PureShimura.R.RationalMatrixActionsAndCongruence
import P.PureShimura.I.InverseGaloisMatchingProperties
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix PureShimura2.Z.logT
open Transfer4 (Lower2 Eqv logT)
open W (reindexRat)
open PureShimura2.LinearGroup (sameValueAt_trans sameValueAt_symm sameValueAt_of_dvd congr_one_mul_comm congr_iff_reduce_eq2)
variable {D : Datum2} {n p E N q : ℕ} {g : SquareMatrix D.n ℚ} {A S : SquareMatrix n ℚ}

theorem equivariantBasisChanges_of_hom_det (h : D.Hom D g) (d : g.det ≠ 0) : D.EquivariantBasisChanges D g := basisChange_of_unit_det d.isUnit h.1 h.2
theorem intMatrix_denom_iff : Lower2 q A ↔ 0 < q ∧ A.det ≠ 0 ∧ q • A ∈ intMatrixSubring n ∧ q • A⁻¹ ∈ intMatrixSubring n := by
  simp only [Lower2, Nat.cast_smul_eq_nsmul]
  exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, x, y⟩ => ⟨⟨a, x⟩, b, y⟩, fun ⟨⟨a, x⟩, b, y⟩ => ⟨a, b, x, y⟩⟩)
theorem eqv_one_iff : Eqv p N A 1 ↔ ∃ j : ℕ, ∃ S ∈ intMatrixSubring n, p ^ j • (A - 1) = N • S := by
  simp only [Eqv, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ => ⟨fun ⟨a, x⟩ => ⟨_, ⟨a, rfl⟩, x⟩, fun ⟨_, ⟨a, e⟩, x⟩ => ⟨a, x.trans (congrArg _ e.symm)⟩⟩
theorem equivariant_of_mem_approxClosure (h : g ∈ approxClosure D p E N) : D.EquivariantBasisChanges D g := equivariantBasisChanges_of_hom_det h.1 h.2.1.choose_spec.2.2.1
theorem evalPolynomial_mem_entrywiseBound (γ : IntGL n) : castMap2 γ ∈ intMatrixSubring n := ⟨γ.1, rfl⟩
theorem evalPolynomial_mul_inv (γ : IntGL n) : castMap2 γ * castMap2 γ⁻¹ = 1 := (map_mul (height_mul2 n) _ _).symm.trans ((congrArg _ γ.mul_inv).trans (map_one _))
theorem exists_div_of_coprime_smul (a : A ∈ intMatrixSubring n) (s : S ∈ intMatrixSubring n) (c : N.Coprime q) (e : q • A = N • S) : ∃ T ∈ intMatrixSubring n, A = N • T := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 c
  refine ⟨_, add_mem (zsmul_mem a x) (zsmul_mem s y), ?_⟩
  rw [smul_add, smul_comm N y, ← e, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ x, h, one_smul]
theorem conj_mem_approxClosure {γ δ : IntGL D.n} {M : ℕ} (a : γ ∈ D.level2 M) (b : δ ∈ D.level2 M) (c : γ * δ ∈ D.level2 N) (h : g ∈ approxClosure D p E N) :
    castMap2 γ * g * castMap2 δ ∈ approxClosure D p E N := by
  have i := basisChange_mul (basisChange_mul (basisChange_of_mem_congruence a) (equivariant_of_mem_approxClosure h)) (basisChange_of_mem_congruence b)
  obtain ⟨-, ⟨j, l, d⟩, e⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := intMatrix_denom_iff.1 d
  obtain ⟨m, S, s, e⟩ := eqv_one_iff.1 e
  obtain ⟨T, t, c⟩ := exists_integral_of_congr_one (congr_one_of_mem_congruence c)
  replace c : castMap2 γ * castMap2 δ = 1 + N • T := (map_mul (height_mul2 _) _ _).symm.trans c
  refine ⟨i.2.2, ⟨j, l, intMatrix_denom_iff.2 ⟨q0, (isUnit_det_of_basisChange i).ne_zero, ?_, ?_⟩⟩, eqv_one_iff.2 ⟨m, _, add_mem
    (mul_mem (mul_mem (evalPolynomial_mem_entrywiseBound γ) s) (evalPolynomial_mem_entrywiseBound δ)) (nsmul_mem t (p ^ m)), ?_⟩⟩
  · rw [← smul_mul_assoc, ← mul_smul_comm]
    exact mul_mem (mul_mem (evalPolynomial_mem_entrywiseBound γ) d1) (evalPolynomial_mem_entrywiseBound δ)
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (evalPolynomial_mul_inv γ), inv_eq_right_inv (evalPolynomial_mul_inv δ), ← mul_smul_comm,
      ← smul_mul_assoc]
    exact mul_mem (evalPolynomial_mem_entrywiseBound _) (mul_mem d2 (evalPolynomial_mem_entrywiseBound _))
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← e, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, mul_sub,
      sub_mul, mul_one, c]
    congr 1
    abel

theorem weightLevelSet : SchemeClassFromZeroBound := by
  intro D p E N pp c
  classical
  refine ⟨fun g h γ a => ⟨conj_mem_approxClosure a (inv_mem a) (by rw [mul_inv_cancel]; exact one_mem _) h, fun b => ?_⟩, ?_⟩
  · have := conj_mem_approxClosure b (one_mem _) (by rwa [mul_one]) h
    rwa [show castMap2 (1 : IntGL D.n) = 1 from map_one (height_mul2 _), mul_one] at this
  rcases eq_or_ne E 0 with rfl | hEPos8
  · exact ⟨∅, Nat.zero_le _, by simp, fun g ⟨_, ⟨j, l, _⟩, _⟩ => ((pow_pos pp.pos j).not_ge l).elim⟩
  obtain ⟨j, l, d⟩ : ∃ j, p ^ j ≤ E ∧ ∀ g ∈ approxClosure D p E N, p ^ j • g ∈ intMatrixSubring _ ∧ ∃ B, height_mul2 _ B = p ^ j • g⁻¹ :=
    ⟨Nat.log p E, Nat.pow_log_le_self p hEPos8, fun g ⟨_, ⟨j, l, d⟩, _⟩ => by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le pp.one_lt l)
      rw [e, pow_add, mul_smul, mul_smul]
      exact ⟨nsmul_mem (intMatrix_denom_iff.1 d).2.2.1 _, nsmul_mem (intMatrix_denom_iff.1 d).2.2.2 _⟩⟩
  choose! d B hB using d
  have q0 := pow_pos pp.pos j
  haveI : NeZero (p ^ j * p ^ j) := ⟨by positivity⟩
  let κ := fun g => (B g).map (Int.castRingHom (ZMod (p ^ j * p ^ j)))
  refine ⟨(Finset.univ.filter fun b => ∃ g ∈ approxClosure D p E N, κ g = b).image (Function.invFunOn κ (approxClosure D p E N)),
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_), fun g h => ?_, fun g h => ?_⟩
  · rw [show Fintype.card (SquareMatrix D.n (ZMod (p ^ j * p ^ j))) = ((p ^ j * p ^ j) ^ D.n) ^ D.n by
      simp [Matrix, ZMod.card], ← pow_mul, ← sq, ← sq, ← pow_mul (p ^ j)]
    exact Nat.pow_le_pow_left l _
  · obtain ⟨b, m, rfl⟩ := Finset.mem_image.1 h
    exact Function.invFunOn_mem (Finset.mem_filter.1 m).2
  obtain ⟨h₀, e⟩ := Function.invFunOn_pos (f := κ) ⟨g, h, rfl⟩
  refine Exists.imp (fun γ a => ⟨a.1, _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, h, rfl⟩), a.2⟩)
    (?_ : ∃ γ ∈ D.level2 N, g = castMap2 γ * Function.invFunOn κ (approxClosure D p E N) (κ g))
  generalize Function.invFunOn κ (approxClosure D p E N) (κ g) = g₀ at h₀ e
  obtain ⟨W, w, e⟩ := congr_iff_exists_integral_diff.1 (congr_iff_reduce_eq2.2 e)
  rw [hB g h, hB g₀ h₀, mul_smul, ← smul_add] at e
  have u := isUnit_det_of_basisChange (equivariant_of_mem_approxClosure h₀)
  obtain ⟨m, S, s, e1⟩ := eqv_one_iff.1 h.2.2
  obtain ⟨m₀, S₀, s₀, e2⟩ := eqv_one_iff.1 h₀.2.2
  obtain ⟨T, t, hTProp2⟩ := exists_div_of_coprime_smul (A := g * g₀⁻¹ - 1) (q := p ^ m * p ^ m₀ * p ^ j) (by
      rw [eq_of_nat_smul_eq q0 e, mul_add, mul_nonsing_inv _ (isUnit_det_of_basisChange (equivariant_of_mem_approxClosure h)), add_sub_cancel_left, mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem (d g h) w) (mul_mem (sub_mem (nsmul_mem s (p ^ m₀)) (nsmul_mem s₀ (p ^ m))) ⟨_, hB g₀ h₀⟩)
    (by rw [← pow_add, ← pow_add]; exact c.pow_right _) (by
      rw [← smul_mul_assoc, smul_sub N, smul_comm N, smul_comm N, ← e1, ← e2, smul_comm (p ^ m₀), ← smul_sub, ← smul_sub,
        smul_smul, smul_mul_smul_comm, sub_sub_sub_cancel_right, sub_mul, mul_nonsing_inv _ u])
  obtain ⟨γ, a, b⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul (equivariant_of_mem_approxClosure h) (basisChange_inv (equivariant_of_mem_approxClosure h₀))) t (eq_add_of_sub_eq' hTProp2)
  exact ⟨γ, a, by rw [b, nonsing_inv_mul_cancel_right _ _ u]⟩

theorem solve_for_b {R : Type} [Ring R] {a b u u' s t : R} (h : a = b * u + s) (h' : u * u' = 1 + t) : b = a * u' - s * u' - b * t := by
  rw [h, add_mul, mul_assoc, h']; noncomm_ring

theorem sigma_equivariant (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws) : transferAcrossDomain := by
  intro D C σ y u p E N _ ⟨hInputLeft, hInputMiddle, _⟩ mk α h
  obtain ⟨u', wf, mk', fl⟩ := (LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ y y u mk).1
  obtain ⟨x, v, m, c⟩ := ((C.lin N _ _ _ _ hInputLeft hInputMiddle mk').choose_spec.2 _ (h.1.2 y (C.wf _ _ _ _ mk).1)).1
  obtain ⟨β, i, ⟨d, A, B, d0, hA, hB, hBetaRelation⟩, rfl, -⟩ := hk D D _ _ _ α y y x u' v (pc D D C C) (equivariant_of_mem_approxClosure h) mk' m
  refine ⟨β, ?_, (fl N hInputLeft _ _).2 ⟨v, m, c⟩⟩
  obtain ⟨v', -, hInvProp⟩ := C.inv _ _ _ _ m
  obtain ⟨e, B', -, e0, hB', -⟩ := LinearGroup.exists_common_denominator_matrix β⁻¹ 0
  have M0 : 0 < d * (N * e) := by positivity
  have hNDvd : N ∣ d * (N * e) := (dvd_mul_right N e).mul_left d
  obtain ⟨S, s, hSProp⟩ := congr_iff_exists_integral_diff.1 (hBetaRelation _ M0)
  obtain ⟨T, t, hTProp⟩ := exists_integral_of_congr_one (wf.inv _ M0).1
  obtain ⟨T', t', hOtherTProp⟩ := exists_integral_of_congr_one (congr_one_mul_comm (hInvProp _ M0))
  obtain ⟨W, w, hWProp⟩ := congr_iff_exists_integral_diff.1 (sameValueAt_trans (sameValueAt_symm ((C.wf _ _ _ _ m).2.2.2.1 N _ M0 hNDvd)) (sameValueAt_trans c (wf.action_entry_compatible N _ M0 hNDvd).2))
  rw [Nat.cast_smul_eq_nsmul] at hA hB hB'
  rw [map_mul, map_mul, show height_mul2 _ A = _ from hA, show height_mul2 _ B = _ from hB, mul_smul_comm, smul_mul_assoc, mul_smul,
    ← smul_add] at hSProp
  replace hSProp := eq_of_nat_smul_eq d0 hSProp
  rw [map_mul] at hTProp hOtherTProp
  have z := fun A : SquareMatrix D.n ℤ => (height_mul2 D.n).mem_range_self A
  have hSmulBetaMem : d • β ∈ intMatrixSubring _ := ⟨B, hB⟩
  have hSmulBetaInvMem : e • β⁻¹ ∈ intMatrixSubring _ := ⟨B', hB'⟩
  have huSpec := z (u (d * (N * e)))
  have huOtherSpec := z (u' (d * (N * e)))
  have hvSpec := z (v (d * (N * e)))
  have hvOtherSpec := z (v' (d * (N * e)))
  generalize height_mul2 _ (u _) = U at hTProp huSpec
  generalize height_mul2 _ (u' _) = U' at hSProp hTProp hWProp huOtherSpec
  generalize height_mul2 _ (v _) = V at hSProp hOtherTProp hWProp hvSpec
  generalize height_mul2 _ (v' _) = V' at hOtherTProp hvOtherSpec
  obtain ⟨R, r, f1⟩ : ∃ R ∈ intMatrixSubring D.n, β = V * α * U - N • R := ⟨_, nsmul_mem (add_mem (mul_mem s huSpec) (mul_mem hSmulBetaMem t)) e,
    (solve_for_b hSProp hTProp).trans (by simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_sub, mul_comm d, mul_assoc N])⟩
  have hDerived := isUnit_det_of_basisChange (equivariant_of_mem_approxClosure h)
  obtain ⟨-, ⟨j, l, hIndexProp⟩, ev⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := intMatrix_denom_iff.1 hIndexProp
  obtain ⟨m, Y, hY, ev⟩ := eqv_one_iff.1 ev
  refine ⟨i.2.2, ⟨j, l, intMatrix_denom_iff.2 ⟨q0, (isUnit_det_of_basisChange i).ne_zero, ?_, ?_⟩⟩, eqv_one_iff.2 ⟨m, _, add_mem (mul_mem (mul_mem hvSpec hY) huSpec)
    (nsmul_mem (sub_mem (add_mem (nsmul_mem t (d * e)) (mul_mem w huSpec)) r) (p ^ m)), ?_⟩⟩
  · rw [f1, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem hvSpec d1) huSpec) (nsmul_mem (nsmul_mem r _) _)
  · have f2 : (U' + N • (e • β⁻¹ * S)) * α⁻¹ = β⁻¹ * V + 0 := by
      rw [add_zero, ← mul_nonsing_inv_cancel_right _ (β⁻¹ * V) hDerived, mul_assoc β⁻¹, hSProp, mul_add,
        nonsing_inv_mul_cancel_left _ _ (isUnit_det_of_basisChange i), mul_smul_comm, mul_smul, smul_mul_assoc]
    have hInvMulSmul : β⁻¹ * (d * (N * e)) • T' = (d * N) • (e • β⁻¹ * T') := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have hReduced := solve_for_b f2 hOtherTProp
    rw [hInvMulSmul, zero_mul, sub_zero] at hReduced
    generalize e • β⁻¹ = Z at hReduced hSmulBetaInvMem
    rw [hReduced, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem (add_mem huOtherSpec (nsmul_mem (mul_mem hSmulBetaInvMem s) _)) d2) hvOtherSpec) (nsmul_mem (nsmul_mem (mul_mem hSmulBetaInvMem t') _) _)
  · rw [smul_add N, ← smul_mul_assoc, ← mul_smul_comm, ← ev, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, f1, mul_sub,
      sub_mul, mul_one, smul_sub N, smul_add N, smul_smul, mul_left_comm N, ← smul_mul_assoc, ← sub_eq_of_eq_add' hWProp,
      ← sub_eq_of_eq_add' hTProp, sub_mul]
    congr 1
    abel

end PureShimura2.AlgebraicIdempotentExists.Q
