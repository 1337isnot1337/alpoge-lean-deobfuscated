/- Reading edition
Combines rigidity for compatible matrices of equal determinant with a squarefree sum
estimate to bound the sum of inverse fourth powers of selected degrees over field
embeddings.
-/

module
public import P.AdditionalResults.A.AdmissibleMatrixCoverBounds
public import P.AdditionalResults.P.PrimitiveMatrixTransportAndReduction

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace LargeGaloisImages.H
noncomputable section

variable {p : ℕ} [Fact p.Prime] {φ : ModMatrix p}

theorem plane_norm_of_mul_eq_smul {h : ModMatrix p} {t : ZMod p} (tr : φ.trace = 0) (d : h.det ≠ 0) (e : h * φ = t • φ) : CommutesUpToScalar φ h := by
  have a : φ.adjugate = -φ := by
    rw [trace_fin_two] at tr
    simp [matrix_ext_iff_entries, adjugate_fin_two, eq_neg_of_add_eq_zero_left tr]
  have b := congrArg (adjugate · * h) e
  simp only [adjugate_mul_distrib, adjugate_smul, a, mul_assoc, adjugate_mul, Fintype.card_fin, mul_smul_one,
    smul_mul_assoc, neg_mul, smul_neg, neg_inj, Nat.add_one_sub_one, pow_one] at b
  exact ⟨t / h.det * t, by rw [mul_smul, ← b, smul_smul, div_mul_cancel₀ _ d, e]⟩

theorem rigidity_of_equal_determinants {P Q Q' : SixthRootPoint} {σ σ' : ℂ ≃+* ℂ} {M M' : ModMatrix p} {X X' : EntrywiseBound} (cm : WithoutComplexMultiplication2 P.τ) (n0 : φ ≠ 0)
    (tr : φ.trace = 0) (c : IsogenyDegreeCompatible p P.τ) (r : GaloisTorsionMatrix σ P Q p M) (r' : GaloisTorsionMatrix σ' P Q' p M') (a : IsPrimitiveMatrix X) (a' : IsPrimitiveMatrix X')
    (b : IsMobiusTransform X P.τ Q.τ) (b' : IsMobiusTransform X' P.τ Q'.τ) (t : IsAdmissibleDeterminant φ (M⁻¹ * reduceMod p X) X.det)
    (t' : IsAdmissibleDeterminant φ (M'⁻¹ * reduceMod p X') X'.det) (e : X'.det = X.det) :
    modularJ Q'.τ = modularJ Q.τ ∧ (Q'.c₄ = Q.c₄ → Q'.c₆ = Q.c₆ → GaloisNormalizes (σ'.trans σ.symm) P.τ φ ∧
      σ'.trans σ.symm P.c₄ = P.c₄ ∧ σ'.trans σ.symm P.c₆ = P.c₆) := by
  have hp := (Fact.out : p.Prime)
  have u := r.2.2.1
  have u' := r'.2.2.1
  rw [e] at t'
  obtain ⟨g, g1, g2⟩ := exists_sl2_of_affineCompatible_chain hp c (t := ![Q.τ, P.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨σ, conjugate_j_of_translation r⟩,
    Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, σ', conjugate_j_of_translation r'⟩⟩) (D.primitive_adjugate a) a' (affineCompatible_adjugate2 b) b' (e.trans D.det_adjugate_two.symm) (by
      rw [D.det_adjugate_two]
      rcases t with t | ⟨z, d, d2, k, hk⟩
      · exact .inl t.1
      obtain ⟨-, -, -, k', hk'⟩ := t'.resolve_left (·.1 d)
      refine .inr ⟨d2, ?_⟩
      rw [reduceMod_mul2, reduce_adjugate, ← mul_nonsing_inv_cancel_left M (reduceMod p X) u, ← mul_nonsing_inv_cancel_left M' (reduceMod p X') u',
        hk, hk', adjugate_mul_distrib, adjugate_smul, mul_assoc, ← mul_assoc (k' • φ), smul_mul_smul_comm,
        mul_adjugate, z]
      simp)
  replace g2 : Q'.τ = g • Q.τ := g2
  refine ⟨(D.modularJ_eq (g2 ▸ affineCompatible_sl2_smul g Q.τ) g.2).symm, fun h4 hComparison => ?_⟩
  have x : X' = g.1 * X := smul_right_injective _ b.1.ne' (by
    have := congrArg (· * X) g1
    simpa only [mul_assoc, adjugate_mul, mul_smul_one, D.det_adjugate_two, smul_mul_assoc] using this)
  obtain ⟨R, hRCondition, hRTransform, hRRelation, hR⟩ := exists_frame_translationBound_of_smul hp.one_lt r' g2
  obtain rfl := eq_of_tau_c4_c6_eq (D.non_cm_of_affine_compatible cm b) hRCondition (hRTransform.trans h4) (hRRelation.trans hComparison)
  have k := translation_trans (hR p M' hp.one_lt r') (translation_symm r)
  have y : M⁻¹ * (reduceMod p g.1.adjugate * M') * (M'⁻¹ * reduceMod p X') = M⁻¹ * reduceMod p X := by
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ u', ← reduceMod_mul2, x, ← mul_assoc, adjugate_mul, g.2,
      one_smul, one_mul]
  have n : M'⁻¹ * reduceMod p X' ≠ 0 := fun z => D.periods_ne_zero (l := p) a' (by
    rw [← mul_nonsing_inv_cancel_left M' (reduceMod p X') u', z, mul_zero])
  have dt : (M'⁻¹ * reduceMod p X').det = M'⁻¹.det * X.det := by rw [det_mul, det_reduce, e]
  generalize M⁻¹ * (reduceMod p g.1.adjugate * M') = h at k y
  generalize M'⁻¹ * reduceMod p X' = A' at y n dt t'
  obtain ⟨s, hs⟩ : CommutesUpToScalar φ h := by
    rcases t with t | ⟨z, d, d2, l, hl⟩
    · have d : A'.det ≠ 0 := dt ▸ mul_ne_zero (isUnit_nonsing_inv_det _ u').ne_zero
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 t.1)
      have := t.2.mul ((t'.resolve_right (t.1 ·.2.1)).2.adjugate2 n0 d)
      rw [← y, mul_assoc, mul_adjugate, mul_smul_one] at this
      exact this.of_smul2 d
    · obtain ⟨-, -, -, l', rfl⟩ := t'.resolve_left (·.1 d)
      refine plane_norm_of_mul_eq_smul (t := l'⁻¹ * l) tr k.2.2.1.ne_zero ?_
      rw [mul_smul, ← hl, ← y, mul_smul_comm, inv_smul_smul₀ (left_ne_zero_of_smul n)]
  exact ⟨⟨P, P, h, s, rfl, rfl, k, hs⟩, k.1, k.2.1⟩

theorem embedding_degree_sum_bound (I : GaloisTransportOfMatrices) (hReciprocalSum : SquarefreeReciprocalSumBound) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {P : SixthRootPoint} {j : K}
    (hj : ι j = modularJ P.τ) (st : TracelessNonCMWitness ι P.τ φ) (c : IsogenyDegreeCompatible p P.τ) (hd : finrank ℚ K ≤ p)
    (hf : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ GaloisNormalizes σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆)
    (σ : (K →+* ℂ) → ℂ ≃+* ℂ) (Q : (K →+* ℂ) → SixthRootPoint) (M : (K →+* ℂ) → ModMatrix p) (X : (K →+* ℂ) → EntrywiseBound)
    (hσ : ∀ e x, σ e (ι x) = e x) (hr : ∀ e, GaloisTorsionMatrix (σ e) P (Q e) p (M e))
    (hX : ∀ e, (∀ Y, ¬IsMobiusTransform Y P.τ (Q e).τ) ∨ IsPrimitiveMatrix (X e) ∧ IsMobiusTransform (X e) P.τ (Q e).τ) :
    ∑ e, (if IsMobiusTransform (X e) P.τ (Q e).τ ∧ IsAdmissibleDeterminant φ ((M e)⁻¹ * reduceMod p (X e)) (X e).det then
      (detCoprimePart p (X e) : ℝ) ^ (-1 / 4 : ℝ) else 0) ≤ 12 * exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) := by
  have pr : ∀ e Y, IsMobiusTransform Y P.τ (Q e).τ → IsPrimitiveMatrix (X e) ∧ IsMobiusTransform (X e) P.τ (Q e).τ := fun e Y h =>
    (hX e).resolve_left (· Y h)
  have hJTauEqEmbedding : ∀ e, modularJ (Q e).τ = e j := fun e => by rw [← conjugate_j_of_translation (hr e), ← hj, hσ]
  let s := (Finset.univ.filter fun e => IsMobiusTransform (X e) P.τ (Q e).τ).image fun e => detCoprimePart p (X e)
  have hAdjugateDegree : ∀ Y : EntrywiseBound, detCoprimePart p Y.adjugate = detCoprimePart p Y := fun Y => by rw [detCoprimePart, detCoprimePart, D.det_adjugate_two]
  have cl : ∀ e e', IsMobiusTransform (X e) P.τ (Q e).τ → IsMobiusTransform (X e') P.τ (Q e').τ → Squarefree (detCoprimePart p (X e)) ∧
      detCoprimePart p (X e) * detCoprimePart p (X e') / (detCoprimePart p (X e)).gcd (detCoprimePart p (X e')) ^ 2 ∈ s := fun e e' b b' => by
    obtain ⟨Z, hZCondition, hZRelation⟩ := D.exists_primitive_compatible2 (affineCompatible_mul b' (affineCompatible_adjugate2 b))
    obtain ⟨hTripleCondition, hTripleRelation⟩ := c ![(Q e).τ, P.τ, (Q e').τ] _ _ Z (Fin.forall_fin_succ.2 ⟨⟨_, conjugate_j_of_translation (hr e)⟩,
      Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, _, conjugate_j_of_translation (hr e')⟩⟩) (D.primitive_adjugate (pr e _ b).1) (pr e' _ b').1 hZCondition
      (affineCompatible_adjugate2 b) b' hZRelation
    rw [hAdjugateDegree] at hTripleCondition hTripleRelation
    refine ⟨hTripleCondition, ?_⟩
    rw [← hTripleRelation, Nat.mul_div_cancel _ (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hTripleCondition.ne_zero)) 2)]
    obtain ⟨Y, hYMove, y2, hYRelation⟩ := D.move (σ := (σ e).symm) (t' := (Q ((σ e).symm.toRingHom.comp e')).τ) I
      (D.non_cm_of_affine_compatible st.cm b) hZRelation (conjugate_j_of_translation (translation_symm (hr e))) (by rw [hJTauEqEmbedding, hJTauEqEmbedding]; rfl)
    obtain ⟨x1, hFilter⟩ := pr _ _ hYMove
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hFilter⟩, ?_⟩
    rw [detCoprimePart, detCoprimePart, ← y2, Int.dvd_antisymm hFilter.1.le hYMove.1.le (D.primitive_det_dvd st.cm x1 hFilter hYMove) (D.primitive_det_dvd st.cm (hYRelation hZCondition) hYMove hFilter)]
  have h1 := hReciprocalSum s (Finset.forall_mem_image.2 fun e he => ⟨(cl e e (Finset.mem_filter.1 he).2
    (Finset.mem_filter.1 he).2).1, Finset.forall_mem_image.2 fun e' hEMem14 =>
      (cl e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 hEMem14).2).2⟩)
  have h2 : s.card ≤ p := Finset.card_image_le.trans ((Finset.card_le_univ _).trans
    ((NumberField.Embeddings.card K ℂ).trans_le hd))
  have h3 : log s.card ≤ log p := by
    rcases Nat.eq_zero_or_pos s.card with z | z
    · simpa [z] using log_natCast_nonneg p
    · exact log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 h2)
  have hFiniteEmbeddingBound : ∀ (F : Finset (K →+* ℂ)) (D : ℤ), (∀ e ∈ F, (IsMobiusTransform (X e) P.τ (Q e).τ ∧
      IsAdmissibleDeterminant φ ((M e)⁻¹ * reduceMod p (X e)) (X e).det) ∧ (X e).det = D) → F.card ≤ 6 := fun F D h => by
    have k := fun e (he : e ∈ F) e' (hEMem14 : e' ∈ F) => rigidity_of_equal_determinants st.cm st.ne st.tr c (hr e) (hr e')
      (pr _ _ (h e he).1.1).1 (pr _ _ (h e' hEMem14).1.1).1 (h e he).1.1 (h e' hEMem14).1.1 (h e he).1.2 (h e' hEMem14).1.2
      ((h e' hEMem14).2.trans (h e he).2.symm)
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, h0⟩
    · simp
    refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 3 (modularJ (Q e₀).τ)).toFinset ×ˢ
      (Polynomial.nthRoots 2 (modularJ (Q e₀).τ - 1728)).toFinset) (fun e => ((Q e).c₄, (Q e).c₆))
      (fun e he => ?_) fun e' hEMem14 e he w => ?_).trans ?_
    · rw [← (k e₀ h0 e he).1]
      simp [← modularJ_eq, ← j_sub_1728_eq_c6_sq2]
    · ext x
      have := (hf _).2 ((k e he e' hEMem14).2 (Prod.ext_iff.1 w).1 (Prod.ext_iff.1 w).2) x
      rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hσ, hσ] at this
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _))
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _))
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun e => detCoprimePart p (X e)) fun e he =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun a : ℕ => 12 * (a : ℝ) ^ (-1 / 4 : ℝ)) fun a _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ) ^ (-1 / 4 : ℝ)) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.card_filter_add_card_filter_not fun e => (p : ℤ) ∣ (X e).det]
    refine mod_cast Nat.add_le_add (hFiniteEmbeddingBound _ (p * a) fun e he => ?_) (hFiniteEmbeddingBound _ a fun e he => ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he <;>
      refine ⟨he.1.1, (he.1.1.2.det he.1.1.1.1).trans ?_⟩ <;> simp [he.2, he.1.2]
  · rw [← Finset.mul_sum]
    have := log_natCast_nonneg s.card
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    gcongr

end
end LargeGaloisImages.H
