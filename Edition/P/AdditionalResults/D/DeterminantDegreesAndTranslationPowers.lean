/- Reading edition
Factors positive determinants into prime powers and complementary degrees, then derives
conditions ensuring a transformed translation matrix is nonscalar with prescribed
twenty-fourth power.
-/

module
public import P.AdditionalResults.F.FrameTranslationsAndInertia

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.H
variable {P Q : SixthRootPoint} {σ ρ : ℂ ≃+* ℂ} {p N : ℕ} {O : ValuationSubring ℂ} {X Y Z : EntrywiseBound} {τ : ℍ}

theorem primeToPart_eq_of_det_eq_pow_mul (hp : p.Prime) {a n : ℕ} (h : X.det = (p ^ a * n : ℕ)) (hn : ¬p ∣ n) : detCoprimePart p X = n := by
  rw [detCoprimePart, h, Int.natAbs_natCast, Nat.ordCompl_pow_mul_of_not_dvd a hp hn]

theorem det_eq_prime_pow_mul_primeToPart (p : ℕ) (h : 0 < X.det) : X.det = (p ^ X.det.natAbs.factorization p * detCoprimePart p X : ℕ) := by
  rw [detCoprimePart, Nat.ordProj_mul_ordCompl_eq_self, Int.natAbs_of_nonneg h.le]

theorem exists_sl2_of_affineCompatible_chain (hp : p.Prime) (c : IsogenyDegreeCompatible p τ) {t : Fin 3 → ℍ} (ht : ∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modularJ τ) = modularJ (t k))
    (a : IsPrimitiveMatrix X) (b : IsPrimitiveMatrix Y) (hX : IsMobiusTransform X (t 0) (t 1)) (hY : IsMobiusTransform Y (t 1) (t 2)) (e : Y.det = X.det)
    (k : ¬(p : ℤ) ∣ X.det ∨ ¬(p : ℤ) ^ 2 ∣ X.det ∧ reduceMod p (Y * X) = 0) :
    ∃ g : SL(2, ℤ), Y * X = X.det • g.1 ∧ t 2 = g • t 0 := by
  have m := affineCompatible_mul hY hX
  obtain ⟨l, Z, hZProp, pr, z⟩ := exists_primitive_smul m.1.ne'
  have hDetProp := (affineCompatible_smul_iff hZProp).1 (z ▸ m)
  have d := congrArg det z
  rw [det_mul, e, det_smul, Fintype.card_fin] at d
  have q := (c t X Y Z ht a b pr hX hY hDetProp).2
  rw [show detCoprimePart p Y = detCoprimePart p X by rw [detCoprimePart, detCoprimePart, e], Nat.gcd_self, sq, mul_eq_right₀ (mul_self_ne_zero.2
    (show detCoprimePart p X ≠ 0 from (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 hX.1.ne')).ne'))] at q
  have pi := Nat.prime_iff_prime_int.1 hp
  have hZDet : Z.det = 1 := by
    have f := det_eq_prime_pow_mul_primeToPart p hDetProp.1
    rw [q, mul_one] at f
    by_contra n
    have hPDvdDet : (p : ℤ) ∣ Z.det := f ▸ Int.natCast_dvd_natCast.2 (dvd_pow_self p fun z => n (by simpa [z] using f))
    have hDvdCase := (pi.dvd_or_dvd (d ▸ hPDvdDet.mul_left _)).elim id id
    obtain ⟨witness, hCases21⟩ := k.resolve_left (not_not.2 hDvdCase)
    have := Fact.mk hp
    rw [z, reduce_smul3, smul_eq_zero] at hCases21
    rcases hCases21 with hCases21 | hCases21
    · obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hCases21
      obtain ⟨x, hx⟩ := hDvdCase
      rw [hx] at d witness
      have : x * x = l ^ 2 * Z.det := mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) (by linear_combination d)
      exact witness (sq (p : ℤ) ▸ mul_dvd_mul_left _ ((pi.dvd_or_dvd (this ▸ hPDvdDet.mul_left _)).elim id id))
    · exact pi.not_unit (pr p (Z.map (· / (p : ℤ))) (Matrix.ext fun i j => (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun hCases21 i) j))).symm))
  rw [hZDet, mul_one, sq] at d
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g.1 = Z := ⟨⟨Z, hZDet⟩, rfl⟩
  have := affineCompatible_target_unique hDetProp (affineCompatible_sl2_smul g _)
  rcases mul_self_eq_mul_self_iff.1 d with d | d
  · exact ⟨g, d ▸ z, this⟩
  · exact ⟨-g, by rw [d, z, SpecialLinearGroup.coe_neg, neg_smul_neg], by rwa [ModularGroup.SL_neg_smul]⟩

theorem exists_frame_translationBound_of_smul (n : 1 < N) {M : ModMatrix N} (h : GaloisTorsionMatrix σ P Q N M) {g : SL(2, ℤ)} (e : Q.τ = g • τ) :
    ∃ R : SixthRootPoint, R.τ = τ ∧ R.c₄ = Q.c₄ ∧ R.c₆ = Q.c₆ ∧ ∀ N M, 1 < N → GaloisTorsionMatrix σ P Q N M → GaloisTorsionMatrix σ P R N (reduceMod N g.1.adjugate * M) := by
  obtain ⟨R, a, b⟩ := exists_frame_smul_translationBound g⁻¹ Q
  exact ⟨R, by rw [a, e, inv_smul_smul], (b N n).1.symm, (b N n).2.1.symm, fun N M n h => translation_trans h (b N n)⟩

variable (S : TorsionIntegralDistinct) (C : GaloisConjugateTorsion) (I : GaloisTransportOfMatrices) (hp : p.Prime) (c : IsogenyDegreeCompatible p P.τ) (cm : WithoutComplexMultiplication2 P.τ) (pr : IsPrimitiveMatrix X)
  (hX : IsMobiusTransform X P.τ Q.τ) (d : ¬(p : ℤ) ∣ X.det)
include C I hp c cm pr hX d

theorem exists_frame_sq_translationBound (h4 : σ P.c₄ = Q.c₄) (h6 : σ P.c₆ = Q.c₆) : ∃ R : SixthRootPoint, R.τ = P.τ ∧ ∀ N M, 1 < N → IsUnit (X.det : ZMod N) →
    GaloisTorsionMatrix σ P Q N M → ∃ B, GaloisTorsionMatrix (σ.trans σ) P R N B ∧ ((reduceMod N X.adjugate * M) ^ 2 = (X.det : ZMod N) • B ∨
      (reduceMod N X.adjugate * M) ^ 2 = -((X.det : ZMod N) • B)) := by
  obtain ⟨Q', hQProp, hQRel⟩ := (C σ Q).1
  have j : σ (modularJ P.τ) = modularJ Q.τ := by rw [modularJ_eq, modularJ_eq, map_pow, h4]
  have j' : σ (modularJ Q.τ) = modularJ Q'.τ := by rw [modularJ_eq, modularJ_eq, map_pow, hQProp]
  obtain ⟨Y, hY, e, hYEq, k⟩ := I σ P Q Q Q' X cm hX j j'
  obtain ⟨g, g1, g2⟩ := exists_sl2_of_affineCompatible_chain hp c (t := ![P.τ, Q.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩,
    Fin.forall_fin_two.2 ⟨⟨σ, j⟩, σ.trans σ, (congrArg σ j).trans j'⟩⟩) pr (hYEq pr) hX hY e (.inl d)
  obtain ⟨R, a, b⟩ := exists_frame_smul_translationBound g⁻¹ Q'
  refine ⟨R, by rw [a, show Q'.τ = g • P.τ from g2, inv_smul_smul], fun N M n u h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨M', h', -⟩ := ((C σ Q).2 Q' ((C σ P).2 Q cm h4 h6).1 hQProp hQRel).2 N n
  refine ⟨reduceMod N (g⁻¹).1 * (M' * M), (translation_trans (translation_trans h h') (b N n) :), ?_⟩
  have a1 : (reduceMod N X).adjugate * (reduceMod N Y).adjugate = (X.det : ZMod N) • reduceMod N (g⁻¹).1 := by
    rw [← adjugate_mul_distrib, ← reduceMod_mul2, g1, reduce_smul3, adjugate_smul, ← reduce_adjugate]; simp
  have a2 : (X.det : ZMod N) • (reduceMod N X.adjugate * M) ^ 2 =
      (X.det : ZMod N) • (reduceMod N (g⁻¹).1 * (reduceMod N Y * M) * (reduceMod N X).adjugate * M) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← a1, mul_assoc _ _ (_ * M), ← mul_assoc _ _ M,
      adjugate_mul, det_reduce, e, reduce_adjugate, sq]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [u.smul_left_cancel] at a2
  refine (k N M M' n h h').imp (fun k => ?_) fun k => ?_ <;>
    simp only [a2, k, mul_neg, neg_mul, mul_assoc, ← mul_assoc (reduceMod N X), mul_adjugate, det_reduce, smul_mul_assoc,
      mul_smul_comm, one_mul]

include S

theorem reduction_pow_twentyfour_eq_and_not_scalar [Fact p.Prime] {q : ℕ} [Fact q.Prime] (hTwoLt4 : (2 : ZMod q) ≠ 0) (p2 : (2 : ZMod p) ≠ 0)
    (hq : X.det = 1 ∨ ¬IsSquare (X.det : ZMod q)) (o : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O) (op : (6 * p : ℂ)⁻¹ ∈ O)
    (co : P.c₄ ∈ O) {M : ModMatrix p} {M' : ModMatrix (p * q)} (h : GaloisTorsionMatrix σ P Q p M) (h' : GaloisTorsionMatrix σ P Q _ M') (m : M'.det = 1)
    (hFixes11 : FixesTorsionXModuloNonunits O σ P p) (hFixesSquare : FixesTorsionXModuloNonunits O (σ.trans σ) P p) (hFixesProduct : FixesTorsionXModuloNonunits O (σ.trans σ) P (p * q))
    (ne : (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆)) :
    (reduceMod p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, reduceMod p X.adjugate * M ≠ k • 1 := by
  have p1 := hp.one_lt
  have q0 := (Fact.out : q.Prime)
  have n1 : 1 < p * q := one_lt_mul'' p1 q0.one_lt
  have u : (X.det : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d
  obtain ⟨R, r, k⟩ := exists_frame_sq_translationBound C I hp c cm pr hX d h.1 h.2.1
  obtain ⟨B, hBProp, hBBound⟩ := k p M p1 u.isUnit h
  obtain ⟨s1, s2⟩ := target_matches S p1 op co r hBProp hFixesSquare
  have mm := translation_matrix_eq_or_neg S p1 h (translation_reduce_mod_factor hp.pos q0.pos h')
  have hMDet : M.det = 1 := by
    have := (ZMod.castHom (dvd_mul_right p q) (ZMod p)).map_det M'
    rw [m, map_one] at this
    rcases mm with e | e <;> rw [e] <;> simpa [det_neg] using this.symm
  refine ⟨?_, fun t e => ?_⟩
  · have : B ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul]; rcases s1 with e | e <;> simp [e]
    rw [show 24 = 2 * 12 from rfl, pow_mul]
    rcases hBBound with e | e <;> simp only [e, Even.neg_pow (n := 12) (by decide), smul_pow, this]
  have t2 : (X.det : ZMod p) = t ^ 2 := by simpa [reduce_adjugate, det_reduce, hMDet, det_adjugate] using congrArg det e
  rcases hq with hq | hq
  · obtain ⟨R, a, b, f, g⟩ := exists_frame_translationBound_of_smul p1 h (affineCompatible_target_unique hX (affineCompatible_sl2_smul ⟨X, hq⟩ _))
    rw [hq, Int.cast_one, eq_comm, sq_eq_one_iff] at t2
    obtain rfl := (target_matches S p1 op co a (g p M p1 h) hFixes11).2.2 (t2.imp (fun t => e.trans (by simp [t]))
      fun t => e.trans (by simp [t]))
    exact ne (Prod.ext b.symm f.symm)
  have e2 : (reduceMod p X.adjugate * M) ^ 2 = (X.det : ZMod p) • 1 := by rw [e, smul_pow, one_pow, t2]
  obtain rfl := s2.2 (hBBound.imp (fun b => (smul_right_injective _ u (e2.symm.trans b)).symm) fun b =>
    neg_eq_iff_eq_neg.1 (smul_right_injective _ u ((smul_neg _ _).trans (b.symm.trans e2))))
  have hXDetNe : (X.det : ZMod q) ≠ 0 := fun z => hq (z ▸ IsSquare.zero)
  obtain ⟨B', c1, c2⟩ := k _ M' n1 ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 d).mul_left
      ((Nat.prime_iff_prime_int.1 q0).coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hXDetNe)))) h'
  have hTargetEq := (target_matches S n1 o co rfl c1 hFixesProduct).2.1 rfl
  have mp : ∀ {r : ℕ} (f : ZMod (p * q) →+* ZMod r) (s : ℤ), (reduceMod _ X.adjugate * M') ^ 2 = (s : ZMod (p * q)) • 1 →
      (reduceMod r X.adjugate * M'.map f) ^ 2 = (s : ZMod r) • 1 := fun f s e => by
    have := congrArg f.mapMatrix e
    rw [map_pow, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul, ← this]
    congr 2; ext; simp
  have : (reduceMod _ X.adjugate * M') ^ 2 = (X.det : ZMod (p * q)) • 1 ∨
      (reduceMod _ X.adjugate * M') ^ 2 = ((-X.det : ℤ) : ZMod (p * q)) • 1 := by
    rcases c2 with a | a <;> rcases hTargetEq with b | b <;> simp [a, b]
  rcases this with a | a
  · have a1 := mp (ZMod.castHom (dvd_mul_left q p) (ZMod q)) _ a
    have a2 : (reduceMod q X.adjugate * M'.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))).det = X.det := by
      have := (ZMod.castHom (dvd_mul_left q p) (ZMod q)).map_det M'
      rw [m, map_one, RingHom.mapMatrix_apply] at this
      simp [reduce_adjugate, det_reduce, ← this, det_adjugate]
    generalize reduceMod q X.adjugate * _ = A at a1 a2
    rw [det_fin_two] at a2
    simp [sq, matrix_ext_iff_entries, mul_apply] at a1
    exact hq ⟨(A 0 0 + A 1 1) / 2, by field_simp; linear_combination -a1.1 - a1.2.2.2 - 2 * a2⟩
  · have a1 := mp (ZMod.castHom (dvd_mul_right p q) (ZMod p)) _ a
    have : (X.det : ZMod p) • (1 : ModMatrix p) = ((-X.det : ℤ) : ZMod p) • 1 := by
      rw [← a1, ← e2]; rcases mm with e | e <;> simp [e]
    have := (matrix_ext_iff_entries.1 this).1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_neg] at this
    exact mul_ne_zero p2 u (by linear_combination this)

end LargeGaloisImages.H
