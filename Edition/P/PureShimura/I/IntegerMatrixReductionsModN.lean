/- Reading edition
Relates congruences of integer matrices and vectors to equality of their reductions modulo
N, proves matrices agreeing modulo every N are equal, and transports scaled rational
partners along compatible actions.
-/

import P.PureShimura.C.CongruenceDifferenceQuotientLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix PureShimura2.normProduct
open L (ad_mul_vec_antisymm ad_rat_cast_real realMatrix_mulVec_cast ratMatrixToReal_mul)
namespace boundConstant
variable {D : Datum2} {C : D.ThetaFamilyData} {d M N n : ℕ} {α β β' : SquareMatrix D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' x x' : Vec2 D.n ℝ} {u v : ℕ → SquareMatrix D.n ℤ}
def r (N : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
def reduceMod2 (N : ℕ) (a : Vec2 n ℤ) : Vec2 n (ZMod N) := fun i => a i
theorem congr_iff_reduce_eq2 {A B : SquareMatrix n ℤ} : sameValueAt N A B ↔ r N A = r N B :=
  (forall₂_congr fun _ _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans Matrix.ext_iff
theorem vec_dvd_iff_reduce_eq {a b : Vec2 n ℤ} : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ reduceMod2 N a = reduceMod2 N b :=
  (forall_congr' fun _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans funext_iff.symm
theorem reduce_mulVec (A : SquareMatrix n ℤ) (a : Vec2 n ℤ) : reduceMod2 N (A *ᵥ a) = r N A *ᵥ reduceMod2 N a := funext fun i => (Int.castRingHom _).map_mulVec A a i
theorem eq_zero_of_forall_dvd4 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (a.natAbs + 1) (Nat.succ_pos _)) (by rw [Int.natAbs_natCast]; omega)
theorem eq_of_sameValueAt {A B : SquareMatrix n ℤ} (h : ∀ N, 0 < N → r N A = r N B) : A = B :=
  Matrix.ext fun i j => sub_eq_zero.1 (eq_zero_of_forall_dvd4 fun N p => congr_iff_reduce_eq2.2 (h N p) i j)
theorem inv2 (m : C.GaloisCompatibleData σ y y' u) : ∃ u', C.GaloisCompatibleData σ.symm y' y u' ∧ ∀ N, 0 < N → r N (u' N) * r N (u N) = 1 ∧ r N (u N) * r N (u' N) = 1 :=
  (C.inv _ _ _ _ m).imp fun _ h => ⟨h.1, fun N p => by
    have := congr_iff_reduce_eq2.1 (h.2 N p)
    rw [map_mul, map_one] at this
    exact ⟨this, mul_eq_one_comm.1 this⟩⟩
theorem cancel_right_reduction (m : C.GaloisCompatibleData σ y y' u) (p : 0 < N) {A B : SquareMatrix D.n (ZMod N)} (h : A * r N (u N) = B * r N (u N)) : A = B := by
  obtain ⟨u', -, i⟩ := inv2 m
  rw [← mul_one A, ← (i N p).2, ← mul_assoc, h, mul_assoc, (i N p).2, mul_one]
theorem dropUnit {τ} (m : C.GaloisCompatibleData σ y y' u) (m' : C.GaloisCompatibleData τ x x' v) (p : 0 < N) (l : M ∣ N) (c : sameValueAt N (u N) (v N)) : sameValueAt M (u M) (v M) :=
  sameValueAt_trans (galoisLink_compatible_of_dvd m p l) (sameValueAt_trans (sameValueAt_of_dvd l c) (sameValueAt_symm (galoisLink_compatible_of_dvd m' p l)))
theorem smul_scaled_eq {e : ℕ} {A A₀ : SquareMatrix D.n ℤ} (a : queryKey A = (d : ℚ) • α) (a₀ : queryKey A₀ = (e : ℚ) • α) : (e : ℤ) • A = (d : ℤ) • A₀ :=
  cast_injective2 (by rw [intMatrixToRat_natSmul, intMatrixToRat_natSmul, a, a₀, smul_comm])
variable (m : C.GaloisCompatibleData σ y y' u) {A B : SquareMatrix D.n ℤ}
include m
theorem exists_scaled_partner (l : IsRationallyIntertwined u v α β) (a : queryKey A = (d : ℚ) • α) : ∃ B, queryKey B = (d : ℚ) • β := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  obtain ⟨X, h⟩ := sameValueAt_iff.1 (congr_iff_reduce_eq2.2 (cancel_right_reduction m p (A := r e ((d : ℤ) • B₀)) (B := r e 0) (by
    rw [← map_mul, smul_mul_assoc, map_zsmul, ← congr_iff_reduce_eq2.1 (l e p), ← map_zsmul, ← mul_smul_comm, ← smul_scaled_eq a a₀, mul_smul_comm, ← map_mul,
      zero_mul]
    exact congr_iff_reduce_eq2.1 (sameValueAt_iff.2 ⟨_, (zero_add _).symm⟩))))
  exact ⟨X, smul_cancel_natCast (K := ℚ) p (by rw [← intMatrixToRat_natSmul, ← zero_add ((e : ℤ) • X), ← h, intMatrixToRat_natSmul, show queryKey B₀ = _ from b₀, smul_comm])⟩
theorem reductions_intertwine (m' : C.GaloisCompatibleData σ x x' v) (l : IsRationallyIntertwined u v α β) (a : queryKey A = (d : ℚ) • α) (b : queryKey B = (d : ℚ) • β) (M : ℕ) (q : 0 < M) :
    r M (v M) * r M A = r M B * r M (u M) := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  have t := mul_pos q p
  have k : sameValueAt (M * e) ((e : ℤ) • (v (M * e) * A)) ((e : ℤ) • (B * u (M * e))) := congr_iff_reduce_eq2.2 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, smul_scaled_eq a a₀, smul_scaled_eq b b₀, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, congr_iff_reduce_eq2.1 (l _ t)])
  rw [congr_iff_reduce_eq2.1 (galoisLink_compatible_of_dvd m t (dvd_mul_right M e)), congr_iff_reduce_eq2.1 (galoisLink_compatible_of_dvd m' t (dvd_mul_right M e)), ← map_mul, ← map_mul]
  refine congr_iff_reduce_eq2.1 fun i j => Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 p.ne') ?_
  have := k i j
  rwa [← smul_sub, Nat.cast_mul, mul_comm] at this
theorem exists_partner_of_transport (fn : GaloisTransportOfHomomorphisms) (h : IsBoundedIsogeny D D d α) (m' : C.GaloisCompatibleData σ (translateWitt α y) x' v) : ∃ β, IsBoundedIsogeny D D d β ∧ IsRationallyIntertwined u v α β ∧ x' = translateWitt β y' := by
  obtain ⟨p, -, -, hi, ⟨A, a⟩, A', a'⟩ := absoluteHeight_iff.1 h
  obtain ⟨β, hBetaRel, l, e⟩ := fn D D C C σ α y y' x' u v h.2.1 m m'
  obtain ⟨β', hBetaInv, l', -⟩ := fn D D C C σ α⁻¹ _ x' y' v u hi m' (show C.GaloisCompatibleData σ (translateWitt α⁻¹ (translateWitt α y)) y' u by rwa [← translate_mul, rationalAut_inv_mul h, translate_one])
  obtain ⟨B, b⟩ := exists_scaled_partner m l a
  obtain ⟨B', b'⟩ := exists_scaled_partner m' l' a'
  have k : A' * A = (d : ℤ) • (d : ℤ) • 1 := cast_injective2 (by rw [cast_mul3, intMatrixToRat_natSmul, intMatrixToRat_natSmul, a, a', smul_mul_assoc, mul_smul_comm, rationalAut_inv_mul h, cast_one2])
  have i : β' * β = 1 := smul_cancel_natCast (K := ℚ) p (smul_cancel_natCast (K := ℚ) p (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← b, ← b', ← cast_mul3, ← cast_one2, ← intMatrixToRat_natSmul, ← intMatrixToRat_natSmul]
    refine congrArg _ (eq_of_sameValueAt fun N q => cancel_right_reduction m q ?_)
    rw [map_mul, mul_assoc, ← reductions_intertwine m m' l a b N q, ← mul_assoc, ← reductions_intertwine m' m l' a' b' N q, mul_assoc, ← map_mul, k]
    simp only [map_zsmul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
  exact ⟨β, ⟨p, hBetaRel, β', hBetaInv, i, mul_eq_one_comm.1 i, fun i j => ⟨den_eq_one_iff_exists_cast.2 ⟨B, b⟩ i j, den_eq_one_iff_exists_cast.2 ⟨B', b'⟩ j i⟩⟩, l, e⟩
omit m
theorem hCompact2 (h : IsBoundedIsogeny D D d α) {a : Vec2 D.n ℚ} (c : ∀ x ∈ D.X, LinearGroup.IsKilledByAd D x a) : ∀ x ∈ D.X, LinearGroup.IsKilledByAd D x (α *ᵥ a) := fun x m => by
  have e : x = realMatrix α *ᵥ translateWitt α⁻¹ x := show x = translateWitt α (translateWitt α⁻¹ x) by rw [← translate_mul, rationalAut_mul_inv h, translate_one]
  have k := c _ (translate_mem_domain (rationalAut_inv h) m)
  rw [LinearGroup.IsKilledByAd, ad_mul_vec_antisymm, ad_rat_cast_real, neg_eq_zero] at k ⊢
  rw [e, mulVec_mulVec, ← ratMatrixToReal_mul, ← h.2.1.1, ratMatrixToReal_mul, ← mulVec_mulVec, k, mulVec_zero]
theorem operatorModel_smul (c : ℚ) {a : Vec2 D.n ℚ} (h : LinearGroup.IsKilledByAd D x a) : LinearGroup.IsKilledByAd D x (c • a) := by
  rw [LinearGroup.IsKilledByAd, show countable_algebraicClosure_rat (c • a) = (c : ℝ) • countable_algebraicClosure_rat a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, h, smul_zero]
theorem complexify_mulVec (A : SquareMatrix n ℤ) (a : Vec2 n ℤ) : matrixCentralizer (A *ᵥ a) = queryKey A *ᵥ matrixCentralizer a := funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem den {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ A : Matrix ι κ ℤ, ∀ i j, (A i j : ℚ) = e * a i j :=
  ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, a.num, fun i j => by
    rw [← a.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero)]⟩
end boundConstant
open boundConstant
theorem sigma_equivariant (fn : GaloisTransportOfHomomorphisms) : transferAcrossDomain := fun D C σ d α y y' u h m => by
  obtain ⟨A, a⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  refine ⟨fun _ _ => exists_partner_of_transport m fn h, fun y'' y₁ v β m' l => ?_, fun β A B w M h' a b l hl c => ?_⟩
  · obtain ⟨B, b⟩ := exists_scaled_partner m l a
    have k := reductions_intertwine m m' l a b
    refine ⟨fun β' l' => ?_, fun x c => ?_, fun p j M e _ q c c' => ?_, fun A B a b M q => congr_iff_reduce_eq2.2 (by
      rw [map_mul, map_mul, reductions_intertwine m m' l a b M q])⟩
    · obtain ⟨B', b'⟩ := exists_scaled_partner m l' a
      exact smul_cancel_natCast (K := ℚ) h.1 (by rw [← b, ← b', eq_of_sameValueAt fun N q => cancel_right_reduction m q ((k N q).symm.trans (reductions_intertwine m m' l' a b' N q))])
    · obtain ⟨e, p, X, hx⟩ := den (of fun _ : Unit => x)
      have hx : matrixCentralizer (X ()) = (e : ℚ) • x := funext (hx ())
      have : B *ᵥ X () = A *ᵥ X () := funext fun i => sub_eq_zero.1 (eq_zero_of_forall_dvd4 fun N q => vec_dvd_iff_reduce_eq.2 ?_ i)
      · refine smul_cancel_natCast (K := ℚ) p (smul_cancel_natCast (K := ℚ) h.1 ?_)
        rw [← mulVec_smul β, ← mulVec_smul α, ← smul_mulVec, ← smul_mulVec, ← hx, ← a, ← b, ← complexify_mulVec, ← complexify_mulVec, this]
      have hValX := vec_dvd_iff_reduce_eq.1 (((C.wf _ _ _ _ m).2.2.2.2 N q (X ())).2 fun z t => hx ▸ operatorModel_smul e (c z t))
      have hValAX := vec_dvd_iff_reduce_eq.1 (((C.wf _ _ _ _ m').2.2.2.2 N q (A *ᵥ X ())).2 fun z t => by
        rw [complexify_mulVec, a, hx, smul_mulVec, mulVec_smul]
        exact operatorModel_smul _ (operatorModel_smul _ (hCompact2 h c z t)))
      rw [← hValAX, reduce_mulVec, reduce_mulVec, reduce_mulVec, mulVec_mulVec, k N q, ← mulVec_mulVec, ← reduce_mulVec (u N), hValX]
    · have := k M q
      rw [congr_iff_reduce_eq2.1 c, congr_iff_reduce_eq2.1 c', map_one, one_mul, mul_one] at this
      obtain ⟨X, t⟩ := sameValueAt_iff.1 (congr_iff_reduce_eq2.2 this.symm)
      exact ⟨j, X, by rw [← Nat.cast_pow, ← e, smul_sub, ← a, ← b, t, cast_add2, intMatrixToRat_natSmul, add_sub_cancel_left]⟩
  · obtain ⟨x', v, m', -⟩ := exists_galoisLink_congruent m three_pos dvd_rfl (translate_mem_domain h (C.wf _ _ _ _ m).1)
    obtain ⟨β₁, h₁, l₁, rfl⟩ := exists_partner_of_transport m fn h m'
    obtain ⟨B₁, b₁⟩ := exists_scaled_partner m l₁ a
    obtain ⟨v', mv, i⟩ := inv2 m'
    have t := mul_pos l.1 (pow_pos h.1 2)
    obtain ⟨G, g, cG⟩ := exists_quotient_congr (M := M) (W := w * v' (M * d ^ 2)) h₁ b b₁ (congr_iff_reduce_eq2.2 (cancel_right_reduction m t (by
      rw [← map_mul, ← congr_iff_reduce_eq2.1 c, map_mul, map_mul, map_mul, mul_assoc, ← reductions_intertwine m m' l₁ a b₁ _ t, mul_assoc, ← mul_assoc (r _ (v' _)),
        (i _ t).1, one_mul])))
    obtain ⟨γ, hGammaMem, rfl⟩ := exists_congruence_lift (M := 3) (rationalAut_mul h' (rationalAut_inv h₁)) g (sameValueAt_trans (sameValueAt_of_dvd l.2 cG) (one_mul (1 : SquareMatrix D.n ℤ) ▸ sameValueAt_mul hl
      (sameValueAt_trans (sameValueAt_symm (galoisLink_compatible_of_dvd mv t (l.2.mul_right _))) (C.wf _ _ _ _ mv).2.2.1)))
    have e : queryKey γ.1 * β₁ = β := by rw [g, mul_assoc, rationalAut_inv_mul h₁, mul_one]
    refine ⟨fun N => γ.1 * v N, ?_, ⟨d, A, B, h.1, a, b, fun N q => congr_iff_reduce_eq2.2 ?_⟩, congr_iff_reduce_eq2.2 ?_⟩
    · rw [← e, translate_mul, mulVec_castInt_eq]
      exact galoisLink_congruence_left m' hGammaMem
    · rw [map_mul, map_mul, mul_assoc, reductions_intertwine m m' l₁ a b₁ N q, ← mul_assoc, ← map_mul, ← map_mul,
        show γ.1 * B₁ = B from cast_injective2 (by rw [cast_mul3, b₁, b, mul_smul_comm, e])]
    · rw [map_mul, congr_iff_reduce_eq2.1 cG, map_mul, ← congr_iff_reduce_eq2.1 (galoisLink_compatible_of_dvd mv t (dvd_mul_right _ _)), mul_assoc, (i M l.1).1, mul_one]
end PureShimura2.extendLie
