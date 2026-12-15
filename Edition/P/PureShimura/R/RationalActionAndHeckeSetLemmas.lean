/- Reading edition
Collects bookkeeping lemmas for rational matrix actions on period points. They cover
action compatibility, denominator divisibility, membership of the identity in Hecke sets,
positivity of forward steps, and logarithmic counting bounds.
-/

import P.PureShimura.S.SpanBoundCompositionAndMonotonicity
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex PureShimura2.Z.logT Asymptotics
open Transfer4 (RulePiece Lower2 Eqv ForwardStep queryKey)
open W (reindexRat AdmissibleExtension IntegralBoundedRelation IsBoundedAlgebraic HasBoundedRepresentative GaussianRayAgreement)
open E (ComplexSubfield absoluteGaloisGroup)
open GeometricPointStabilizers (SymplecticGrowth)
variable {D₀ D : Datum2} {p p' E N M q : ℕ} {g g' : SquareMatrix D₀.n ℚ} {α : SymplecticGrowth D₀ D}

theorem exists_pow_bound_poly_eval (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    obtain ⟨⟨e, a⟩, e', b⟩ := And.intro a b
    refine ⟨e + e' + 1, fun X h => ?_⟩
    have l := one_le_two.trans h
    rw [map_add, pow_succ]
    linarith [(a X h).trans (pow_le_pow_right₀ l (e.le_add_right e')), (b X h).trans (pow_le_pow_right₀ l (e'.le_add_left e)),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X ^ (e + e'))]
  | monomial n a => exact ⟨a + n, fun X h => by
      rw [Polynomial.aeval_monomial, pow_add, eq_natCast]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (nat_add_one_le_pow h a)) (by positivity)⟩
theorem reindexRat_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : Vec2 c ℝ) :
    reindexRat (α * β) y = reindexRat α (reindexRat β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem reindexRat_intMatrix_eq_action (γ : IntGL D.n) (y : Vec2 D.n ℝ) : reindexRat (queryKey γ.1) y = act2 γ y := actOn_intCast_eq_arithmeticAction γ y
theorem castMatrix_mul3 {n : ℕ} (γ δ : IntGL n) : queryKey (γ * δ).1 = queryKey γ.1 * queryKey δ.1 := map_mul (height_mul2 n) _ _
theorem cast_inv_mul_cast2 {n : ℕ} (γ : IntGL n) : queryKey γ⁻¹.1 * queryKey γ.1 = 1 := mul_eq_one_comm.1 (evalPolynomial_mul_inv γ)
theorem den_dvd_iff_mul_mem_range {x : ℚ} (h : 0 < q) : x.den ∣ q ↔ (q : ℚ) * x ∈ (Int.castRingHom ℚ).range := ⟨fun ⟨c, e⟩ => ⟨c * x.num, by
    rw [e, eq_intCast]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩, fun ⟨z, e⟩ => by
  have : x = Rat.divInt z q := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity), mul_comm]; exact e.symm
  exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)⟩
theorem mul_preserves_denominators {Y : ℕ} (h : AdmissibleExtension D₀ D α M Y) (M0 : 0 < M) (d : ∀ i j, (α i j).den ∣ M) (i : D₀.EquivariantBasisChanges D₀ g) (e : Lower2 q g) :
    AdmissibleExtension D₀ D (α * g) (M * q) Y ∧ ∀ i j, ((α * g) i j).den ∣ M * q := by
  have p := mul_pos M0 e.1
  have k : ∀ i j, ((α * g) i j).den ∣ M * q := fun i j => (den_dvd_iff_mul_mem_range p).2 (by
    rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
    exact sum_mem fun l _ => mul_mul_mul_comm (M : ℚ) _ _ _ ▸ mul_mem ((den_dvd_iff_mul_mem_range M0).1 (d i l))
      ((den_dvd_iff_mul_mem_range e.1).1 (den_dvd_of_smul_mem_integral e.1 (intMatrix_denom_iff.1 e).2.2.1 l j)))
  exact ⟨⟨⟨_, p, le_rfl, k⟩, (rank_mul_eq_left_of_isUnit_det g α (isUnit_det_of_basisChange i)).trans h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => reindexRat_mul α g y ▸ h.2.2.2.1 _ (i.2.2.2 y m), h.2.2.2.2.1, h.2.2.2.2.2.trans (Submodule.span_mono
      fun v ⟨ω, x, a, b⟩ => ⟨ω, g⁻¹ *ᵥ x, a, by
        rw [b, mulVec_mulVec x (α * g), Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det_of_basisChange i)]⟩)⟩, k⟩
theorem one_mem_approxClosure (h : 0 < E) : (1 : SquareMatrix D.n ℚ) ∈ approxClosure D p E N := ⟨basisChange_one.2.2, ⟨0, (pow_zero p).trans_le h, intMatrix_denom_iff.2 ⟨by simp, by simp,
  nsmul_mem (one_mem _) _, by rw [inv_one]; exact nsmul_mem (one_mem _) _⟩⟩, eqv_one_iff.2 ⟨0, 0, zero_mem _, by simp⟩⟩
theorem mul_mem_approxClosure_data (h : g ∈ approxClosure D₀ p E N) (h' : g' ∈ approxClosure D₀ p' E N) : ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧ D₀.Hom D₀ (g * g') ∧
    Lower2 (p ^ a * p' ^ b) (g * g') ∧ Eqv (p * p') N (g * g') 1 := by
  have i := basisChange_mul (equivariant_of_mem_approxClosure h) (equivariant_of_mem_approxClosure h')
  obtain ⟨-, ⟨a, l, d⟩, e⟩ := h
  obtain ⟨-, ⟨b, l', d'⟩, e'⟩ := h'
  obtain ⟨p0, -, d1, d2⟩ := intMatrix_denom_iff.1 d
  obtain ⟨p1, -, d3, hPolynomialSpec⟩ := intMatrix_denom_iff.1 d'
  obtain ⟨m, S, s, e⟩ := eqv_one_iff.1 e
  obtain ⟨m', S', s', e'⟩ := eqv_one_iff.1 e'
  refine ⟨a, b, l, l', i.2.2, intMatrix_denom_iff.2 ⟨mul_pos p0 p1, (isUnit_det_of_basisChange i).ne_zero, smul_mul_smul_comm (p ^ a) g _ g' ▸ mul_mem d1 d3, by
    rw [Matrix.mul_inv_rev, mul_comm, ← smul_mul_smul_comm]; exact mul_mem hPolynomialSpec d2⟩, eqv_one_iff.2 ⟨m + b + m', _, add_mem
      (nsmul_mem (mul_mem s d3) (p ^ (b + m') * p' ^ (m + m'))) (nsmul_mem s' (p ^ (m + b + m') * p' ^ (m + b))), ?_⟩⟩
  rw [smul_add, smul_comm N, smul_comm N _ S', ← smul_mul_assoc N, ← e, ← e', smul_mul_smul_comm, smul_smul, smul_smul,
    show p ^ (b + m') * p' ^ (m + m') * (p ^ m * p' ^ b) = (p * p') ^ (m + b + m') by ring,
    show p ^ (m + b + m') * p' ^ (m + b) * p' ^ m' = (p * p') ^ (m + b + m') by ring, ← smul_add, sub_mul, one_mul,
    sub_add_sub_cancel]
theorem pos_of_forwardStep {C : D.ThetaFamilyData} {v : RulePiece p} {x y} (h : ForwardStep C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(EntrywiseAnalyticAt.P.relMatrix D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem mem_submonoid_of_congr {n : ℕ} (p : 0 < N) (𝒢 : Submonoid (SquareMatrix n (ZMod N))) {u u' u₀ γ : SquareMatrix n ℤ} (i : sameValueAt N (u' * u) 1) (e : sameValueAt N (u * γ) u₀)
    (a : u.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) (b : u₀.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) : γ.map (Int.cast : ℤ → ZMod N) ∈ 𝒢 := by
  haveI : NeZero N := ⟨p.ne'⟩
  let f := (Int.castRingHom (ZMod N)).mapMatrix (m := Fin n)
  obtain ⟨m, m0, z⟩ := (isOfFinOrder_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    ((map_mul f _ _).symm.trans ((LinearGroup.congr_iff_reduce_eq2.1 i).trans (map_one f)))))).exists_pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 m0
  have := mul_mem (pow_mem (show f u ∈ 𝒢 from a) m) (show f u₀ ∈ 𝒢 from b)
  rwa [← show f u * f γ = f u₀ from (map_mul f _ _).symm.trans (LinearGroup.congr_iff_reduce_eq2.1 e), ← mul_assoc, ← pow_succ, z, one_mul] at this
theorem size_bound_of_integral_size {C : D.ThetaFamilyData} {k : ComplexSubfield} {y η} (m : y ∈ D.X) (h : C.HasIntegralHeightBound k y η) : HasBoundedRepresentative η (C.θ 3 y) :=
  ⟨(first_index_card_le_two_pow_T C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem gaussianRay_section_bounds {r : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : GaussianRayAgreement D z Ξ B s 𝔇) : (∀ i, IntegralBoundedRelation D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, HasBoundedRepresentative η (z y) → HasBoundedRepresentative (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, IntegralBoundedRelation D.X (B + 2 * r) 1 (s · i) z := fun i => W.estimates6.isDomain_of_prime_regular _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.estimates6.C_mem_integralPolys (isIntegral_intCast _)) (W.estimates6.X_mem j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using isBoundedAlgebraic_mul_of_le (le_of_mem_set (k i) m) q⟩⟩
  have := (le_of_mem_set (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (complexDimension2 D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0
theorem log_card_le_of_bounds {X : ℝ} {A E a n₁ n₂ n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hE : (E : ℝ) ≤ X) (h₁ : n₁ ≤ E ^ a) (h₂ : n₂ ≤ E ^ a)
    (l : n ≤ A + A * (1 * n₁) + A * (n₁ * n₂)) : Real.log (1 + n) ≤ (2 * a + 3 : ℕ) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have k : ∀ {m : ℕ}, m ≤ E ^ a → (m : ℝ) ≤ Real.exp X ^ a := fun q => (Nat.cast_le.2 q).trans ((Nat.cast_pow _ _).trans_le
    (pow_le_pow_left₀ E.cast_nonneg (by linarith) a))
  have a2 := k h₁
  have a3 := k h₂
  have hOneLeExpPow := one_le_pow₀ (n := a) (show 1 ≤ Real.exp X by linarith)
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_nat_mul]
  have l' : (n : ℝ) ≤ A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂) := by exact_mod_cast l.trans_eq (by ring)
  generalize Real.exp X = T at e a1 a2 a3 hOneLeExpPow ⊢
  have T1 : 1 ≤ T := by linarith
  calc (1 : ℝ) + n ≤ 1 * (1 * 1) + (A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂)) := by linarith
    _ ≤ T * (T ^ a * T ^ a) + (T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a)) := by gcongr
    _ = T ^ (2 * a + 1) * 4 := by ring
    _ ≤ T ^ (2 * a + 1) * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

end PureShimura2.AlgebraicIdempotentExists.Q
