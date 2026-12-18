/- Reading edition
Relates polynomial closure to topological closure, proves continuity of polynomial
evaluation under absolute values, extracts p-adic matrix subsequences agreeing modulo
powers, and derives complexity propagation from theta invariance.
-/

import P.PureShimura.P.PadicMatrixRepresentation
import P.PureShimura.A.AlgebraicDefiningIdealFacts
import P.PureShimura.F.FrameVarietyAndIteratedDerivatives

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.M
open Matrix PureShimura2.LinearGroup PureShimura2.Z.logT Filter Topology
open MvPolynomial (eval X zeroLocus vanishingIdeal eval_X eval_C aeval)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2 AlgNumbers GaloisRelated)

section
variable {ι A : Type} [Fintype ι]
lemma mem_closure_of_polynomialClosure {E : Set (ι → ℂ)} (h : ∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z, transport2 E z → eval z h ≠ 0 → z ∈ E) {z : ι → ℂ} (hz : transport2 E z) :
    z ∈ closure E := by
  have pr : ∀ y : ι → ℂ, (RingHom.ker (eval y)).IsPrime := fun y => RingHom.ker_isPrime _
  obtain ⟨P, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ E) (J := RingHom.ker (eval z)) fun p u => hz p u
  obtain ⟨g, g1, g2⟩ := Z.A.exists_separator_of_minimal_prime p1
  obtain ⟨e, e1, e2⟩ : ∃ e ∈ E, eval e g ≠ 0 := by
    by_contra! w
    exact g1 (p1.1.2 w)
  obtain ⟨f, f1, f2⟩ := h e e1
  exact closure_mono (fun y u => f2 y (fun Q q => u.1 Q (p1.1.2 q)) u.2)
    (Z.A.zeroLocus_subset_closure_nonvanishing p1.1.1 (fun w => f1 (g2 _ (pr e) (fun _ u => u e e1) e2 w)) fun _ u => p2 u)
omit [Fintype ι] in
lemma exists_base_field {K : Type} [Field K] (ν : AbsoluteValue K ℝ) {l : Filter A} {e : A → ι → K} {z : ι → K}
    (h : ∀ i, Tendsto (fun a => ν (e a i - z i)) l (𝓝 0)) (P : MvPolynomial ι K) :
    Tendsto (fun a => ν (eval (e a) P - eval z P)) l (𝓝 0) := by
  letI := ν.toNormedField
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((P.continuous_eval.tendsto z).comp
    (tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 (h i)))
lemma ultralimitFiltration (ν : AbsoluteValue ℂ ℝ) (𝒰 : Ultrafilter A) {e : A → ι → ℂ} (b : ∀ i, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (e a i) ≤ B)
    {F : Set (ι → ℂ)} (f : F.Finite) (h : ∀ z, (∀ P, Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) → eval z P = 0) → z ∈ F) :
    ∃ z ∈ F, ∀ i, Tendsto (fun a => ν (e a i - z i)) 𝒰 (𝓝 0) := by
  have hBounded : ∀ P, ∃ B, ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨ν c, .of_forall fun a => by rw [eval_C]⟩
    | add P Q p q =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, q
      exact ⟨B + B', (p.and q).mono fun a k => by rw [map_add]; exact (ν.add_le _ _).trans (add_le_add k.1 k.2)⟩
    | mul_X P i p =>
      obtain ⟨⟨B, p⟩, B', q⟩ := p, b i
      exact ⟨B * B', (p.and q).mono fun a k => by
        rw [map_mul (eval _), eval_X, map_mul]; exact mul_le_mul k.1 k.2 (ν.nonneg _) ((ν.nonneg _).trans k.1)⟩
  have sq : ∀ P Q (B : ℝ), (∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) ≤ B * ν (eval (e a) Q)) →
      Tendsto (fun a => ν (eval (e a) Q)) 𝒰 (𝓝 0) → Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0) := fun P Q B k t =>
    squeeze_zero' (.of_forall fun _ => ν.nonneg _) k (mul_zero B ▸ t.const_mul B)
  let J : Ideal (MvPolynomial ι ℂ) := ⟨⟨⟨{P | Tendsto (fun a => ν (eval (e a) P)) 𝒰 (𝓝 0)}, fun p q => squeeze_zero
    (fun _ => ν.nonneg _) (fun _ => by rw [map_add]; exact ν.add_le _ _) (add_zero (0 : ℝ) ▸ Tendsto.add p q)⟩, by simp⟩,
    fun P Q => (hBounded P).elim fun B k => sq _ Q B (k.mono fun a k => by
      rw [smul_eq_mul, map_mul (eval _), map_mul]; exact mul_le_mul_of_nonneg_right k (ν.nonneg _))⟩
  have o : 1 ∉ J := fun k : Tendsto _ _ _ => by simp at k
  have pr : J.IsPrime := ⟨(Ideal.ne_top_iff_one J).2 o, fun {P Q} k => or_iff_not_imp_left.2 fun n => by
    obtain ⟨δ, d, n⟩ : ∃ δ > 0, ¬ ∀ᶠ a in (𝒰 : Filter A), ν (eval (e a) P) < δ := by
      by_contra! w
      exact n (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (ν.nonneg _), w⟩)
    exact sq Q _ δ⁻¹ ((Ultrafilter.eventually_not.2 n).mono fun a c => by
      rw [map_mul (eval _), map_mul, le_inv_mul_iff₀ d]; exact mul_le_mul_of_nonneg_right (not_lt.1 c) (ν.nonneg _)) k⟩
  obtain ⟨z, m, le⟩ := (pr.inf_le' (s := f.toFinset) (f := fun z => RingHom.ker (eval z))).1 fun P k => Z.A.mem_prime_of_vanishing_where_ne_zero pr o fun y hy _ =>
    Finset.inf_le (f := fun z => RingHom.ker (eval z)) (f.mem_toFinset.2 (h y hy)) k
  refine ⟨z, f.mem_toFinset.1 m, fun i => ?_⟩
  have : Tendsto _ _ _ := le (show X i - MvPolynomial.C (z i) ∈ RingHom.ker (eval z) by simp)
  simpa only [map_sub, eval_X, eval_C] using this
lemma exists_eventually_eq_of_finite {B : Type} (𝒰 : Ultrafilter A) {f : A → B} {S : Set B} (h : S.Finite) (m : ∀ a, f a ∈ S) :
    ∃ a₀, ∀ᶠ a in (𝒰 : Filter A), f a = f a₀ := by
  obtain ⟨b, -, k⟩ := (𝒰.eventually_exists_mem_iff (P := fun b a => f a = b) h).1 (.of_forall fun a => ⟨_, m a, rfl⟩)
  obtain ⟨a, rfl⟩ := k.exists
  exact ⟨a, k⟩
lemma algebraic_mem_of_rat_mem {V : ValuationSubring ℂ} (h : ∀ q : ℚ, (q : ℂ) ∈ V) {a : ℂ} (m : IsAlgebraic ℚ a) : a ∈ V :=
  (IsIntegrallyClosed.isIntegral_iff.1 (m.isIntegral.map_of_comp_eq (T := V) ((algebraMap ℚ ℂ).codRestrict V h) (RingHom.id ℂ)
    rfl)).elim fun b e => (show b.1 = a from e) ▸ b.2
lemma le_span_of_integral_closure {V : ValuationSubring ℂ} {s : V.toSubring →+* ℂ} (f : fixesAlgebraics s) (h : ∀ q : ℚ, (q : ℂ) ∈ V) (ξ : ι → V.toSubring) {P}
    (k : ∀ τ : IsIntegralAutomorph, (∀ a ∈ AlgNumbers, τ a = a) → eval (fun j => τ (ξ j)) P = 0) : eval (fun j => s (ξ j)) P = 0 := by
  refine Z.mem_frameVariety_iff.2 (fun Q q => ?_) P (Z.A.galois_invariant_mem_definingIdeal ι _ P k)
  let φ : AlgNumbers →+* V.toSubring := (algebraMap AlgNumbers ℂ).codRestrict _ fun a => algebraic_mem_of_rat_mem h (Z.A.isAlgebraic_coe a)
  have e := MvPolynomial.eval₂_comp_left s φ ξ Q
  rw [show MvPolynomial.eval₂ φ ξ Q = 0 from Subtype.ext ((MvPolynomial.eval₂_comp_left V.toSubring.subtype φ ξ Q).trans q), map_zero,
    show s.comp φ = algebraMap AlgNumbers ℂ from RingHom.ext fun a => f _ (Z.A.isAlgebraic_coe a)] at e
  exact e.symm
end

variable {D : Datum2} {C : D.ThetaFamilyData} {σ τ : IsIntegralAutomorph} {x x' y y' : Vec2 D.n ℝ} {u w : ℕ → SquareMatrix D.n ℤ} {M : ℕ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)}
variable (c₀ c₁) in
def hKPow : Set (Fin (C.r M) ⊕ Fin (C.r 3) → ℂ) :=
  {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧ e = Sum.elim (embed2 (C.θ M) c₀ x) (embed2 (C.θ 3) c₁ x)}
section
variable (M0 : 0 < M) (hCubeMul : 3 ∣ M)
include M0 hCubeMul
lemma target_matches (m : C.GaloisCompatibleData σ y y' u) (c₀ : Fin (C.r M)) : ∃ P : Fin (C.r M) → MvPolynomial (Fin (C.r M) ⊕ Fin (C.r M)) ℂ,
    ∀ τ : IsIntegralAutomorph, τ (C.ζ M) = σ (C.ζ M) → ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ((∀ k, eval (Sum.elim (fun i => τ (embed2 (C.θ M) c₀ x i))
      (embed2 (C.θ M) c₀ x)) (P k) = 0) ↔ (correspondenceOfDatum C).IsConjugateAtLevel τ u M x x) := by
  obtain ⟨A, a, h⟩ := C.lin M σ y y' u M0 hCubeMul m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  refine ⟨fun k => ∑ l, MvPolynomial.C (A k l) * X (.inr l) - (∑ l, MvPolynomial.C (A c₀ l) * X (.inr l)) * X (.inl k),
    fun τ z x hx n => ?_⟩
  have ex := C.ex M (τ.trans σ.symm) M0 hCubeMul (σ.symm_apply_eq.2 z)
  obtain ⟨x₂, t, m₁, t1⟩ := ex.1 x hx
  obtain ⟨-, h₂, s, s0, e₂⟩ := ex.2 _ _ _ m₁ t1
  obtain ⟨x₃, v, m₂, v1⟩ := (h x₂ h₂).1
  obtain ⟨s', s1, e₃⟩ := (h x₂ h₂).2 _ _ m₂ v1
  have m₃ := C.mul _ _ _ _ _ _ _ m₁ m₂
  rw [show (τ.trans σ.symm).trans σ = τ from RingEquiv.ext fun _ => σ.apply_symm_apply _] at m₃
  have c₃ : sameValueAt M (v M * t M) (u M) := mul_one (u M) ▸ sameValueAt_mul2 v1 t1
  have h₃ := (C.wf _ _ _ _ m₃).2.1
  have n' := (map_ne_zero τ).2 n
  obtain ⟨r, hrNe, e⟩ : ∃ r : ℂ, r ≠ 0 ∧ A *ᵥ C.θ M x₃ = r • fun i => τ (embed2 (C.θ M) c₀ x i) :=
    ⟨s' * σ s * τ (C.θ M x c₀), mul_ne_zero (mul_ne_zero s1 ((map_ne_zero σ).2 s0)) n', e₃.trans (funext fun i => by
      simp only [e₂, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, embed2, map_div₀]
      field_simp)⟩
  simp only [map_sub, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  refine Iff.trans (b := NonzeroScalarProportional (C.θ M x₃) (C.θ M x)) ⟨fun k => ?_, fun ⟨q, _, k⟩ => ?_⟩ (((C.base M M0 hCubeMul).1.sep _ h₃ _ hx).trans
    ⟨fun ⟨β, g, k⟩ => ⟨_, by simpa only [← k] using ((inverse_matching_holds D (correspondenceOfDatum C) _ _ _ _ m₃).2.2.1 β (roundedWeight_le_scaled hCubeMul g)).1,
      one_mul (u M) ▸ sameValueAt_mul2 (congr_one_of_mem_congruence g) c₃⟩, fun k => ?_⟩)
  · have q : embed2 (C.θ M) c₀ x = ((A *ᵥ embed2 (C.θ M) c₀ x) c₀ / r) • C.θ M x₃ :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A).2 a.isUnit) (by
        rw [mulVec_smul, e, smul_smul, div_mul_cancel₀ _ hrNe]; exact funext k)
    generalize (A *ᵥ embed2 (C.θ M) c₀ x) c₀ / r = b at q
    rw [projectiveEmbedding_eq_inv_smul, inv_smul_eq_iff₀ n, smul_smul] at q
    exact ⟨_, left_ne_zero_of_mul ((congrFun q c₀).symm.trans_ne n), q⟩
  · have q : A *ᵥ embed2 (C.θ M) c₀ x = ((C.θ M x c₀)⁻¹ * q * r) • fun i => τ (embed2 (C.θ M) c₀ x i) := by
      rw [mul_smul, mul_smul, ← e, ← mulVec_smul, ← k, ← mulVec_smul, projectiveEmbedding_eq_inv_smul]
    exact fun l => (congrFun q l).trans (congrArg (· * _) ((congrFun q c₀).trans (by
      rw [Pi.smul_apply, embed2, div_self n, map_one, smul_eq_mul, mul_one])).symm)
  obtain ⟨β, g, _, rfl, k⟩ := (correspondenceOfDatum C).mem_orbit_of_conj_at_level M0 hCubeMul (congr_one_mul_comm (i M M0)) ⟨_, m₃, c₃⟩ k ⟨1, one_mem _, x, rfl, (EntrywiseAnalyticAt.P.arithmeticAction_one_apply x).symm⟩
  exact ⟨β, g, k⟩
lemma powAct (h : ∀ a ∈ AlgNumbers, τ a = a) (m : x ∈ D.X) :
    ∃ x' t, C.GaloisCompatibleData τ x x' t ∧ sameValueAt M (t M) 1 ∧ GaloisRelated D.X (C.θ M) τ x x' ∧ GaloisRelated D.X (C.θ 3) τ x x' := by
  have ex := C.ex M τ M0 hCubeMul (h _ (rootOfUnity_mem_algebraic C M0 hCubeMul))
  obtain ⟨x', t, hxPrime, hkAddTwo⟩ := ex.1 x m
  exact ⟨x', t, hxPrime, hkAddTwo, ex.2 _ _ _ hxPrime hkAddTwo,
    (C.ex 3 τ three_pos dvd_rfl (h _ (rootOfUnity_mem_algebraic C three_pos dvd_rfl))).2 _ _ _ hxPrime (C.wf _ _ _ _ hxPrime).2.2.1⟩
lemma eval2 (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) {z} (h : transport2 (hKPow c₀ c₁) z) (m : y ∈ D.X) (n : C.θ 3 y c₁ ≠ 0) (e : z ∘ .inr = embed2 (C.θ 3) c₁ y) :
    ∃ γ ∈ D.level2 3, C.θ M (act2 γ y) c₀ ≠ 0 ∧ embed2 (C.θ M) c₀ (act2 γ y) = z ∘ .inl := by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have B := (C.base M M0 hCubeMul).1
  obtain ⟨𝒰, hE, le⟩ := mem_closure_iff_ultrafilter.1 (mem_closure_of_polynomialClosure (by
    rintro _ ⟨x, m, n, n', rfl⟩
    obtain ⟨S, s1, s2⟩ := B.model.ratIndicator x m
    refine ⟨(∏ i ∈ S, X (.inl i)) * X (.inr c₁), ?_, fun z hz h => ?_⟩
    · simp only [map_mul, map_prod, eval_X]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 s2 i w) n) (div_ne_zero n' n')
    simp only [map_mul, map_prod, eval_X] at h
    obtain ⟨y, theta_mem_projective_cone, y2, hYProp8⟩ := eq_projEmbed_of_polyClosure B (hz.map .inl (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl⟩)) ⟨_, s1, left_ne_zero_of_mul h⟩
    have hStab7 := (thetaThree_of_polyClosure cn c basisChange_one (fun γ g => ⟨γ, roundedWeight_le_scaled hCubeMul g, (one_mul _).trans (mul_one _).symm⟩) C M0 hCubeMul (a := c₁)
      (hz.map id (by rintro _ ⟨x, m, n, -, rfl⟩; exact ⟨x, m, n, rfl, congrArg (embed2 (C.θ 3) c₁) (modularAction_one2 x).symm⟩)) theta_mem_projective_cone y2 hYProp8).trans
      (congrArg _ (modularAction_one2 y))
    exact ⟨y, theta_mem_projective_cone, y2, (div_ne_zero_iff.1 ((congrFun hStab7 c₁).symm.trans_ne (right_ne_zero_of_mul h))).1, by
      rw [← hYProp8, ← hStab7]; exact (Sum.elim_comp_inl_inr z).symm⟩) h)
  obtain ⟨q, hq⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun e x => x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ C.θ 3 x c₁ ≠ 0 ∧
    e = Sum.elim (embed2 (C.θ M) c₀ x) (embed2 (C.θ 3) c₁ x)) hE
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  obtain ⟨T, t1, t2⟩ := (first_index_card_le_two_pow_T C).model.ratIndicator y m
  obtain ⟨g, x, theta_mem_projective_cone, y2, hYProp8, hStab7, hUSpec⟩ := exists_translates_converging_in_domain c (first_index_card_le_two_pow_T C) three_pos 𝒰 (z := q) (u := z ∘ .inr) (hq.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inr) a.2.2.2)) t1
    (e ▸ Finset.prod_ne_zero_iff.2 fun i w => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i w) n)
  obtain ⟨δ, d, rfl⟩ := ((first_index_card_le_two_pow_T C).sep _ m _ theta_mem_projective_cone).1 (proportional_of_div_eq n hStab7 (congrFun (hUSpec.trans e)))
  obtain ⟨β, hBeta, hBetaSpec⟩ := weightLevelSet M0 𝒰 (g := fun e => (g e)⁻¹) (y2.mono fun _ => inv_mem)
  refine ⟨β * δ, mul_mem hBeta d, ?_⟩
  rw [EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]
  refine limit_theta_nonzero_and_eq c B (action_mem_domain2 hBeta theta_mem_projective_cone) (tendsto_arithmeticAction_within hBeta hYProp8) (x := q) ((hq.and hBetaSpec).mono fun e a => ⟨a.1.2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl i)).congr' (hq.mono fun _ a => congrArg (· ∘ Sum.inl) a.2.2.2))
  have := theta_proportional_under_congruence B a.2 a.1.1
  rwa [inv_inv, EntrywiseAnalyticAt.P.arithmeticAction_mul_apply] at this
lemma finite_image_principalCongruence (m : y ∈ D.X) : ((fun γ => embed2 (C.θ M) c₀ (act2 γ y)) '' D.level2 3).Finite := by
  have := NeZero.mk M0.ne'
  refine (Set.finite_range fun B => embed2 (C.θ M) c₀ (act2 (Classical.epsilon fun γ => γ ∈ D.level2 3 ∧ hControl5 M γ.1 = B) y)).subset ?_
  rintro _ ⟨γ, g, rfl⟩
  obtain ⟨b, e⟩ := Classical.epsilon_spec (p := fun β => β ∈ D.level2 3 ∧ hControl5 M β.1 = hControl5 M γ.1) ⟨γ, g, rfl⟩
  have := proportional_normalized (c₀ := c₀) (theta_proportional_under_congruence (C.base M M0 hCubeMul).1 ((mul_inv_mem_iff_congr b g).2 (congr_iff_reduce_eq2.2 e)) (action_mem_domain2 g m))
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel_right] at this
  exact ⟨_, this⟩
end

lemma exists_subseq_agreeing_mod_pow {p n : ℕ} [Fact p.Prime] (g : ℕ → Fin n → Fin n → ℤ_[p]) : ∃ G : SquareMatrix n ℤ_[p], ∀ j, ∃ i ≥ j, gatherAt j (of (g i)) = gatherAt j G := by
  obtain ⟨G, -, φ, m, t⟩ := isCompact_univ.tendsto_subseq fun i => Set.mem_univ (g i)
  refine ⟨G, fun j => ?_⟩
  obtain ⟨i, a, b⟩ := ((eventually_ge_atTop j).and ((tendsto_iff_norm_sub_tendsto_zero.1 t).eventually_le_const
    (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))).exists
  exact ⟨φ i, a.trans (m.id_le i), reduce_eq_iff_norm_le.2 fun k k' => ((norm_le_pi_norm _ k').trans (norm_le_pi_norm (g (φ i) - G) k)).trans b⟩

theorem symplecticMap (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : SpecializationCompatibility := fun D C p _ V s y y' i r f q m m' h => by
  suffices H : ∀ j, ∃ γ ∈ D.level2 3, ∀ (σ σ' : IsIntegralAutomorph) (a a' : SquareMatrix D.n ℤ_[p]), (∀ z, σ z ∈ V ↔ z ∈ V) →
      (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → CombinedMaskIndex C σ y y a → CombinedMaskIndex C σ' y' y' a' → gatherAt j (a' * intToPadicMatrix γ.1) = gatherAt j (intToPadicMatrix γ.1 * a) by
    choose γ g H using H
    obtain ⟨G, k⟩ := exists_subseq_agreeing_mod_pow fun j => intToPadicMatrix (p := p) (γ j).1
    refine ⟨G, fun j => (k j).elim fun i e => ⟨γ i, g i, dvd_entries_iff_reduce_eq.2 e.2.symm⟩, fun σ σ' a a' a1 a2 a3 hEqA2 => ext_of_gatherAt fun j => ?_⟩
    obtain ⟨i, l, e⟩ := k j
    rw [map_mul, map_mul, ← e, ← map_mul, ← map_mul]
    exact reduce_eq_of_le l (H i σ σ' a a' a1 a2 a3 hEqA2)
  intro j
  have M0 := three_mul_pow_pos (p := p) (j := j)
  have hCubeMul := dvd_mul_right 3 (p ^ j)
  have n : C.θ 3 y i ≠ 0 := fun z => (first_index_card_le_two_pow_T C).model.ne y m (funext fun k => by rw [(h k).1, z, mul_zero]; rfl)
  have n' : C.θ 3 y' i ≠ 0 := fun z => (first_index_card_le_two_pow_T C).model.ne y' m' (funext fun k => by rw [(h k).2, z, mul_zero]; rfl)
  obtain ⟨c₀, n0, b⟩ := exists_maximizer V ((C.base _ M0 hCubeMul).1.model.ne y m)
  obtain ⟨γ, g, n1, e⟩ := eval2 (c₀ := c₀) M0 hCubeMul cn height_bound_of_offdiag (z := fun l => s (Sum.elim (fun k => ⟨_, b k⟩) r l)) (fun P k => le_span_of_integral_closure f q _ fun τ t => by
    obtain ⟨x, _, -, -, hFirstCond, hxLast⟩ := powAct (C := C) M0 hCubeMul t m
    exact k _ ⟨x, hFirstCond.2.1, (theta_ne_zero_iff_of_translation hFirstCond _).2 n0, (theta_ne_zero_iff_of_translation hxLast _).2 n, funext (Sum.rec (aut_projEmbed_eq hFirstCond c₀) fun l =>
      (congrArg τ (eq_div_of_mul_eq n (h l).1.symm)).trans (aut_projEmbed_eq hxLast i l))⟩) m' n' (funext fun l => eq_div_of_mul_eq n' (h l).2.symm)
  refine ⟨γ⁻¹, inv_mem g, fun σ σ' a a' a1 a2 a3 hEqA2 => ?_⟩
  obtain ⟨u, k, -⟩ := id a3
  obtain ⟨P, hP⟩ := target_matches M0 hCubeMul k c₀
  have z0 := (C.base _ M0 hCubeMul).2
  have hAlgebraic : IsAlgebraic ℚ (σ (C.ζ (3 * p ^ j))) := z0.algHom σ.toRingHom.toRatAlgHom
  obtain ⟨v, v1, v2⟩ := (hP σ' ((congrArg σ' (f ⟨_, algebraic_mem_of_rat_mem q z0⟩ z0).symm).trans ((a2 _ ⟨_, algebraic_mem_of_rat_mem q hAlgebraic⟩ rfl).trans (f _ hAlgebraic))) _
    (action_mem_domain2 g m') n1).1 fun l => by
      refine Eq.trans (congrArg (eval · _) (funext ?_)) (le_span_of_integral_closure f q (Sum.elim (fun k => ⟨_, (a1 _).2 (b k)⟩) fun k => ⟨_, b k⟩) fun τ t => ?_)
      · exact Sum.rec (fun k => (congrArg σ' (congrFun e k)).trans (a2 _ _ rfl)) (congrFun e)
      obtain ⟨x, w, hWidthBound, hw, hFirstCond, -⟩ := powAct (C := C) M0 hCubeMul t m
      obtain ⟨w', hwPrime, hwPrimeSpec⟩ := C.inv _ _ _ _ hWidthBound
      refine Eq.trans (congrArg (eval · _) (funext ?_)) ((hP ((τ.symm.trans σ).trans τ) ((congrArg (fun z => τ (σ z))
        (τ.symm_apply_eq.2 (t _ (rootOfUnity_mem_algebraic C M0 hCubeMul)).symm)).trans (t _ (mem_algebraicClosure_iff.2 hAlgebraic))) x hFirstCond.2.1 ((theta_ne_zero_iff_of_translation hFirstCond _).2 n0)).2
        ⟨_, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ hwPrime k) hWidthBound, ?_⟩ l)
      · exact Sum.rec (fun k => congrArg (fun z => τ (σ z)) (τ.symm_apply_eq.2 (aut_projEmbed_eq hFirstCond c₀ k).symm).symm) (aut_projEmbed_eq hFirstCond c₀)
      have := sameValueAt_trans (sameValueAt_symm (sameValueAt_mul2 congr_refl2 hw)) (hwPrimeSpec _ M0)
      rw [mul_one] at this
      simpa only [one_mul, mul_one] using sameValueAt_mul2 hw (sameValueAt_mul2 (congr_refl2 (A := u (3 * p ^ j))) this)
  have hInv := rep_of_translate g hEqA2
  rw [map_mul _ _ a, gatherAt_eq_of_congr a3 k M0 (dvd_mul_left _ _) congr_refl2, ← gatherAt_eq_of_congr hInv v1 M0 (dvd_mul_left _ _) v2, ← map_mul, ← mul_assoc,
    ← map_mul, γ.inv_mul, map_one, one_mul]

theorem approx_statement_of_theta_topology (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : padicContinuityOfAction := fun D C p _ v y i η m n hmn => by
  by_contra! H
  choose x x1 hLt9 H using fun k : ℕ => H _ (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨j, hj⟩ := exists_level_norm_lt (p := p) (n := D.n) hmn
  have M0 := three_mul_pow_pos (p := p) (j := j)
  have hCubeMul := dvd_mul_right 3 (p ^ j)
  have d := dvd_mul_left (p ^ j) 3
  generalize 3 * p ^ j = M at M0 hCubeMul d
  have := NeZero.mk M0.ne'
  have B := C.base M M0 hCubeMul
  have hThetaExists : ∀ k, ∃ c, C.θ M (x k) c ≠ 0 ∧ ∀ l, v.ν (embed2 (C.θ M) c (x k) l) ≤ 1 := fun k => by
    obtain ⟨c', n'⟩ := Function.ne_iff.1 (B.1.model.ne _ (x1 k))
    have : Nonempty (Fin (C.r M)) := ⟨c'⟩
    obtain ⟨c, h⟩ := Finite.exists_max fun c => v.ν (C.θ M (x k) c)
    exact ⟨c, v.ν.pos_iff.1 ((v.ν.pos n').trans_le (h c')), fun l => (map_div₀ v.ν _ _).trans_le (div_le_one_of_le₀ (h l) (v.ν.nonneg _))⟩
  obtain ⟨c₀, h0⟩ := (hyperfilter ℕ).eventually_exists_iff.1 (.of_forall hThetaExists)
  have o : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => div_le_one_of_le₀ (le_add_of_nonneg_left k.cast_nonneg) (by positivity)
  have n' : ∀ k, C.θ 3 (x k) i ≠ 0 := fun k z => ((hLt9 k i).trans_le (o k)).ne (by rw [z, div_self n]; simp)
  obtain ⟨_, ⟨_, ⟨γ, g, rfl⟩, rfl⟩, t⟩ := ultralimitFiltration v.ν (hyperfilter ℕ) (e := fun k => Sum.elim (embed2 (C.θ M) c₀ (x k)) (embed2 (C.θ 3) i (x k)))
    (Sum.rec (fun l => ⟨1, h0.mono fun k a => a.2 l⟩) fun l => ⟨_, .of_forall fun k => sub_le_iff_le_add.1
      ((v.ν.le_sub _ _).trans ((hLt9 k l).le.trans (o k)))⟩) ((finite_image_principalCongruence (c₀ := c₀) M0 hCubeMul m).image (Sum.elim · (embed2 (C.θ 3) i y))) fun z hz => by
      have e : z ∘ .inr = embed2 (C.θ 3) i y := funext fun l => sub_eq_zero.1 (by
        have := hz (X (.inr l) - MvPolynomial.C (embed2 (C.θ 3) i y l))
        simp only [map_sub, eval_X, eval_C] at this
        exact this (squeeze_zero (fun _ => v.ν.nonneg _) (fun k => (hLt9 k l).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)))
      obtain ⟨γ, g, -, e'⟩ := eval2 (c₀ := c₀) M0 hCubeMul cn height_bound_of_offdiag (fun P k => hz P (tendsto_const_nhds.congr' (h0.mono fun l a =>
        (v.ν.eq_zero.2 (k _ ⟨_, x1 l, a.1, n' l, rfl⟩)).symm))) m n e
      exact ⟨_, ⟨γ, g, e'⟩, e ▸ Sum.elim_comp_inl_inr z⟩
  have n1 : C.θ M (act2 γ y) c₀ ≠ 0 := fun z => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t (.inl c₀))
    (h0.mono fun k a => by simp [embed2, z, a.1]))
  choose σ a a' s1 s2 hGrowth42 hBound72 using fun k => H k _ (inv_mem g)
  have hInvS2 := fun k => rep_of_translate g (s2 k)
  have hInvK := fun k => rep_of_translate g (hGrowth42 k)
  simp only [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, mul_inv_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at hInvK
  choose u u1 _ using id hInvS2
  choose w hWidthBound _ using id hInvK
  obtain ⟨k₀, hk⟩ := exists_eventually_eq_of_finite (hyperfilter ℕ) (f := fun k => (σ k (C.ζ M), hControl5 M (u k M), hControl5 M (w k M)))
    (((minpoly ℚ (C.ζ M)).rootSet_finite ℂ).prod Set.finite_univ) fun k => ⟨Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero B.2.isIntegral,
      (Polynomial.aeval_algHom_apply (σ k).toRingHom.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])⟩, trivial⟩
  simp only [Prod.mk.injEq] at hk
  obtain ⟨P, hP⟩ := target_matches M0 hCubeMul (hWidthBound k₀) c₀
  obtain ⟨u', huPrime, huPrimeSpec⟩ := C.inv _ _ _ _ (u1 k₀)
  obtain ⟨v', v1, v2⟩ := (hP (σ k₀) rfl _ (action_mem_domain2 g m) n1).1 fun l => v.ν.eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (exists_base_field v.ν (l := hyperfilter ℕ) (e := fun k => Sum.elim (fun l => σ k (embed2 (C.θ M) c₀ (x k) l)) (embed2 (C.θ M) c₀ (x k)))
      (z := Sum.elim (fun l => σ k₀ (embed2 (C.θ M) c₀ (act2 γ y) l)) (embed2 (C.θ M) c₀ (act2 γ y))) (Sum.rec (fun l => (t (.inl l)).congr'
        (hk.mono fun k e => (s1 k _).symm.trans (congrArg v.ν ((map_sub _ _ _).trans (congrArg (_ - ·) ((σ k₀).symm_apply_eq.1
          (aut_projEmbed_eq ((C.ex M ((σ k).trans (σ k₀).symm) M0 hCubeMul ((σ k₀).symm_apply_eq.2 e.1)).2 _ _ _ (C.mul _ _ _ _ _ _ _ (u1 k) huPrime)
            (sameValueAt_trans (sameValueAt_mul2 congr_refl2 (congr_iff_reduce_eq2.2 e.2.1)) (huPrimeSpec M M0))) c₀ l))))))) fun l => t (.inl l)) (P l))
    ((hk.and h0).mono fun k e => by
      simp only [(hP (σ k) e.1.1 _ (x1 k) e.2.1).2 ⟨_, hWidthBound k, congr_iff_reduce_eq2.2 e.1.2.2⟩ l, zero_sub, v.ν.map_neg]))
  have e := (gatherAt_eq_of_congr (hInvK k₀) (hWidthBound k₀) M0 d congr_refl2).trans (gatherAt_eq_of_congr (hInvS2 k₀) v1 M0 d v2).symm
  rw [map_mul, map_mul, map_mul, map_mul, ((γ.isUnit.map intToPadicMatrix).map (gatherAt j)).mul_right_inj, ((γ⁻¹.isUnit.map intToPadicMatrix).map (gatherAt j)).mul_left_inj] at e
  obtain ⟨k, k', l⟩ := hBound72 k₀
  exact (hj _ _ e k k').not_ge l

end PureShimura2.AdicBranch.M
