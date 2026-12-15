/- Reading edition
Uses ultrafilter germs of evaluation maps to show a derivation on the ultraproduct lifts
to analytic arcs through almost every point, preserving vanishing polynomial relations via
simple roots.
-/

import P.Siegel.A.AnalyticGeometryInputStatements
import P.MixedShimura.U.UltraproductDerivationStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Filter Topology Polynomial Siegel2
variable {𝒰 : Ultrafilter ℕ} {A B : Type} [CommRing A] [CommRing B]

def hgZero2 (𝒰 : Ultrafilter ℕ) (ev : ℕ → A →+* ℂ) : A →+* Germ (𝒰 : Filter ℕ) ℂ := (Germ.coeRingHom _).comp (Pi.ringHom ev)
theorem eval_germ_eq (ev : ℕ → A →+* ℂ) (a : A) : hgZero2 𝒰 ev a = (fun m => ev m a : ℕ → ℂ) := rfl
theorem eval_germ_eq_zero_iff {ev : ℕ → A →+* ℂ} {a : A} : hgZero2 𝒰 ev a = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), ev m a = 0 := Germ.coe_eq
theorem eventually_ne_zero_of_germ_ne_zero {ev : ℕ → A →+* ℂ} {a : A} (h : hgZero2 𝒰 ev a ≠ 0) : ∀ᶠ m in (𝒰 : Filter ℕ), ev m a ≠ 0 :=
  Ultrafilter.eventually_not.2 fun e => h (eval_germ_eq_zero_iff.2 e)
theorem eventually_ev_eq_zero_of_germ_zero [IsNoetherianRing A] (ev : ℕ → A →+* ℂ) : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ a, hgZero2 𝒰 ev a = 0 → ev m a = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (hgZero2 𝒰 ev))
  filter_upwards [s.eventually_all.2 fun a ha => eval_germ_eq_zero_iff.1 (hs.le (Submodule.subset_span ha))] with m hm a ha
  exact (Submodule.span_le (p := RingHom.ker (ev m))).2 hm (hs.ge ha)

theorem derivation_lifts_to_analytic : SolutionCurveVanishing := by
  intro 𝒰 K ν _ ξ 𝒟 δ 𝒢 h0 h1 h2
  let D := MvPolynomial.mkDerivation K 𝒟
  let ev : ℕ → MvPolynomial ν K →+* ℂ := fun m => (MvPolynomial.aeval (ξ m)).toRingHom
  have hD : ∀ f, δ (hgZero2 𝒰 ev f) = hgZero2 𝒰 ev (D f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.derivation_C, map_zero, ← h0 a a.2, eval_germ_eq]
      congr 2
      exact funext fun m => MvPolynomial.aeval_C _ _
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      have e : δ (hgZero2 𝒰 ev (.X j)) = hgZero2 𝒰 ev (𝒟 j) := by
        rw [eval_germ_eq, show (fun m => ev m (.X j)) = fun m => ξ m j from funext fun m => MvPolynomial.aeval_X _ _]
        exact h1 j
      simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, e, D, MvPolynomial.mkDerivation_X]
  filter_upwards [eventually_ev_eq_zero_of_germ_zero ev] with m hm x hx x0 hx' f hf
  have hAnalytic : ∀ f : MvPolynomial ν K, AnalyticAt ℂ (fun s => MvPolynomial.aeval (x s) f) 0 ∧ ∀ s,
      HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s →
      HasDerivAt (fun s => MvPolynomial.aeval (x s) f) (MvPolynomial.aeval (x s) (D f)) s := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.derivation_C, map_zero, MvPolynomial.aeval_C]
      exact ⟨analyticAt_const, fun s _ => hasDerivAt_const _ _⟩
    | add p q hp hq =>
      simp only [map_add]
      exact ⟨hp.1.add hq.1, fun s hs => (hp.2 s hs).add (hq.2 s hs)⟩
    | mul_X p j hp =>
      simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, D, MvPolynomial.mkDerivation_X, MvPolynomial.aeval_X]
      refine ⟨hp.1.mul (analyticAt_pi_iff.1 hx j), fun s hs => ?_⟩
      exact ((hp.2 s hs).fun_mul (hasDerivAt_pi.1 hs j)).congr_deriv (by ring)
  have key : ∀ n : ℕ, ∀ f, hgZero2 𝒰 ev f = 0 → (n : ℕ∞) ≤ analyticOrderAt (fun s => MvPolynomial.aeval (x s) f) 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro f hf
      have a1 := (hAnalytic f).1.analyticOrderAt_deriv_add_one
      have a2 : MvPolynomial.aeval (x 0) f = 0 := x0 ▸ hm f hf
      simp only [a2, sub_zero] at a1
      rw [← a1, analyticOrderAt_congr (hx'.mono fun s hs => ((hAnalytic f).2 s hs).deriv), Nat.cast_succ]
      gcongr
      exact ih _ (by rw [← hD, hf, map_zero])
  exact analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n f (eval_germ_eq_zero_iff.2 (.of_forall (h2 f hf))))

def IsAnalyticDerivationLift (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (ev : ℕ → A →+* ℂ) (φ : ℕ → A →+* ℂ → ℂ) : Prop :=
  (∀ᶠ m in (𝒰 : Filter ℕ), ∀ a, AnalyticAt ℂ (φ m a) 0 ∧ φ m a 0 = ev m a ∧ (hgZero2 𝒰 ev a = 0 → ∀ᶠ s in 𝓝 0, φ m a s = 0)) ∧
    ∀ a, δ (hgZero2 𝒰 ev a) = (fun m => deriv (φ m a) 0 : ℕ → ℂ)
variable {δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {ev : ℕ → A →+* ℂ} {φ : ℕ → A →+* ℂ → ℂ}
theorem IsAnalyticDerivationLift.comp (h : IsAnalyticDerivationLift δ ev φ) (ψ : B →+* A) : IsAnalyticDerivationLift δ (fun m => (ev m).comp ψ) fun m => (φ m).comp ψ :=
  ⟨h.1.mono fun _ hm b => hm (ψ b), fun b => h.2 (ψ b)⟩

theorem exists_analytic_simple_root (c0 : AnalyticUniformization.ArithmeticComputability) (φ : A →+* ℂ → ℂ) (hφ : ∀ a, AnalyticAt ℂ (φ a) 0) (ρ : A[X]) (η : ℂ)
    (h0 : ρ.eval₂ ((Pi.evalRingHom _ 0).comp φ) η = 0) (h1 : (derivative ρ).eval₂ ((Pi.evalRingHom _ 0).comp φ) η ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = η ∧ ∀ᶠ s in 𝓝 0, ρ.eval₂ φ y s = 0 := by
  let P : (MvPolynomial (Fin (ρ.natDegree + 1)) ℂ)[X] := ∑ i : Fin (ρ.natDegree + 1), monomial i (.X i)
  let w : ℂ → Fin (ρ.natDegree + 1) → ℂ := fun s i => φ (ρ.coeff i) s
  have e : ∀ s, P.map (MvPolynomial.eval (w s)) = ρ.map ((Pi.evalRingHom _ s).comp φ) := fun s => by
    conv_rhs => rw [ρ.as_sum_range, Finset.sum_range]
    simp [P, w, Polynomial.map_sum]
  have hw : AnalyticAt ℂ w 0 := analyticAt_pi_iff.2 fun i => hφ _
  obtain ⟨y, theta_mem_projective_cone, y2, hyProp3, -⟩ := c0 _ P (w 0) η (by rwa [AnalyticUniformization.polyEvalAt, e, eval_map])
    (by rwa [AnalyticUniformization.polyEvalAt, ← derivative_map, e, derivative_map, eval_map])
  refine ⟨fun s => y (w s), theta_mem_projective_cone.comp hw, y2, (hw.continuousAt.eventually hyProp3).mono fun s hs => ?_⟩
  rw [AnalyticUniformization.polyEvalAt, e, eval_map] at hs
  exact (hom_eval₂ ρ φ (Pi.evalRingHom _ s) _).trans hs

theorem IsAnalyticDerivationLift.exists_power_series_correction (c0 : AnalyticUniformization.ArithmeticComputability) (h : IsAnalyticDerivationLift δ ev φ) (η : ℕ → ℂ) :
    ∃ y : ℕ → ℂ → ℂ, IsAnalyticDerivationLift δ (fun m => eval₂RingHom (ev m) (η m)) fun m => eval₂RingHom (φ m) (y m) := by
  classical
  set G := hgZero2 𝒰 fun m => eval₂RingHom (ev m) (η m) with hG
  have hGC : ∀ a, G (C a) = hgZero2 𝒰 ev a := fun a => by rw [hG, eval_germ_eq, eval_germ_eq]; simp
  have triv : ∀ m (y : ℂ → ℂ), (∀ a, hgZero2 𝒰 ev a = 0 → ∀ᶠ s in 𝓝 0, φ m a s = 0) → ∀ f : A[X],
      f.map (hgZero2 𝒰 ev) = 0 → ∀ᶠ s in 𝓝 0, f.eval₂ (φ m) y s = 0 := fun m y hm f hf => by
    filter_upwards [f.support.eventually_all.2 fun i _ => hm (f.coeff i) (by rw [← coeff_map, hf, coeff_zero])] with s hs
    rw [eval₂_eq_sum, Polynomial.sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by rw [Pi.mul_apply, hs i hi, zero_mul]
  have fin : ∀ y : ℕ → ℂ → ℂ, (∀ᶠ m in (𝒰 : Filter ℕ), AnalyticAt ℂ (y m) 0 ∧ y m 0 = η m ∧
      ∀ f, G f = 0 → ∀ᶠ s in 𝓝 0, f.eval₂ (φ m) (y m) s = 0) →
      (δ (G X) = (fun m => deriv (y m) 0 : ℕ → ℂ) ∨ ∃ ρ, G ρ = 0 ∧ G (derivative ρ) ≠ 0) →
      IsAnalyticDerivationLift δ (fun m => eval₂RingHom (ev m) (η m)) fun m => eval₂RingHom (φ m) (y m) := by
    intro y hy hX
    have a1 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : A[X], AnalyticAt ℂ (f.eval₂ (φ m) (y m)) 0 ∧
        f.eval₂ (φ m) (y m) 0 = f.eval₂ (ev m) (η m) := by
      filter_upwards [h.1, hy] with m hm hy f
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [eval₂_add, eval₂_add]; exact ⟨hp.1.add hq.1, congrArg₂ (· + ·) hp.2 hq.2⟩
      | monomial n a =>
        rw [eval₂_monomial, eval₂_monomial]
        exact ⟨(hm a).1.mul (hy.1.pow n), by rw [Pi.mul_apply, Pi.pow_apply, (hm a).2.1, hy.2.1]⟩
    let E : A[X] → Germ (𝒰 : Filter ℕ) ℂ := fun f => (fun m => deriv (f.eval₂ (φ m) (y m)) 0 : ℕ → ℂ)
    have hEAdd : ∀ p q, E (p + q) = E p + E q := fun p q => Germ.coe_eq.2 (a1.mono fun m hm => by
      simp only [eval₂_add]; exact deriv_add (hm p).1.differentiableAt (hm q).1.differentiableAt)
    have hEMul : ∀ p q, E (p * q) = E p * G q + G p * E q := fun p q => Germ.coe_eq.2 (a1.mono fun m hm => by
      simp only [eval₂_mul]
      rw [deriv_mul (hm p).1.differentiableAt (hm q).1.differentiableAt, (hm p).2, (hm q).2]; rfl)
    have LegendreCurve : ∀ a, E (C a) = δ (G (C a)) := fun a => by rw [hGC, h.2]; simp only [E, eval₂_C]
    have a2 : ∀ f, δ (G f) - E f = G (derivative f) * (δ (G X) - E X) := fun f => by
      induction f using Polynomial.induction_on with
      | C a => rw [LegendreCurve, derivative_C, map_zero, zero_mul, sub_self]
      | add p q hp hq => simp only [map_add, hEAdd]; linear_combination hp + hq
      | monomial n a ih =>
        rw [pow_succ, ← mul_assoc]
        generalize C a * X ^ n = p at ih
        simp only [hEMul, derivative_mul, derivative_X, map_add, map_mul, map_one, Derivation.leibniz, smul_eq_mul]
        linear_combination G X * ih
    have a3 : δ (G X) - E X = 0 := by
      rcases hX with hX | ⟨ρ, r1, r2⟩
      · rw [hX]; simp only [E, eval₂_X, sub_self]
      · have : E ρ = 0 := Germ.coe_eq.2 (hy.mono fun m hm =>
          (EventuallyEq.deriv_eq (f := fun _ => 0) (hm.2.2 ρ r1)).trans (deriv_const _ _))
        have hEvalEq51 := a2 ρ
        rw [r1, map_zero, this, sub_self] at hEvalEq51
        exact (mul_eq_zero.1 hEvalEq51.symm).resolve_left r2
    refine ⟨?_, fun f => sub_eq_zero.1 ((a2 f).trans (by rw [a3, mul_zero]))⟩
    filter_upwards [a1, hy] with m h1 h2 f
    exact ⟨(h1 f).1, (h1 f).2, h2.2.2 f⟩
  by_cases hc : ∃ n, ∃ ρ : A[X], ρ.natDegree = n ∧ G ρ = 0 ∧ ρ.map (hgZero2 𝒰 ev) ≠ 0
  swap
  · obtain ⟨dSeq, hd⟩ : ∃ dSeq : ℕ → ℂ, δ (G X) = dSeq := Germ.inductionOn (δ (G X)) fun f => ⟨f, rfl⟩
    refine ⟨fun m s => η m + s * dSeq m, fin _ (h.1.mono fun m hm => ⟨by fun_prop, by simp, fun f hf =>
      triv m _ (fun a => (hm a).2.2) f (by by_contra e; exact hc ⟨_, f, rfl, hf, e⟩)⟩) (.inl (by simpa using hd))⟩
  obtain ⟨ρ, hRhoMonic, r1, r2⟩ := Nat.find_spec hc
  have least : ∀ f : A[X], f.natDegree < ρ.natDegree → G f = 0 → f.map (hgZero2 𝒰 ev) = 0 := fun f h1 h2 => by
    by_contra e
    exact Nat.find_min hc (hRhoMonic ▸ h1) ⟨f, rfl, h2, e⟩
  have pos : 0 < ρ.natDegree := Nat.pos_of_ne_zero fun e => r2 (by
    rw [eq_C_of_natDegree_eq_zero e] at r1 ⊢
    rw [map_C, ← hGC, r1, C_0])
  have lead : hgZero2 𝒰 ev ρ.leadingCoeff ≠ 0 := fun e => r2 (by
    have a1 := ρ.eraseLead_add_C_mul_X_pow
    have a2 := least ρ.eraseLead (ρ.eraseLead_natDegree_le.trans_lt (by omega)) (by
      rw [← a1, map_add, map_mul, hGC, e, zero_mul, add_zero] at r1; exact r1)
    rw [← a1, Polynomial.map_add, Polynomial.map_mul, a2, map_C, e, C_0, zero_mul, add_zero])
  have hGDerivNe : G (derivative ρ) ≠ 0 := fun e => by
    have a1 := congrArg (coeff · (ρ.natDegree - 1)) (least _ (natDegree_derivative_lt pos.ne') e)
    simp only [coeff_map, coeff_zero, coeff_derivative, Nat.sub_add_cancel pos] at a1
    refine lead (eval_germ_eq_zero_iff.2 ((eval_germ_eq_zero_iff.1 a1).mono fun m hm => ?_))
    rw [map_mul, map_add, map_natCast, map_one] at hm
    exact (mul_eq_zero.1 hm).resolve_right (Nat.cast_add_one_ne_zero _)
  obtain ⟨y, hy⟩ := Eventually.choice (show ∀ᶠ m in (𝒰 : Filter ℕ), ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = η m ∧
      ∀ f, G f = 0 → ∀ᶠ s in 𝓝 0, f.eval₂ (φ m) y s = 0 by
    filter_upwards [h.1, eval_germ_eq_zero_iff.1 r1, eventually_ne_zero_of_germ_ne_zero hGDerivNe, eventually_ne_zero_of_germ_ne_zero lead] with m hm b1 b2 first_index_card_le_two_pow_T
    have e : (Pi.evalRingHom _ 0).comp (φ m) = ev m := RingHom.ext fun a => (hm a).2.1
    obtain ⟨y, theta_mem_projective_cone, y2, hyProp3⟩ := exists_analytic_simple_root c0 (φ m) (fun a => (hm a).1) ρ (η m) (by rw [e]; exact b1) (by rw [e]; exact b2)
    refine ⟨y, theta_mem_projective_cone, y2, fun f => ?_⟩
    induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
    | _ n ih =>
      intro hf
      rcases lt_or_ge f.natDegree ρ.natDegree with lt | le
      · exact triv m y (fun a => (hm a).2.2) f (least f lt hf)
      have a1 := ih _ (hn ▸ natDegree_cancelLeads_lt_of_natDegree_le_natDegree le (pos.trans_le le)) _ rfl
        (by rw [cancelLeads, map_sub, map_mul, map_mul G _ ρ, hf, r1, mul_zero, mul_zero, sub_zero])
      filter_upwards [a1, hyProp3, (hm _).1.continuousAt.eventually_ne ((hm _).2.1.trans_ne first_index_card_le_two_pow_T)] with s s1 s2 mulVec_eq_zero_of_det_ne_zero
      rw [cancelLeads, Nat.sub_eq_zero_of_le le, pow_zero, mul_one, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C,
        Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, s2, mul_zero, sub_zero] at s1
      exact (mul_eq_zero.1 s1).resolve_left mulVec_eq_zero_of_det_ne_zero)
  exact ⟨y, fin y hy (.inr ⟨ρ, r1, hGDerivNe⟩)⟩

theorem IsAnalyticDerivationLift.exists_mv_polynomial_lift (c0 : AnalyticUniformization.ArithmeticComputability) (h : IsAnalyticDerivationLift δ ev φ) (n : ℕ) (η : ℕ → Fin n → ℂ) : ∃ y : ℕ → Fin n → ℂ → ℂ,
    IsAnalyticDerivationLift δ (fun m => MvPolynomial.eval₂Hom (ev m) (η m)) fun m => MvPolynomial.eval₂Hom (φ m) (y m) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    convert h.comp (MvPolynomial.eval₂Hom (RingHom.id A) (0 : Fin 0 → A)) using 2 <;>
      exact MvPolynomial.ringHom_ext (by simp) fun i => i.elim0
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih fun m i => η m i.succ
    obtain ⟨y', hy'⟩ := hy.exists_power_series_correction c0 fun m => η m 0
    refine ⟨fun m => Fin.cases (y' m) (y m), ?_⟩
    convert hy'.comp (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) (Fin.cases X fun i => C (.X i))) using 2 <;>
      exact MvPolynomial.ringHom_ext (by simp) (Fin.cases (by simp) (by simp))

theorem eventually_exists_analytic_arc (c0 : AnalyticUniformization.ArithmeticComputability) {ν : Type} [Fintype ν] (ξ hXi3 : ℕ → ν → ℂ) (c : Set ν)
    (h1 : ∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => hXi3 m j : ℕ → ℂ)) (h2 : ∀ j ∈ c, ∀ m, hXi3 m j = 0) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧ x 0 = ξ m ∧ HasDerivAt x (hXi3 m) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), ∀ j ∈ c, x s j = ξ m j) ∧ ∀ f : MvPolynomial ν ℤ,
        (∀ᶠ m' in (𝒰 : Filter ℕ), MvPolynomial.aeval (ξ m') f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0 := by
  let ev : ℕ → MvPolynomial c ℤ →+* ℂ := fun m => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) fun j => ξ m j
  have base : IsAnalyticDerivationLift δ ev fun m => (Pi.constRingHom ℂ ℂ).comp (ev m) := by
    refine ⟨(eventually_ev_eq_zero_of_germ_zero ev).mono fun m hm a => ⟨analyticAt_const, rfl, fun h => .of_forall fun _ => hm a h⟩, fun a => ?_⟩
    refine Eq.trans ?_ (Germ.coe_eq.2 (.of_forall fun m => (deriv_const _ _).symm))
    show _ = 0
    induction a using MvPolynomial.induction_on with
    | C a => rw [eq_intCast, map_intCast, Derivation.map_intCast]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p j hp =>
      have : δ (hgZero2 𝒰 ev (.X j)) = 0 := by
        rw [eval_germ_eq]; simp only [ev, MvPolynomial.eval₂Hom_X', h1, h2 j j.2]; rfl
      rw [map_mul, Derivation.leibniz, hp, this, smul_zero, smul_zero, add_zero]
  let e := Fintype.equivFin ν
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := base.exists_mv_polynomial_lift c0 _ fun m i => ξ m (e.symm i)
  have d : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ j, hXi3 m j = deriv (y m (e j)) 0 := eventually_all.2 fun j => by
    have := y2 (.X (e j))
    rw [eval_germ_eq] at this
    simp only [MvPolynomial.eval₂Hom_X', Equiv.symm_apply_apply, h1] at this
    exact Germ.coe_eq.1 this
  filter_upwards [theta_mem_projective_cone, d] with m hm hd
  have a1 := fun j => hm (.X (e j))
  simp only [MvPolynomial.eval₂Hom_X', Equiv.symm_apply_apply] at a1
  refine ⟨fun s j => y m (e j) s, analyticAt_pi_iff.2 fun j => (a1 j).1, funext fun j => (a1 j).2.1,
    hasDerivAt_pi.2 fun j => hd j ▸ (a1 j).1.differentiableAt.hasDerivAt,
    (eventually_all_finite c.toFinite).2 fun j hj => ?_, fun f hf => ?_⟩
  · refine ((hm (.X (e j) - .C (.X ⟨j, hj⟩))).2.2 (eval_germ_eq_zero_iff.2 (.of_forall fun m' => by simp [ev]))).mono fun s hs => ?_
    simpa [ev, sub_eq_zero] using hs
  · have k : ∀ (ψ : MvPolynomial (Fin (Fintype.card ν)) (MvPolynomial c ℤ) →+* ℂ),
        ψ (MvPolynomial.aeval (fun j => .X (e j)) f) = MvPolynomial.aeval (fun j => ψ (.X (e j))) f := fun ψ =>
      RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := ψ.comp (MvPolynomial.aeval fun j => .X (e j) : _ →ₐ[ℤ] _).toRingHom)
        (g := (MvPolynomial.aeval fun j => ψ (.X (e j)) : _ →ₐ[ℤ] ℂ).toRingHom) (RingHom.ext_int _ _) fun j => by simp) f
    refine ((hm (MvPolynomial.aeval (fun j => .X (e j)) f)).2.2 (eval_germ_eq_zero_iff.2 (hf.mono fun m' h' => ?_))).mono fun s hs => ?_
    · rw [k]; simpa using h'
    · have := (k ((Pi.evalRingHom (fun _ : ℂ => ℂ) s).comp
        (MvPolynomial.eval₂Hom ((Pi.constRingHom ℂ ℂ).comp (ev m)) (y m)))).symm.trans hs
      simpa using this

theorem analytic_arc_statement_proof (c0 : AnalyticUniformization.ArithmeticComputability) : transcendentalRatioDiscVariation := fun _ _ _ ξ hXi3 _ c 𝓔 h1 h2 h3 =>
  (eventually_exists_analytic_arc c0 ξ hXi3 c h1 h2).mono fun _ ⟨x, a1, a2, a3, hEvalEq51, hxLast⟩ =>
    ⟨x, a1, a2, a3, hEvalEq51.and (𝓔.eventually_all.2 fun f hf => hxLast f (.of_forall (h3 f hf)))⟩

end MixedShimura2.Special2
