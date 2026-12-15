/- Reading edition
Combines analytic continuation, modular transformations, and separation of j-values near
infinity to rule out nonzero local polynomial relations of second-variable degree at most
p.
-/

module
public import P.Consequences.J.JFunctionThirdOrderEquation
public import P.Consequences.J.JInvariantCuspBehaviour

@[expose] public section

namespace ArithmeticResults

open PowerSeries Complex Filter Topology

private theorem j_mul_q_tendsto_one {g : ℝ → ℂ} (hg : Tendsto (fun y ↦ (g y).im) atTop atTop) :
    Tendsto (fun y ↦ complexModularJ (g y) * cexp (2 * Real.pi * I * g y)) atTop (𝓝 1) :=
  j_mul_q_tendsto_one2.comp (tendsto_comap_iff.mpr hg)

private theorem im_shift_div_tendsto_atTop {p : ℕ} (hp0 : 0 < p) (m : ℕ) :
    Tendsto (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) atTop atTop := by
  have e : (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) = fun y : ℝ ↦ y / (p : ℝ) := by
    funext y
    simp [Complex.div_natCast_im]
  rw [e]
  exact tendsto_id.atTop_div_const (Nat.cast_pos.mpr hp0)

private theorem eventually_ne_j_shift_div {p : ℕ} (hp0 : 0 < p) {k l : ℕ} (hk : k < p) (hl : l < p)
    (hCeil : k ≠ l) :
    ∀ᶠ y : ℝ in atTop,
      complexModularJ ((y * I + k) / p) ≠ complexModularJ ((y * I + l) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set ω := cexp (2 * Real.pi * I * (((k : ℂ) - l) / p)) with hω
  have hOmega3 : ω ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_comm (n : ℂ)] at hn
    have h2 := mul_left_cancel₀ hpi hn
    rw [div_eq_iff hp'] at h2
    have h3 : (k : ℤ) - l = n * p := by exact_mod_cast h2
    have hk' : (k : ℤ) < p := by exact_mod_cast hk
    have hl' : (l : ℤ) < p := by exact_mod_cast hl
    have hkReal : (0 : ℤ) ≤ k := by positivity
    have hLowerBound : (0 : ℤ) ≤ l := by positivity
    rcases lt_trichotomy n 0 with hnNonneg | hnNonneg | hnNonneg
    · nlinarith
    · subst hnNonneg
      simp only [zero_mul, sub_eq_zero] at h3
      exact hCeil (by exact_mod_cast h3)
    · nlinarith
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * ((y * I + k) / p)) =
      cexp (2 * Real.pi * I * ((y * I + l) / p)) * ω := by
    intro y
    rw [hω, ← Complex.exp_add]
    congr 1
    ring
  have hF := (j_mul_q_tendsto_one (im_shift_div_tendsto_atTop hp0 k)).sub
    ((j_mul_q_tendsto_one (im_shift_div_tendsto_atTop hp0 l)).mul_const ω)
  rw [one_mul] at hF
  have hOmegaAux9 : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hOmega3)
  filter_upwards [hF.eventually (eventually_ne_nhds hOmegaAux9)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem eventually_ne_j_mul_shift_div {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, complexModularJ (p * (y * I)) ≠ complexModularJ ((y * I + k) / p) := by
  have hp0 : 0 < p := by omega
  have hpAux3 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinf : Tendsto (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) = fun y ↦ (p : ℝ) * y := by
      funext y
      simp
    rw [e]
    exact tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hp0)
  set c : ℝ := 2 * Real.pi / p - 2 * Real.pi * p with hc
  have hNegative : c < 0 := by
    have h1 : 2 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 : 4 * Real.pi ≤ 2 * Real.pi * p := by nlinarith [Real.pi_pos]
    rw [hc]
    nlinarith [Real.pi_pos]
  set R : ℝ → ℂ := fun y ↦
    cexp (2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p)) with hRDef
  have hR : Tendsto R atTop (𝓝 0) := by
    have e : ∀ y : ℝ, 2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p) =
        ((y * c : ℝ) : ℂ) + (-(2 * Real.pi * I * k / p)) := by
      intro y
      rw [hc]
      push_cast
      linear_combination (2 * Real.pi * p * y - 2 * Real.pi * y / p) * I_sq
    have e2 : R = fun y : ℝ ↦ ((Real.exp (y * c) : ℝ) : ℂ) * cexp (-(2 * Real.pi * I * k / p)) := by
      funext y
      simp only [hRDef, e, Complex.exp_add, Complex.ofReal_exp]
    rw [e2]
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (y * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hNegative)
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const
      (cexp (-(2 * Real.pi * I * k / p)))
    simpa using h2
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * (p * (y * I))) =
      cexp (2 * Real.pi * I * ((y * I + k) / p)) * R y := by
    intro y
    simp only [hRDef]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hF := (j_mul_q_tendsto_one hinf).sub
    ((j_mul_q_tendsto_one (im_shift_div_tendsto_atTop hp0 k)).mul hR)
  have hAux2 : (1 : ℂ) - 1 * 0 ≠ 0 := by norm_num
  filter_upwards [hF.eventually (eventually_ne_nhds hAux2)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem norm_j_imag_axis_tendsto_atTop :
    Tendsto (fun y : ℝ ↦ ‖complexModularJ (y * I)‖) atTop atTop := by
  have hMapAux4 : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((y : ℂ) * I).im) = id := by
      funext y
      simp
    rw [e]
    exact tendsto_id
  have hT := (j_mul_q_tendsto_one hMapAux4).norm
  rw [norm_one] at hT
  have e : ∀ y : ℝ, ‖complexModularJ (y * I)‖ =
      ‖complexModularJ (y * I) * cexp (2 * Real.pi * I * (y * I))‖ *
        Real.exp (2 * Real.pi * y) := by
    intro y
    rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    have : (2 * Real.pi * I * (y * I)).re + 2 * Real.pi * y = 0 := by
      simp
    rw [this, Real.exp_zero, mul_one]
  simp_rw [e]
  exact hT.pos_mul_atTop one_pos
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity)))

open MvPolynomial in
private theorem eq_zero_of_infinite_fibers_many_roots {p : ℕ} {A : MvPolynomial (Fin 2) ℂ}
    (hA : A.degreeOf 1 ≤ p) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∃ f : Fin (p + 1) → ℂ, Function.Injective f ∧ ∀ i, eval ![x, f i] A = 0) :
    A = 0 := by
  set A' := rename (Equiv.swap (0 : Fin 2) 1) A with hA'
  set B := finSuccEquiv ℂ 1 A' with hB
  have hdeg : B.natDegree ≤ p := by
    have hPair2 := degreeOf_rename_of_injective (p := A) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1
    rw [Equiv.swap_apply_right] at hPair2
    rw [hB, natDegree_finSuccEquiv, hA', hPair2]
    exact hA
  have hRealization : ∀ x y : ℂ, Polynomial.eval y (Polynomial.map (eval ![x]) B) = eval ![x, y] A := by
    intro x y
    rw [hB, ← eval_eq_eval_mv_eval', hA', eval_rename]
    have hWitness : (Fin.cons y ![x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → ℂ) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [hWitness]
  have hcoeff : ∀ m, B.coeff m = 0 := by
    intro m
    apply funext_set (fun _ ↦ S) (fun _ ↦ hS)
    intro v hWitness
    have hNz2 : v 0 ∈ S := hWitness 0 (Set.mem_univ _)
    obtain ⟨f, hf, hRoot5⟩ := h (v 0) hNz2
    have hQ : Polynomial.map (eval ![v 0]) B = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun i ↦ ?_) ?_
      · rw [hRealization]
        exact hRoot5 i
      · rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans hdeg) (Nat.lt_succ_self p)
    have hm := congrArg (fun q ↦ Polynomial.coeff q m) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    have hv1 : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [map_zero, hv1]
    exact hm
  have hB0 : B = 0 := Polynomial.ext fun m ↦ by rw [hcoeff m, Polynomial.coeff_zero]
  have hNonneg : A' = 0 := (finSuccEquiv ℂ 1).injective (by rw [← hB, hB0, map_zero])
  exact rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact hNonneg)

private theorem mobius_denom_ne_zero {a b c d : ℤ} (hDetAux4 : a * d - b * c ≠ 0) {τ : ℂ}
    (hτ : 0 < τ.im) : (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have hMapAux4 : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp hMapAux4).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by exact_mod_cast (by simpa using h : (d : ℂ) = 0)
  simp [hd] at hDetAux4

private theorem mobius_im_pos {a b c d : ℤ} (hDetAux4 : 0 < a * d - b * c) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < (integerMobiusTransform a b c d τ).im := by
  have hw := mobius_denom_ne_zero hDetAux4.ne' hτ
  have hn : 0 < Complex.normSq ((c : ℂ) * τ + d) := Complex.normSq_pos.mpr hw
  have key : (integerMobiusTransform a b c d τ).im =
      ((a * d - b * c : ℤ) : ℝ) * τ.im / Complex.normSq ((c : ℂ) * τ + d) := by
    rw [integerMobiusTransform, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos (by exact_mod_cast hDetAux4) hτ) hn

private theorem analyticAt_mobius2 {a b c d : ℤ} {τ : ℂ} (hτ : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (integerMobiusTransform a b c d) τ := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (a : ℂ) * z + b) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) * z + d) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact h1.div h2 hτ

private theorem analyticAt_mvPolynomial_eval3 {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun τ ↦ MvPolynomial.eval ![f τ, g τ] A) z := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hP.mul ?_
    fin_cases i
    · simpa using hf
    · simpa using hg

private theorem mobius_comp {a b c d x y z w : ℤ} {τ : ℂ} (h₁ : (z : ℂ) * τ + w ≠ 0) :
    integerMobiusTransform a b c d (integerMobiusTransform x y z w τ) =
      integerMobiusTransform (a * x + b * z) (a * y + b * w) (c * x + d * z) (c * y + d * w) τ := by
  have e₁ : (a : ℂ) * ((x * τ + y) / (z * τ + w)) + b =
      ((a * x + b * z) * τ + (a * y + b * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  have e₂ : (c : ℂ) * ((x * τ + y) / (z * τ + w)) + d =
      ((c * x + d * z) * τ + (c * y + d * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  simp only [integerMobiusTransform]
  rw [e₁, e₂, div_div_div_cancel_right₀ h₁]
  push_cast
  ring

private theorem j_add_int (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    complexModularJ (τ + k) = complexModularJ τ := by
  have := jFunction_sl2_invariant (a := 1) (b := k) (c := 0) (d := 1) (by ring) hτ
  simpa [integerMobiusTransform] using this

private theorem im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [integerMobiusTransform] using mobius_im_pos (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) hτ

private theorem j_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    complexModularJ (-1 / τ) = complexModularJ τ := by
  have := jFunction_sl2_invariant (a := 0) (b := -1) (c := 1) (d := 0) (by ring) hτ
  simpa [integerMobiusTransform] using this

private theorem im_natCast_mul_pos {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((p : ℂ) * τ).im := by
  simpa using mul_pos (Nat.cast_pos.mpr hp) hτ

private theorem im_div_nat_pos {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (p : ℂ)).im := by
  simpa using div_pos hτ (Nat.cast_pos.mpr hp)

private theorem j_relation_global_of_local {p : ℕ} (hp0 : 0 < p) {a b c d : ℤ}
    (hDetAux4 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ} {τ₀ : ℂ} (hTauHalf : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (integerMobiusTransform a b c d τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (integerMobiusTransform a b c d τ)] A = 0 := by
  have hdet' : 0 < a * d - b * c := by rw [hDetAux4]; exact_mod_cast hp0
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun τ ↦ MvPolynomial.eval
      ![complexModularJ τ, complexModularJ (integerMobiusTransform a b c d τ)] A) {z : ℂ | 0 < z.im} :=
    fun τ hτ ↦ analyticAt_mvPolynomial_eval3 (analyticAt_jOnComplex hτ)
      ((analyticAt_jOnComplex (mobius_im_pos hdet' hτ)).comp
        (analyticAt_mobius2 (mobius_denom_ne_zero hdet'.ne' hτ))) A
  intro τ hτ
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hTauHalf h hτ

private theorem j_relation_mul_or_div_of_det_prime {p : ℕ} (hp : p.Prime) {a b c d : ℤ}
    (hDetAux4 : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (integerMobiusTransform a b c d τ)] A = 0) :
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (p * τ)] A = 0) ∨
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (τ / p)] A = 0) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.1, hc.2] at hDetAux4
    simp at hDetAux4
    exact hp.ne_zero (by exact_mod_cast hDetAux4.symm)
  set hNormSmul := Int.gcd c d with hgn
  have hgPos : 0 < hNormSmul := Int.gcd_pos_iff.mpr hcd
  have hBezout : (hNormSmul : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  obtain ⟨c', hc'⟩ : (hNormSmul : ℤ) ∣ c := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ : (hNormSmul : ℤ) ∣ d := Int.gcd_dvd_right c d
  have hg0 : (hNormSmul : ℤ) ≠ 0 := by exact_mod_cast hgPos.ne'
  have hγ : d' * Int.gcdB c d - Int.gcdA c d * (-c') = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    calc (hNormSmul : ℤ) * (d' * Int.gcdB c d - Int.gcdA c d * -c')
        = (hNormSmul * c') * Int.gcdA c d + (hNormSmul * d') * Int.gcdB c d := by ring
      _ = c * Int.gcdA c d + d * Int.gcdB c d := by rw [← hc', ← hd']
      _ = hNormSmul := hBezout.symm
  set α := a * d' - b * c' with hα
  set β := a * Int.gcdA c d + b * Int.gcdB c d with hβ
  have hAlphaSpec7 : α * hNormSmul = p := by rw [← hDetAux4, hα, hc', hd']; ring
  have hcomp : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ ((α * τ + β) / hNormSmul)] A = 0 := by
    intro τ hτ
    have hGammaPos3 : 0 < d' * Int.gcdB c d - Int.gcdA c d * (-c') := by rw [hγ]; norm_num
    have hσ := mobius_im_pos hGammaPos3 hτ
    have h1 := h _ hσ
    rw [jFunction_sl2_invariant hγ hτ,
      mobius_comp (mobius_denom_ne_zero hGammaPos3.ne' hτ)] at h1
    have e1 : c * d' + d * -c' = 0 := by rw [hc', hd']; ring
    have e2 : c * Int.gcdA c d + d * Int.gcdB c d = hNormSmul := hBezout.symm
    rw [e1, e2] at h1
    have e3 : integerMobiusTransform (a * d' + b * -c') (a * Int.gcdA c d + b * Int.gcdB c d) 0 hNormSmul τ =
        (α * τ + β) / hNormSmul := by
      simp only [integerMobiusTransform, hα, hβ]
      push_cast
      ring
    rwa [e3] at h1
  have hdvd : hNormSmul ∣ p := by
    have : (hNormSmul : ℤ) ∣ (p : ℤ) := ⟨α, by rw [← hAlphaSpec7]; ring⟩
    exact_mod_cast this
  rcases hp.eq_one_or_self_of_dvd hNormSmul hdvd with h1 | h1
  · left
    intro τ hτ
    have hAlphaP : (α : ℂ) = p := by
      have : α = p := by simpa [h1] using hAlphaSpec7
      rw [this]; push_cast; ring
    have := hcomp τ hτ
    rw [h1, hAlphaP] at this
    simp only [Nat.cast_one, div_one] at this
    rwa [j_add_int β (im_natCast_mul_pos hp.pos hτ)] at this
  · right
    intro τ hτ
    have hα1 : (α : ℂ) = 1 := by
      have : α * p = 1 * p := by rw [one_mul]; simpa [h1] using hAlphaSpec7
      have := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) this
      rw [this]; push_cast; ring
    have hτ' : 0 < (τ + ((-β : ℤ) : ℂ)).im := by simpa using hτ
    have := hcomp _ hτ'
    rw [hα1, h1, j_add_int (-β) hτ] at this
    have e : (1 * (τ + ((-β : ℤ) : ℂ)) + β) / ((p : ℤ) : ℂ) = τ / p := by push_cast; ring
    simpa [e] using this

private theorem j_relation_mul_of_div {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (τ / p)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (p * τ)] A = 0 := by
  intro τ hτ
  have h1 := h _ (im_neg_one_div_pos hτ)
  have hpτ := im_natCast_mul_pos hp0 hτ
  have hNonzero : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have e : -1 / τ / (p : ℂ) = -1 / (p * τ) := by
    field_simp
  rw [j_neg_one_div hτ, e, j_neg_one_div hpτ] at h1
  exact h1

private theorem j_relation_div_of_mul {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (p * τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (τ / p)] A = 0 := by
  intro τ hτ
  have h1 := h _ (im_neg_one_div_pos hτ)
  have hNormPos := im_div_nat_pos hp0 hτ
  have hNonzero : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e : (p : ℂ) * (-1 / τ) = -1 / (τ / p) := by
    field_simp
  rw [j_neg_one_div hτ, e, j_neg_one_div hNormPos] at h1
  exact h1

theorem j_relation_eq_zero_of_degree_le_prime {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (hDetAux4 : a * d - b * c = p)
    {A : MvPolynomial (Fin 2) ℂ} (hA : A.degreeOf 1 ≤ p) {τ₀ : ℂ} (hTauHalf : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (integerMobiusTransform a b c d τ)] A = 0) :
    A = 0 := by
  have hp0 : 0 < p := hp.pos
  have imported_bound_spec := j_relation_global_of_local hp0 hDetAux4 hTauHalf h
  have hmul : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ (p * τ)] A = 0 := by
    rcases j_relation_mul_or_div_of_det_prime hp hDetAux4 imported_bound_spec with h1 | h1
    · exact h1
    · exact j_relation_mul_of_div hp0 h1
  have hDivEq2 := j_relation_div_of_mul hp0 hmul
  have hk : ∀ (k : ℕ) (τ : ℂ), 0 < τ.im →
      MvPolynomial.eval ![complexModularJ τ, complexModularJ ((τ + k) / p)] A = 0 := by
    intro k τ hτ
    have hkStep : 0 < (τ + ((k : ℤ) : ℂ)).im := by simpa using hτ
    have := hDivEq2 _ hkStep
    rw [j_add_int k hτ] at this
    simpa using this
  have hRealization : ∀ᶠ y : ℝ in atTop, 0 < y ∧
      (∀ k l : Fin p, k ≠ l → complexModularJ ((y * I + (k : ℕ)) / p) ≠
        complexModularJ ((y * I + (l : ℕ)) / p)) ∧
      ∀ k : Fin p, complexModularJ (p * (y * I)) ≠ complexModularJ ((y * I + (k : ℕ)) / p) := by
    refine (eventually_gt_atTop 0).and ((Filter.eventually_all.mpr fun k ↦
      Filter.eventually_all.mpr fun l ↦ ?_).and
        (Filter.eventually_all.mpr fun k ↦ eventually_ne_j_mul_shift_div hp.two_le k))
    by_cases hCeil : k = l
    · exact Filter.Eventually.of_forall fun y h ↦ absurd hCeil h
    · exact (eventually_ne_j_shift_div hp0 k.2 l.2 (fun h ↦ hCeil (Fin.ext h))).mono
        fun y hy _ ↦ hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hRealization
  have hS : ((fun y : ℝ ↦ complexModularJ (y * I)) '' Set.Ici Y).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨y, hy1, hy2⟩ :=
      ((norm_j_imag_axis_tendsto_atTop.eventually_gt_atTop R).and (eventually_ge_atTop Y)).exists
    exact absurd (hR _ ⟨y, hy2, rfl⟩) (not_le.mpr hy1)
  apply eq_zero_of_infinite_fibers_many_roots hA hS
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hy0, hCeil, hinf⟩ := hY y hy
  have hyI : 0 < ((y : ℂ) * I).im := by simpa using hy0
  refine ⟨Fin.cons (complexModularJ (p * (y * I)))
    (fun k : Fin p ↦ complexModularJ ((y * I + (k : ℕ)) / p)), ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, fun k l hKLe2 ↦ ?_⟩
    · rintro ⟨k, hk⟩
      exact hinf k hk.symm
    · by_contra hNonzero
      exact hCeil k l hNonzero hKLe2
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using hmul _ hyI
    · simpa using hk k _ hyI

end ArithmeticResults
