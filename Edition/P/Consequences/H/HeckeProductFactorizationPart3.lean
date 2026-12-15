/- Reading edition
Factors a product of auxiliary functions over matrices of fixed determinant as a power of
p times Hecke-type products of j-differences, first near the cusp then everywhere by
analytic continuation.
-/

module
public import P.Consequences.B.BranchFactorsAndAnalyticMultiplicityPart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.M.ModularPolynomialAndOrbitHeightStatementsPart3
import P.Consequences.N.NonvanishingNearCuspEstimatesPart3
import P.Consequences.H.HeckeProductFromTriangularCoefficientsPart3
import P.Consequences.M.ModularMatrixCoefficientEstimates
import P.Consequences.D.DiscriminantRatioModularInvariancePart3
import P.Consequences.M.ModularJInvariantUnderSLTwoPart3
import P.AdditionalResults.U.UnboundedJInvariantAndPolynomialIdentity

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private theorem prod_disc_ratio_pow_eq (ht : t ≠ 0) {N : ℕ} (hN : p ∣ N) {σ : ℍ} (hσ : 1 / 3 < σ.im) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : ModMatrix p => ψ.det = t),
      (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N else 0) *
        (discriminantTwist 1 ψ σ / ModularForm.discriminant σ) ^ N =
      (p : ℂ) ^ (12 * N * (Finset.univ.filter fun ψ : ModMatrix p => ψ.det = t ∧ ψ 1 0 = 0).card) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hg := NonvanishingNearCusp.prod6 (s := Finset.univ.filter fun ψ : ModMatrix p => ψ.det = t) fun ψ _ =>
    (NonvanishingNearCusp.const (pow_ne_zero (if ψ 1 0 = 0 then 12 * N else 0) hp)).mul (discriminant_ratio_pow_nonvanishing 1 ψ hN)
  refine (hg.eq_limit_of_invariant_ratio (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ).trans ?_
  · have hb := det_fiber_bijective_mul_left_right (t := t) (U := g.1.map (↑))
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2 det_one
    refine (Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_).symm
    have h := congrArg (· ^ N) (coordinateRatio_SL2_invariant ((Finset.mem_filter.1 hψ).2 ▸ ht) g τ)
    simp only [mul_div_assoc, mul_pow, ← pow_mul, ite_mul, zero_mul] at h
    rw [Matrix.mul_one, h]
  · simp only [mul_one, Finset.prod_pow_eq_pow_sum, ← Finset.sum_filter, Finset.filter_filter,
      Finset.sum_const, smul_eq_mul, mul_comm (12 * N)]

private theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) {x : ℂ} (hx : x ≠ 0) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private theorem eq_of_eventually_eq_atImInfty {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (h : ∀ᶠ τ in atImInfty, f τ = g τ) (τ : ℍ) : f τ = g τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 h
  obtain ⟨σ, hσ⟩ := (show ∀ᶠ z in atImInfty, Y < z.im from
    tendsto_comap.eventually (eventually_gt_atTop Y)).exists
  refine sub_eq_zero.1 (congrFun (eq_zero_of_frequently (τ := σ) (hf.sub hg)
    (Eventually.frequently ?_)) τ)
  filter_upwards [nhdsWithin_le_nhds
    ((isOpen_lt continuous_const continuous_im).mem_nhds hσ)] with z hz
  exact sub_eq_zero.2 (hY z (le_of_lt hz))

private theorem mdiff_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, MDiff (f i)) :
    MDiff fun τ => ∏ i ∈ s, f i τ :=
  Finset.prod_fn s f ▸ MDifferentiable.prod h

private theorem mdiff_j : MDiff modularJ :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

private theorem j_eventually_ne (a : ℂ) : ∀ᶠ τ in atImInfty, modularJ τ ≠ a :=
  (ModularInvariant.tendsto_norm_j_atImInfty.eventually_ne_atTop ‖a‖).mono
    fun _ h h' => h (congrArg norm h')

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p} {R : ModMatrix p → ℍ → ℍ → ℂ}

private theorem mdiff_aux_both (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem prod_eventually_eq_hecke (hIndexJ : jSurjectiveOrbits) (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0)
    (h : AuxiliaryData c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ ∈ Finset.univ.filter (fun ψ : ModMatrix p => ψ.det = t), R ψ τ σ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : ModMatrix p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
          (modularJ τ - modularJ (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * summedCoeff c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hN := H.prime_dvd_and_le_level.1
  obtain ⟨Y₁, hYSpec2⟩ := exp_logTail_nonvanishing H
  obtain ⟨Y₂, hPos29⟩ := exists_factor_qParam_sub_j (p := p) hIndexJ
  choose! u hu using hPos29
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have hSigmaZero : 1 / 3 < σ.im := by linarith
  have hPowerRelation : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set O := Finset.univ.filter fun ψ : ModMatrix p => ψ.det = t
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * summedCoeff c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then triangularWeight t c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ heckeRepresentatives k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [heckeRepresentatives, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(ofComplex_affine_spec _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(ofComplex_affine_spec _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (NonvanishingNearCusp.prod6 (s := O) fun ψ hψ =>
    (((((nonvanishingNearCusp_qParam_zpow (-exponentSum2 0 c ψ m₀)).mul (NonvanishingNearCusp.const (zpow_ne_zero
      (-exponentSum2 1 c ψ m₀) (qParam_ne_zero (h := p) σ)))).mul (hYSpec2 σ
      (by linarith [le_abs_self Y₁]) ψ (Finset.mem_filter.1 hψ).2)).pow 24).mul
      (discriminant_ratio_pow_nonvanishing 0 ψ hN)).mul (NonvanishingNearCusp.const (mul_ne_zero (pow_ne_zero
      (if ψ 1 0 = 0 then 12 * N₀ else 0) hp) ((discriminant_ratio_pow_nonvanishing 1 ψ hN).ne_zero σ hSigmaZero)))).mul
    ((NonvanishingNearCusp.prod6 (s := Finset.Icc 1 m₀) fun k hk => NonvanishingNearCusp.prod6 (s := heckeRepresentatives k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ hPowerRelation).1.pow E))
  obtain ⟨g, hgDef, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ NonvanishingNearCusp p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
    (modularJ τ - modularJ (ρ x)) ^ e x with hM
  have hMAux4 : MDiff M := mdiff_finset_prod fun _ _ => mdiff_finset_prod fun _ _ =>
    (mdiff_j.sub mdifferentiable_const).pow _
  have hRAux : MDiff fun τ => ∏ ψ ∈ O, R ψ τ σ :=
    mdiff_finset_prod fun ψ hψ => (mdiff_aux_both h (Finset.mem_filter.1 hψ).2 σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → modularJ τ ≠ modularJ σ → ∏ ψ ∈ O, R ψ τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ ∈ O, finiteProduct c ψ m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ heckeRepresentatives k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (modularJ τ - modularJ σ)) ^ E := by
      rw [← (hu σ hPowerRelation).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (triangular_product_eq_hecke_product H _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ ∈ O, (modularJ τ - modularJ σ) ^ jExponent c ψ m₀ = (modularJ τ - modularJ σ) ^ E := by
      rw [prod_zpow_eq_zpow_sum _ _ hj', sum_j_exponent_eq_diagonal_weight H, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [hgDef]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC ψ (Finset.mem_filter.1 hψ).2 τ σ
      ((hB ⟨ψ, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, modularRatio, normalizedProduct,
      mul_div_mul_comm]
    ring
  have hMBound : ∀ᶠ τ in atImInfty, M τ * (modularJ τ - modularJ σ) ≠ 0 := by
    filter_upwards [j_eventually_ne (modularJ σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (heckeRepresentatives k)).2 fun x _ =>
        j_eventually_ne (modularJ (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have hgSpec := fun τ => hg.eq_limit_of_invariant_ratio (τ := τ)
    (N := fun τ => (∏ ψ ∈ O, R ψ τ σ) * (modularJ τ - modularJ σ)) (M := fun τ => M τ * (modularJ τ - modularJ σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, modular_j_smul_eq])
    (hMAux4.mul (mdiff_j.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using hMBound.exists) fun τ hτ => ?_
  · refine eq_of_eventually_eq_atImInfty hRAux (mdifferentiable_const.mul hMAux4) ?_
    filter_upwards [j_eventually_ne (modularJ σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, hgSpec τ h₂, ← prod_disc_ratio_pow_eq ht hN hSigmaZero]
    congr 1
    have h1 := triangular_product_eq_hecke_product H 0 σ
    have h2 : ∀ ψ : ModMatrix p, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ triangularCoeff c ψ a b d =
          qParam p σ ^ exponentSum2 1 c ψ m₀ := fun ψ => by
      simp only [exponentSum2, ← prod_zpow_eq_zpow_sum _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (exponentSum2 1 c ψ m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · have hb := det_fiber_bijective_mul_left_right (t := t) (V := γ.1.map (↑)) det_one
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).2
    rw [modular_j_smul_eq, Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_]
    rw [Matrix.one_mul]
    exact (h.center_equivariant ψ γ 1 τ σ (Finset.mem_filter.1 hψ).2).2
  · by_cases hj : modularJ τ = modularJ σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem AuxiliaryData.prod_eq (hIndexJ : jSurjectiveOrbits) (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0)
    (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : ModMatrix p => ψ.det = t), R ψ τ₁ τ₂ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : ModMatrix p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ heckeRepresentatives k,
          (modularJ τ₁ - modularJ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * summedCoeff c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine eq_of_eventually_eq_atImInfty (mdiff_finset_prod fun ψ hψ =>
    (mdiff_aux_both h (Finset.mem_filter.1 hψ).2 τ₁).2) (mdifferentiable_const.mul
      (mdiff_finset_prod fun k hk => mdiff_finset_prod fun x hx => ?_))
    ((prod_eventually_eq_hecke hIndexJ H ht h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [heckeRepresentatives, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (mdiff_j.comp (mdiff_ofComplex_affine _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

end ArithmeticResults
