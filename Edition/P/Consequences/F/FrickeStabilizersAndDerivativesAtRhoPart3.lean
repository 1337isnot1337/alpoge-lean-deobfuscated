/- Reading edition
Classifies matrices preserving the third Fricke function at ρ and establishes nonvanishing
and transformation laws for the derivative of the first Fricke function there.
-/

module
public import P.Consequences.G.GaloisDescentForFrickeExpansionsPart3
import P.Consequences.T.TorsionWeierstrassModularTransformationPart3
import P.Consequences.L.LatticeInvariantsAsEisensteinPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Topology

variable {p : ℕ} [Fact p.Prime]

def rhoStabilizerGenerator (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 1]

private lemma matrix_eq_of_pointwise_agreement {ι : Type*} [Fintype ι] (hι : Fintype.card ι < p)
    (U : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ a, a ≠ 0 → ∃ i, M *ᵥ a = U i *ᵥ a) : ∃ i, M = U i := by
  choose f hf using fun t : ZMod p => h ![1, t] (fun e => by simpa using congrFun e 0)
  obtain ⟨s, t, hst, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rwa [ZMod.card])
  refine ⟨f s, ?_⟩
  have hs := hf s
  have ht := e ▸ hf t
  have row : ∀ i, M i 0 = U (f s) i 0 ∧ M i 1 = U (f s) i 1 := by
    intro i
    have a := congrFun hs i
    have b := congrFun ht i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at a b
    have h1 : M i 1 = U (f s) i 1 :=
      mul_right_cancel₀ (sub_ne_zero.2 hst) (by linear_combination a - b)
    exact ⟨by linear_combination a - s * h1, h1⟩
  ext i j
  fin_cases j
  · exact (row i).1
  · exact (row i).2

theorem exp_two_pi_i_div_three_eq_rho : Complex.exp (2 * π * Complex.I / 3) = (ρ : ℂ) := by
  have h : (2 * π * Complex.I / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num [ρ]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num [ρ]

private lemma coe_st_smul (τ : ℍ) :
    (((ModularGroup.S * ModularGroup.T) • τ : ℍ) : ℂ) = -((τ : ℂ) + 1)⁻¹ := by
  rw [mul_smul, modular_S_smul, modular_T_smul]
  simp only [coe_vadd, Complex.ofReal_one, inv_neg, add_comm]

private lemma rho_add_one_ne_zero : (ρ : ℂ) + 1 ≠ 0 := fun h =>
  pow_ne_zero 2 ρ.ne_zero (by linear_combination ρ_sq - h)

private lemma rho_sq_ne_one : (ρ : ℂ) ^ 2 ≠ 1 := fun h => by
  have h1 : (ρ : ℂ) = -2 := by linear_combination ρ_sq - h
  have h2 := ρ_sq
  rw [h1] at h2
  norm_num at h2

private lemma st_smul_rho : (ModularGroup.S * ModularGroup.T) • ρ = ρ := by
  ext
  rw [coe_st_smul]
  have := rho_add_one_ne_zero
  field_simp
  linear_combination -ρ_sq

private lemma st_mod_eq_rho_generator :
    (ModularGroup.S * ModularGroup.T).1.map ((↑) : ℤ → ZMod p) = rhoStabilizerGenerator p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoStabilizerGenerator, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma rho_generator_mul_adjugate_mul_vec (u : Fin 2 → ZMod p) :
    rhoStabilizerGenerator p *ᵥ (rhoStabilizerGenerator p).adjugate *ᵥ u = u := by
  rw [mulVec_mulVec, mul_adjugate]
  simp [rhoStabilizerGenerator, det_fin_two]

private lemma automorphy_factor_st_rho : automorphyFactor (ModularGroup.S * ModularGroup.T) ρ = ρ + 1 := by
  simp [automorphyFactor, ModularGroup.coe_S, ModularGroup.coe_T]

private lemma latticeC4_rho_eq_zero : latticeC4 ρ = 0 := by
  have h := (lattice_invariants_smul (ModularGroup.S * ModularGroup.T) ρ).1
  rw [st_smul_rho, automorphy_factor_st_rho] at h
  refine (mul_eq_zero.1 (?_ : ((ρ : ℂ) ^ 2 - 1) * latticeC4 ρ = 0)).resolve_left
    (sub_ne_zero.2 rho_sq_ne_one)
  linear_combination -h - latticeC4 ρ * ((ρ : ℂ) ^ 2 + 3 * ρ + 1) * ρ_sq

private lemma lattice_c6_rho_ne_zero : latticeC6 ρ ≠ 0 := fun h =>
  latticeDisc_ne_zero ρ (by simp [latticeDiscriminant, h, latticeC4_rho_eq_zero])

private lemma torsion_wp_neg (u : Fin 2 → ZMod p) (τ : ℍ) : torsionWeierstrassP p (-u) τ = torsionWeierstrassP p u τ := by
  have h := torsion_wp_smul p (-1) u τ
  have hM : (-1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, ModularGroup.SL_neg_smul, one_smul, neg_mulVec, one_mulVec] at h
  simpa [automorphyFactor] using h

private lemma torsion_wp_adjugate_at_rho (u : Fin 2 → ZMod p) :
    torsionWeierstrassP p ((rhoStabilizerGenerator p).adjugate *ᵥ u) ρ = (ρ : ℂ) ^ 2 * torsionWeierstrassP p u ρ := by
  have h := torsion_wp_smul p (ModularGroup.S * ModularGroup.T) ((rhoStabilizerGenerator p).adjugate *ᵥ u) ρ
  rw [st_mod_eq_rho_generator, rho_generator_mul_adjugate_mul_vec, st_smul_rho, automorphy_factor_st_rho] at h
  rw [h]
  linear_combination (-torsionWeierstrassP p ((rhoStabilizerGenerator p).adjugate *ᵥ u) ρ * ((ρ : ℂ) ^ 2 + ρ - 1)) * ρ_sq

private lemma eq_or_eq_neg_of_torsionWeierstrassP_rho_eq (hS : wpDifferenceUnits) {a b : Fin 2 → ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : torsionWeierstrassP p a ρ = torsionWeierstrassP p b ρ) : a = b ∨ a = -b := by
  by_contra hNonzero
  rw [not_or] at hNonzero
  exact (hS p a b ha hb hNonzero.1 hNonzero.2).1 ρ h

private lemma rho_adjugate_mul_vec_ne_zero {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    (rhoStabilizerGenerator p).adjugate *ᵥ u ≠ 0 := fun h =>
  hu (by rw [← rho_generator_mul_adjugate_mul_vec u, h, mulVec_zero])

private lemma torsion_wp_rho_ne_zero (hS : wpDifferenceUnits) (hp : 3 < p) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : torsionWeierstrassP p u ρ ≠ 0 := by
  intro h0
  have h3 : (3 : ZMod p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)))
      (by omega)
  have key : u 0 = 0 → u 1 = 0 → False := fun h0 h1 =>
    hu (by ext i; fin_cases i <;> simp [h0, h1])
  have hStabilizer6 : (rhoStabilizerGenerator p).adjugate *ᵥ u = ![u 0 + u 1, -u 0] := by
    ext i
    fin_cases i <;> simp [rhoStabilizerGenerator, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two]
  rcases eq_or_eq_neg_of_torsionWeierstrassP_rho_eq hS (rho_adjugate_mul_vec_ne_zero hu) hu
    (by rw [torsion_wp_adjugate_at_rho, h0, mul_zero]) with e | e <;> rw [hStabilizer6] at e
  · have e0 : u 0 + u 1 = u 0 := congrFun e 0
    have e1 : -u 0 = u 1 := congrFun e 1
    exact key (by linear_combination -e1 - e0) (by linear_combination e0)
  · have e0 : u 0 + u 1 = -u 0 := congrFun e 0
    have e1 : -u 0 = -u 1 := congrFun e 1
    have h : u 0 = 0 := mul_left_cancel₀ h3 (by linear_combination e0 - e1)
    exact key h (by linear_combination e1 + h)

def signedRhoGeneratorPower (p : ℕ) (i : Bool × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  if i.1 then -rhoStabilizerGenerator p ^ i.2.val else rhoStabilizerGenerator p ^ i.2.val

private lemma adjugate_neg_fin_two (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (-M).adjugate = -M.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

theorem fricke_two_rho_stabilizer (hS : wpDifferenceUnits) (hp : 6 < p) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      frickeFunction 2 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = frickeFunction 2 p u ρ) :
    ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = signedRhoGeneratorPower p i := by
  have hadj : ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate = (signedRhoGeneratorPower p i).adjugate := by
    refine matrix_eq_of_pointwise_agreement (by simpa using hp) _ _ fun u hu => ?_
    have hu' := gl_adjugate_mul_vec_ne_zero h hu
    have h3 := hh u hu
    simp only [frickeFunction, div_left_inj' (latticeDisc_ne_zero ρ),
      mul_right_inj' lattice_c6_rho_ne_zero] at h3
    have hAdjugateActionStep : ∀ j : Fin 3, (rhoStabilizerGenerator p ^ j.val).adjugate *ᵥ u ≠ 0 →
        torsionWeierstrassP p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ =
          torsionWeierstrassP p ((rhoStabilizerGenerator p ^ j.val).adjugate *ᵥ u) ρ →
        ∃ i, (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u =
          (signedRhoGeneratorPower p i).adjugate *ᵥ u := by
      intro j hj e
      rcases eq_or_eq_neg_of_torsionWeierstrassP_rho_eq hS hu' hj e with e' | e'
      · exact ⟨(false, j), by simpa [signedRhoGeneratorPower] using e'⟩
      · exact ⟨(true, j), by rw [e', signedRhoGeneratorPower, ite_eq_left rfl, adjugate_neg_fin_two, neg_mulVec]⟩
    have hsq : (rhoStabilizerGenerator p ^ 2).adjugate *ᵥ u =
        (rhoStabilizerGenerator p).adjugate *ᵥ (rhoStabilizerGenerator p).adjugate *ᵥ u := by
      rw [sq, adjugate_mul_distrib, mulVec_mulVec]
    generalize hx : torsionWeierstrassP p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) ρ = x at h3 hAdjugateActionStep
    have hfac : (x - torsionWeierstrassP p u ρ) * (x - (ρ : ℂ) ^ 2 * torsionWeierstrassP p u ρ) *
        (x - (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * torsionWeierstrassP p u ρ)) = 0 := by
      generalize torsionWeierstrassP p u ρ = y at h3
      have hr : (ρ : ℂ) ^ 2 * ((ρ : ℂ) ^ 2 * y) = ρ * y := by
        linear_combination y * ((ρ : ℂ) ^ 2 - ρ) * ρ_sq
      rw [hr]
      linear_combination h3 + (x - y) * (-x * y + y ^ 2 * ((ρ : ℂ) - 1)) * ρ_sq
    rcases mul_eq_zero.1 hfac with e | e
    · rcases mul_eq_zero.1 e with e | e
      · exact hAdjugateActionStep 0 (by simpa using hu) (by simpa using sub_eq_zero.1 e)
      · exact hAdjugateActionStep 1 (by simpa using rho_adjugate_mul_vec_ne_zero hu)
          (by rw [Fin.val_one, pow_one, torsion_wp_adjugate_at_rho]; exact sub_eq_zero.1 e)
    · refine hAdjugateActionStep 2 ?_ ?_
      · change (rhoStabilizerGenerator p ^ 2).adjugate *ᵥ u ≠ 0
        rw [hsq]
        exact rho_adjugate_mul_vec_ne_zero (rho_adjugate_mul_vec_ne_zero hu)
      · change x = torsionWeierstrassP p ((rhoStabilizerGenerator p ^ 2).adjugate *ᵥ u) ρ
        rw [hsq, torsion_wp_adjugate_at_rho, torsion_wp_adjugate_at_rho]
        exact sub_eq_zero.1 e
  obtain ⟨i, hi⟩ := hadj
  refine ⟨i, ?_⟩
  simpa [adjugate_adjugate] using congrArg adjugate hi

theorem fricke_analytic_at_rho (hE : frickeIntegralExpansion) (i : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : AnalyticAt ℂ (fun z => frickeFunction i p u (ofComplex z)) (ρ : ℂ) := by
  obtain ⟨β, -, hβ, -⟩ := hE i p u hu
  have hM : (frickeScale i p : ℂ) ≠ 0 := by
    simp [frickeScale, (Fact.out : p.Prime).ne_zero]
  have h := (UpperHalfPlane.mdifferentiable_iff.1 hβ).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos)
  have h' := (analyticAt_const (v := (frickeScale i p : ℂ)⁻¹)).mul h
  convert h' using 1
  funext z
  simp [hM]

omit [Fact p.Prime] in
theorem fricke_zero_at_rho (u : Fin 2 → ZMod p) : frickeFunction 0 p u ρ = 0 := by
  simp [frickeFunction, latticeC4_rho_eq_zero]

noncomputable def frickeDerivAtRho (u : Fin 2 → ZMod p) : ℂ :=
  deriv (fun z => frickeFunction 0 p u (ofComplex z)) (ρ : ℂ)

theorem frickeDerivAtRho_ne_zero (hE : frickeIntegralExpansion) (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ)
    (hR : frickeRelations) (hO : jRamificationOrder) (hp : 3 < p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    frickeDerivAtRho u ≠ 0 := by
  have hj : modularJ ρ = 0 := by simp [← hIndexJ ρ, latticeJ, latticeC4_rho_eq_zero]
  have h3 : analyticOrderAt (fun z => modularJ (ofComplex z)) (ρ : ℂ) = 3 := by simpa [hj] using hO ρ
  have hJAnalyticAtRho : AnalyticAt ℂ (fun z => modularJ (ofComplex z)) (ρ : ℂ) := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.2 (Or.inl hn)] at h3
    exact absurd h3 (by norm_num)
  have h0 := fricke_analytic_at_rho hE 0 hu
  have h2 := fricke_analytic_at_rho hE 2 hu
  have hAnalyticJ : AnalyticAt ℂ (fun z => modularJ (ofComplex z) - 1728) (ρ : ℂ) := hJAnalyticAtRho.sub analyticAt_const
  have hrel : (fun z => frickeFunction 0 p u (ofComplex z)) ^ 3 = (fun z => modularJ (ofComplex z)) *
      (fun z => modularJ (ofComplex z) - 1728) * fun z => frickeFunction 2 p u (ofComplex z) :=
    funext fun z => (hR p u (ofComplex z)).2
  have hOrderRelation := congrArg (analyticOrderAt · (ρ : ℂ)) hrel
  have e1 : analyticOrderAt (fun z => modularJ (ofComplex z) - 1728) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by simp [hj]))
  have e2 : analyticOrderAt (fun z => frickeFunction 2 p u (ofComplex z)) (ρ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (by
      simp [frickeFunction, lattice_c6_rho_ne_zero, latticeDisc_ne_zero, torsion_wp_rho_ne_zero hS hp hu]))
  simp only [analyticOrderAt_pow h0, analyticOrderAt_mul (hJAnalyticAtRho.mul hAnalyticJ) h2,
    analyticOrderAt_mul hJAnalyticAtRho hAnalyticJ, h3, e1, e2, add_zero] at hOrderRelation
  intro hd
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z => frickeFunction 0 p u (ofComplex z)) (ρ : ℂ) := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h0]
    intro i hi
    interval_cases i
    · simp [fricke_zero_at_rho]
    · rw [iteratedDeriv_one]
      exact hd
  have := nsmul_le_nsmul_right hle 3
  rw [hOrderRelation] at this
  exact absurd this (by decide)

private lemma fricke_zero_deriv_rho_neg (u : Fin 2 → ZMod p) : frickeDerivAtRho (-u) = frickeDerivAtRho u := by
  simp only [frickeDerivAtRho, frickeFunction, torsion_wp_neg]

private lemma fricke_zero_deriv_rho_adjugate (hW : frickeInvariance) (hE : frickeIntegralExpansion) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) : frickeDerivAtRho ((rhoStabilizerGenerator p).adjugate *ᵥ u) = (ρ : ℂ) ^ 2 * frickeDerivAtRho u := by
  have hfix : -((ρ : ℂ) + 1)⁻¹ = ρ := by rw [← coe_st_smul, st_smul_rho]
  have hMobiusDeriv : HasDerivAt (fun z : ℂ => -(z + 1)⁻¹) ((ρ : ℂ) ^ 2) ρ := by
    refine (((hasDerivAt_id (ρ : ℂ)).add_const 1).inv rho_add_one_ne_zero).neg.congr_deriv ?_
    conv_rhs => rw [← hfix]
    simp [neg_div]
  have hout : HasDerivAt (fun z => frickeFunction 0 p u (ofComplex z)) (frickeDerivAtRho u)
      (-((ρ : ℂ) + 1)⁻¹) := by
    rw [hfix]
    exact (fricke_analytic_at_rho hE 0 hu).differentiableAt.hasDerivAt
  have heq : (fun z => frickeFunction 0 p ((rhoStabilizerGenerator p).adjugate *ᵥ u) (ofComplex z)) =ᶠ[𝓝 (ρ : ℂ)]
      (fun z => frickeFunction 0 p u (ofComplex z)) ∘ fun z : ℂ => -(z + 1)⁻¹ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ρ.im_pos] with z hz
    have h := hW 0 p (ModularGroup.S * ModularGroup.T) ((rhoStabilizerGenerator p).adjugate *ᵥ u) ⟨z, hz⟩
    rw [st_mod_eq_rho_generator, rho_generator_mul_adjugate_mul_vec] at h
    rw [ofComplex_apply_of_im_pos hz, ← h, Function.comp_apply,
      show -(z + 1)⁻¹ = _ from (coe_st_smul ⟨z, hz⟩).symm, ofComplex_apply]
  rw [frickeDerivAtRho, heq.deriv_eq, (hout.comp (ρ : ℂ) hMobiusDeriv).deriv, mul_comm]

theorem weighted_fricke_deriv_rho_transform (hW : frickeInvariance) (hE : frickeIntegralExpansion) {k : ℕ}
    {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ Y, w (-Y) = w Y)
    (hStabilizer6 : ∀ Y, w (Y * rhoStabilizerGenerator p) = (ρ : ℂ) ^ (2 * k) * w Y) (i : Bool × Fin 3)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) {u : Fin 2 → ZMod p} (hu : u ≠ 0) :
    w Y * frickeDerivAtRho ((signedRhoGeneratorPower p i).adjugate *ᵥ u) ^ k =
      w (Y * signedRhoGeneratorPower p i) * frickeDerivAtRho u ^ k := by
  have hAdjugateAction : ∀ j : ℕ, (rhoStabilizerGenerator p ^ j).adjugate *ᵥ u ≠ 0 ∧
      w Y * frickeDerivAtRho ((rhoStabilizerGenerator p ^ j).adjugate *ᵥ u) ^ k =
        w (Y * rhoStabilizerGenerator p ^ j) * frickeDerivAtRho u ^ k := by
    intro j
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [pow_succ, adjugate_mul_distrib, ← mulVec_mulVec, fricke_zero_deriv_rho_adjugate hW hE ih.1,
        ← Matrix.mul_assoc, hStabilizer6, mul_assoc, ← ih.2]
      exact ⟨rho_adjugate_mul_vec_ne_zero ih.1, by ring⟩
  unfold signedRhoGeneratorPower
  split_ifs
  · rw [adjugate_neg_fin_two, neg_mulVec, fricke_zero_deriv_rho_neg, Matrix.mul_neg, hw]
    exact (hAdjugateAction _).2
  · exact (hAdjugateAction _).2

end ArithmeticResults
