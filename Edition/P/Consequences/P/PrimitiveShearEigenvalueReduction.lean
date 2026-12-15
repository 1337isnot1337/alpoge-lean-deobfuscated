/- Reading edition
Combines residue class decompositions, additive character projections, and Hecke
coefficient recurrences to establish the conditional reduction for primitive shear
eigenvalues.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

private def IsPeriodicHolomorphicBounded (F : ℍ → ℂ) : Prop :=
  Function.Periodic (F ∘ ofComplex) 1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ IsBoundedAtImInfty F

private lemma IsPeriodicHolomorphicBounded.add {F G : ℍ → ℂ} (hF : IsPeriodicHolomorphicBounded F) (hG : IsPeriodicHolomorphicBounded G) :
    IsPeriodicHolomorphicBounded (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.add hG.2.2⟩

private lemma IsPeriodicHolomorphicBounded.const_smul2 {F : ℍ → ℂ} (c : ℂ) (hF : IsPeriodicHolomorphicBounded F) :
    IsPeriodicHolomorphicBounded (c • F) := by
  refine ⟨fun z ↦ ?_, hF.2.1.const_smul c, hF.2.2.const_smul_left c⟩
  simpa using congrArg (c * ·) (hF.1 z)

private lemma IsPeriodicHolomorphicBounded.finset_sum5 {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, IsPeriodicHolomorphicBounded (F i)) : IsPeriodicHolomorphicBounded (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ rfl, mdifferentiable_const, zero_form_isBoundedAtImInfty⟩
  | insert i t hi IH =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (IH fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma IsPeriodicHolomorphicBounded.has_sum_q_expansion {F : ℍ → ℂ} (hF : IsPeriodicHolomorphicBounded F) (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 F).coeff n * Function.Periodic.qParam 1 τ ^ n) (F τ) := by
  simpa [smul_eq_mul] using τ.hasSum_qExpansion one_pos hF.1 hF.2.1 hF.2.2

private lemma IsPeriodicHolomorphicBounded.q_expansion_coeff_eq_of_has_sum {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : IsPeriodicHolomorphicBounded F)
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (n : ℕ) :
    (qExpansion 1 F).coeff n = c n := by
  let G : C(ℍ, ℂ) := ⟨F, hF.2.1.continuous⟩
  exact (UpperHalfPlane.qExpansion_coeff_unique (f := G) one_pos
    (analyticAt_cuspFunction_zero one_pos hF.1 hF.2.1 hF.2.2)
    (fun τ ↦ by simpa [G, smul_eq_mul] using hc τ) n).symm

private lemma IsPeriodicHolomorphicBounded.ext {F G : ℍ → ℂ} (hF : IsPeriodicHolomorphicBounded F) (hG : IsPeriodicHolomorphicBounded G)
    (h : ∀ n, (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n) : F = G := by
  funext τ
  exact (hF.has_sum_q_expansion τ).unique (by simpa [h] using hG.has_sum_q_expansion τ)

private lemma IsPeriodicHolomorphicBounded.q_expansion_coeff_sum_smul {ι : Type*} (s : Finset ι) (w : ι → ℂ) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, IsPeriodicHolomorphicBounded (F i)) (n : ℕ) :
    (qExpansion 1 (∑ i ∈ s, w i • F i)).coeff n = ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n := by
  refine IsPeriodicHolomorphicBounded.q_expansion_coeff_eq_of_has_sum (c := fun n ↦ ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n)
    (IsPeriodicHolomorphicBounded.finset_sum5 s fun i hi ↦ (hF i hi).const_smul2 (w i)) (fun τ ↦ ?_) n
  have := hasSum_sum fun i hi ↦ ((hF i hi).has_sum_q_expansion τ).mul_left (w i)
  simpa [Finset.sum_apply, Finset.sum_mul, mul_assoc] using this

private lemma cusp_form_periodic_holomorphic_bdd {M : ℕ} (f : CuspForm (Gamma0 M) 2) : IsPeriodicHolomorphicBounded f := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f h1, ModularFormClass.holo f,
    ModularFormClass.bdd_at_infty f⟩

private lemma has_sum_residue_class_series {M h : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : hasIntegralQCoefficients f a) (x : ZMod h) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if (n : ZMod h) = x then (a n : ℂ) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (residueClassSeries a h x τ) := by
  have hs : Summable fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
    have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
    simpa [hc] using ((cusp_form_periodic_holomorphic_bdd f).has_sum_q_expansion τ).summable
  have hi := hs.indicator {n : ℕ | (n : ZMod h) = x}
  have he : ({n : ℕ | (n : ZMod h) = x}.indicator fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) = fun n : ℕ ↦
      (if (n : ZMod h) = x then (a n : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ n := by
    funext n
    by_cases hn : (n : ZMod h) = x <;> simp [Set.indicator, hn]
  rw [he] at hi
  convert hi.hasSum using 1
  unfold residueClassSeries
  congr 1
  funext n
  split_ifs <;> simp

private lemma lower_unipotent_pow2 (c k : ℕ) : lowerUnipotent3 c ^ k = lowerUnipotent3 (k * c) := by
  induction k with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotent3]
  | succ k ih =>
    rw [pow_succ, ih]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [lowerUnipotent3, Matrix.SpecialLinearGroup.coe_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul]

private lemma map_gl_real_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) :=
  rfl

private lemma slash_eq_of_gamma0_intertwining {M : ℕ} (f : CuspForm (Gamma0 M) 2) (g X : GL (Fin 2) ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M)
    (h : Matrix.SpecialLinearGroup.mapGL ℝ γ * g = g * X) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] (g * X) = (f : ℍ → ℂ) ∣[(2 : ℤ)] g := by
  rw [← h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

private lemma exists_sl_of_det_eq_one (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  ⟨⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩, rfl⟩

private lemma lower_unipotent_matrix2 (c : ℕ) :
    (lowerUnipotent3 c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (c : ℤ), 1] :=
  rfl

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma exists_gamma0_conjugating_translation (h m k i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ *
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (lowerUnipotent3 (k * (h ^ 2 * m)))) =
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (lowerUnipotent3 (k * (h ^ 2 * m)))) *
        upperRightHom 1 := by
  obtain ⟨γ, hγ⟩ := exists_sl_of_det_eq_one
    (1 - (k * (h ^ 2 * m) : ℤ) - (k * (h ^ 2 * m) : ℤ) * (i * k * h * m))
    ((1 + (i * k * h * m : ℤ)) ^ 2) (-(k * (h ^ 2 * m) : ℤ) ^ 2)
    (1 + (k * (h ^ 2 * m) : ℤ) + (k * (h ^ 2 * m) : ℤ) * (i * k * h * m)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨-(k ^ 2 * h * m : ℤ), by simp; ring⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_gl_real_apply, hγ,
      lower_unipotent_matrix2, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma exists_gamma0_conjugating_shear (h m i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ * upperRightHom ((i : ℝ) / h) =
      upperRightHom ((i : ℝ) / h) * mapGL ℝ (lowerUnipotent3 (h ^ 3 * m)) := by
  obtain ⟨γ, hγ⟩ := exists_sl_of_det_eq_one (1 + (i * h ^ 2 * m : ℤ)) (-(i ^ 2 * h * m : ℤ))
    (h ^ 3 * m : ℤ) (1 - (i * h ^ 2 * m : ℤ)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨1, by simp⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, map_gl_real_apply, hγ,
      lower_unipotent_matrix2, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

private lemma slash_sl_eq_slash_map_gl (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    F ∣[(2 : ℤ)] γ = F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  rfl

private lemma slash_upper_right_apply (F : ℍ → ℂ) (s : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom s) τ = F (s +ᵥ τ) := by
  have : Matrix.GeneralLinearGroup.upperRightHom s • τ = s +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [ModularForm.slash_apply, this]
  simp [σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma is_cusp_rational_translate_sl_infty (N : ℕ) [NeZero N] (r : ℚ) (γ : SL(2, ℤ)) :
    IsCusp ((upperRightHom (r : ℝ) * mapGL ℝ γ) • OnePoint.infty)
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  refine ⟨(upperRightHom r * mapGL ℚ γ) • OnePoint.infty, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty, map_mul]
  congr 2
  · refine Units.ext ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_mapGL]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma translated_shear_periodic_holomorphic_bdd {h m : ℕ} (hh : h ≠ 0) (hm : m ≠ 0)
    (f : CuspForm (Gamma0 (h ^ 3 * m)) 2) (k i : ℕ) :
    IsPeriodicHolomorphicBounded ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (lowerUnipotent3 (k * (h ^ 2 * m))))) := by
  have : NeZero (h ^ 3 * m) := ⟨by positivity⟩
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_,
    (ModularFormClass.holo f).slash 2 _, ?_⟩
  · obtain ⟨γ, hγ, hconj⟩ := exists_gamma0_conjugating_translation h m k i hh
    refine (slash_upper_right_apply _ 1 τ).symm.trans ?_
    rw [← SlashAction.slash_mul, slash_eq_of_gamma0_intertwining f _ _ γ hγ hconj]
  · have hc := is_cusp_rational_translate_sl_infty (h ^ 3 * m) ((i : ℚ) / h) (lowerUnipotent3 (k * (h ^ 2 * m)))
    push_cast at hc
    exact ((CuspFormClass.zero_at_cusps f hc) _ rfl).isBoundedAtImInfty

private lemma q_param_pow_rational_translate {h : ℕ} [NeZero h] (j : ZMod h) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j) := by
  have hj : ((n : ZMod h) * j) = (((n * j.val : ℕ) : ℤ) : ZMod h) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [hj, ZMod.stdAddChar_coe, Function.Periodic.qParam, Function.Periodic.qParam,
    UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma residue_series_eq_character_average {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : hasIntegralQCoefficients f a) (x : ZMod h) :
    residueClassSeries a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / h)) := by
  funext τ
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  refine (has_sum_residue_class_series hf x τ).unique ?_
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, slash_upper_right_apply]
  have H : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)))
      (ZMod.stdAddChar (-(x * j)) * f ((j.val : ℝ) / h +ᵥ τ)) := by
    intro j
    refine HasSum.mul_left _ ?_
    convert (cusp_form_periodic_holomorphic_bdd f).has_sum_q_expansion ((j.val : ℝ) / h +ᵥ τ) using 1
    funext n
    rw [hf n, q_param_pow_rational_translate, mul_assoc]
  convert (hasSum_sum fun j _ ↦ H j).mul_left (h : ℂ)⁻¹ using 1
  funext n
  have key : ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)) =
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n *
        ∑ j : ZMod h, ZMod.stdAddChar (j * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j * ((n : ZMod h) - x) = -(x * j) + (n : ZMod h) * j by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [key, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma cube_mul_div_self {h : ℕ} (m : ℕ) (hh : h ≠ 0) : h ^ 3 * m / h = h ^ 2 * m := by
  rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]

private lemma residue_shear_periodic_holomorphic_bdd {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : hasIntegralQCoefficients f a) (x : ZMod h) (k : ℕ) :
    IsPeriodicHolomorphicBounded (residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ k)) := by
  obtain ⟨m, rfl⟩ := hh
  have hHNeZero19 : h ≠ 0 := NeZero.ne h
  have hm : m ≠ 0 := by rintro rfl; simp at hM
  rw [cube_mul_div_self m hHNeZero19, lower_unipotent_pow2, residue_series_eq_character_average hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  refine IsPeriodicHolomorphicBounded.const_smul2 _ (IsPeriodicHolomorphicBounded.finset_sum5 _ fun j _ ↦ ?_)
  rw [ModularForm.SL_smul_slash, slash_sl_eq_slash_map_gl, ← SlashAction.slash_mul]
  exact IsPeriodicHolomorphicBounded.const_smul2 _ (translated_shear_periodic_holomorphic_bdd hHNeZero19 hm f k j.val)

private lemma residue_series_shear_pow_invariant {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : hasIntegralQCoefficients f a) (x : ZMod h) :
    residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ h) = residueClassSeries a h x := by
  obtain ⟨m, rfl⟩ := hh
  have hHNeZero19 : h ≠ 0 := NeZero.ne h
  rw [cube_mul_div_self m hHNeZero19, lower_unipotent_pow2, residue_series_eq_character_average hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ModularForm.SL_smul_slash, slash_sl_eq_slash_map_gl, ← SlashAction.slash_mul]
  obtain ⟨γ, hγ, hconj⟩ := exists_gamma0_conjugating_shear h m j.val hHNeZero19
  rw [show h * (h ^ 2 * m) = h ^ 3 * m by ring, slash_eq_of_gamma0_intertwining f _ _ γ hγ hconj]

private lemma coeff_mul_eq_zero_of_sq_dvd_level (hPrimeExclusion : PrimeExclusionOfHeckeRecurrence) (hsq : PrimeSquareExclusionOfNonzeroUp)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M p : ℕ} (hE : satisfiesWeierstrassRecurrence W a)
    (hL : IsMinimalCuspLevel a M) (hp : p.Prime) (hp2 : p ^ 2 ∣ M) (n : ℕ) : a (p * n) = 0 := by
  obtain ⟨-, -, hERest2⟩ := hE
  by_cases hΔ : (p : ℤ) ∣ W.Δ
  · have hrel : ∀ n, a (p * n) = primeTrace W p * a n := fun n ↦ by
      rw [hERest2 p n hp]; simp [goodReductionIndicator, hΔ]
    by_cases he : primeTrace W p = 0
    · rw [hrel, he, zero_mul]
    · exact absurd hp2 (hsq a M p (primeTrace W p) hp hL he hrel)
  · have hrel : ∀ n, a (p * n) = primeTrace W p * a n -
        if p ∣ n then (p : ℤ) * a (n / p) else 0 := fun n ↦ by
      rw [hERest2 p n hp]; simp [goodReductionIndicator, hΔ]
    exact absurd (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      (hPrimeExclusion a M p (primeTrace W p) hp hL hrel)

private lemma hecke_recurrence_at_minimal_level (hPrimeExclusion : PrimeExclusionOfHeckeRecurrence) (hdvd : PrimeDividesLevelOfRecurrence)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M : ℕ} (hE : satisfiesWeierstrassRecurrence W a)
    (hL : IsMinimalCuspLevel a M) (l : ℕ) (hl : l.Prime) (n : ℕ) :
    a (l * n) = primeTrace W l * a n - if l ∣ n ∧ ¬ l ∣ M then (l : ℤ) * a (n / l) else 0 := by
  obtain ⟨-, hLSpec, hERest2⟩ := hE
  obtain ⟨f, hf⟩ := hL.2.1
  by_cases hΔ : (l : ℤ) ∣ W.Δ
  · have hlDvd3 : l ∣ M := hdvd M l f a (primeTrace W l) hl hf (by rw [hLSpec]; exact one_ne_zero)
      fun n ↦ by rw [hERest2 l n hl]; simp [goodReductionIndicator, hΔ]
    rw [hERest2 l n hl]; simp [goodReductionIndicator, hΔ, hlDvd3]
  · have hlDvd3 : ¬ l ∣ M := hPrimeExclusion a M l (primeTrace W l) hl hL
      fun n ↦ by rw [hERest2 l n hl]; simp [goodReductionIndicator, hΔ]
    rw [hERest2 l n hl]; simp [goodReductionIndicator, hΔ, hlDvd3]

private lemma coeff_eq_of_recurrence_away_from_prime {p M : ℕ} (hp : p.Prime) (e : ℕ → ℤ) {b d : ℕ → ℂ}
    (hB0Zero : b 0 = 0) (hD0Zero : d 0 = 0) (hBMulPZero : ∀ n, b (p * n) = 0) (hDMulPZero : ∀ n, d (p * n) = 0)
    (hb : ∀ l, l.Prime → l ≠ p → ∀ n,
      b (l * n) = e l * b n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * b (n / l) else 0)
    (hd : ∀ l, l.Prime → l ≠ p → ∀ n,
      d (l * n) = e l * d n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * d (n / l) else 0)
    (h1 : b 1 = d 1) : b = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [hB0Zero, hD0Zero]
      · exact h1
    · by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        rw [hBMulPZero, hDMulPZero]
      · obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        have hLNeP : l ≠ p := by rintro rfl; exact hpn hln
        obtain ⟨m, rfl⟩ := hln
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have hml : m < l * m := by have := hl.two_le; nlinarith
        rw [hb l hl hLNeP m, hd l hl hLNeP m, ih m hml]
        split_ifs
        · rw [ih (m / l) (lt_of_le_of_lt (Nat.div_le_self _ _) hml)]
        · rfl

private noncomputable def shearEigencomponent (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x y : ZMod h) : ℍ → ℂ :=
  ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(y * k))) •
    residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ k.val)

private lemma sum_shear_eigencomponents (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x : ZMod h) :
    ∑ y : ZMod h, shearEigencomponent a M h x y = residueClassSeries a h x := by
  have hc (k : ZMod h) := AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar h)
  simp only [shearEigencomponent, mul_neg, neg_eq_zero, ZMod.card] at hc ⊢
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hc]
  rw [Finset.sum_eq_single (0 : ZMod h) (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne h)]

private lemma residue_shear_pow_eq_pow_mod {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : hasIntegralQCoefficients f a) (x : ZMod h) (j : ℕ) :
    residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ j) =
      residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ (j % h)) := by
  conv_lhs => rw [← Nat.div_add_mod j h, pow_add, pow_mul, SlashAction.slash_mul]
  congr 1
  induction j / h with
  | zero => simp
  | succ n ih => rw [pow_succ, SlashAction.slash_mul, ih, residue_series_shear_pow_invariant hM hh hf]

private lemma slash_shear_eigencomponent {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : hasIntegralQCoefficients f a) (x y : ZMod h) :
    shearEigencomponent a M h x y ∣[(2 : ℤ)] lowerUnipotent3 (M / h) =
      ZMod.stdAddChar y • shearEigencomponent a M h x y := by
  have hSlashShift (k : ZMod h) : (residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ k.val)) ∣[(2 : ℤ)]
      lowerUnipotent3 (M / h) = residueClassSeries a h x ∣[(2 : ℤ)] (lowerUnipotent3 (M / h) ^ (k + 1).val) := by
    rw [← SlashAction.slash_mul, ← pow_succ, residue_shear_pow_eq_pow_mod hM hh hf x (k.val + 1),
      ← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [shearEigencomponent, SlashAction.sum_slash, ModularForm.SL_smul_slash, hSlashShift, Finset.smul_sum,
    smul_smul]
  conv_lhs => rw [← (Equiv.subRight (1 : ZMod h)).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [show -(y * (j - 1)) = y + -(y * j) by ring, AddChar.map_add_eq_mul, mul_left_comm]

private lemma is_unit_nat_cast_zmod_prime_pow {p α n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ α)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.Coprime.pow_right α (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hn)))

private lemma not_is_unit_prime_pow_of_dvd {p α n : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hn : p ∣ n) :
    ¬ IsUnit (n : ZMod (p ^ α)) := fun hu ↦ by
  have hc : Nat.Coprime n p :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_pow_self p (by omega))
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hn dvd_rfl))

private lemma residue_series_zero_of_nonunit {a : ℕ → ℤ} {p α : ℕ} (hp : p.Prime)
    (ha : ∀ n, a (p * n) = 0) {x : ZMod (p ^ α)} (hx : ¬ IsUnit x) :
    residueClassSeries a (p ^ α) x = 0 := by
  funext τ
  simp only [residueClassSeries, Pi.zero_apply]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : p ∣ n := not_not.mp fun hpn ↦ hx (hn ▸ is_unit_nat_cast_zmod_prime_pow hp hpn)
    simp [ha m]
  · rfl

private lemma sum_residue_class_series {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : hasIntegralQCoefficients f a) : ∑ x : ZMod h, residueClassSeries a h x = (f : ℍ → ℂ) := by
  funext τ
  rw [Finset.sum_apply]
  refine (hasSum_sum fun x _ ↦ has_sum_residue_class_series hf x τ).unique ?_
  have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
  convert (cusp_form_periodic_holomorphic_bdd f).has_sum_q_expansion τ using 2 with n
  rw [← Finset.sum_mul, Finset.sum_ite_eq, hc]
  simp

private lemma slash_pow_of_eigenvalue {F : ℍ → ℂ} {γ : SL(2, ℤ)} {z : ℂ}
    (h : F ∣[(2 : ℤ)] γ = z • F) (n : ℕ) : F ∣[(2 : ℤ)] (γ ^ n) = z ^ n • F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SlashAction.slash_mul, ih, ModularForm.SL_smul_slash, h, smul_smul, pow_succ]

theorem primitive_shear_eigenvalue_reduction : PrimitiveShearEigenvalueReduction := by
  intro hSupport27 hLocalCoeff hPrimeExclusion hsq hdvd hPrimeAux14 hDvdM W a M p α _ _ hE hL hp hα hh
  have hpq : p ∣ p ^ α := dvd_pow_self p (by omega)
  have hPowDvd : p ^ α ∣ M := dvd_trans (dvd_pow_self _ three_ne_zero) hh
  have hPDvd : p ∣ M := dvd_trans hpq hPowDvd
  have hM : 1 ≤ M := hL.1
  obtain ⟨f, hf⟩ := hL.2.1
  have hap : ∀ n, a (p * n) = 0 := coeff_mul_eq_zero_of_sq_dvd_level hPrimeExclusion hsq hE hL hp
    (dvd_trans (pow_dvd_pow_of_dvd hpq 2) (dvd_trans (pow_dvd_pow _ (by norm_num)) hh))
  have hR := residue_shear_periodic_holomorphic_bdd hM hh hf
  have hSeriesProp (x : ZMod (p ^ α)) : IsPeriodicHolomorphicBounded (residueClassSeries a (p ^ α) x) := by simpa using hR x 0
  have hS (x y : ZMod (p ^ α)) : IsPeriodicHolomorphicBounded (shearEigencomponent a M (p ^ α) x y) :=
    IsPeriodicHolomorphicBounded.finset_sum5 _ fun k _ ↦ (hR x k.val).const_smul2 _
  obtain ⟨hsupp, -⟩ := hSupport27 a M (p ^ α) hM hh ⟨f, hf⟩
  have hCoeffOffZero (x y : ZMod (p ^ α)) (n : ℕ) (hn : (n : ZMod (p ^ α)) ≠ x) :
      (qExpansion 1 (shearEigencomponent a M (p ^ α) x y)).coeff n = 0 := by
    rw [shearEigencomponent, IsPeriodicHolomorphicBounded.q_expansion_coeff_sum_smul _ _ fun k _ ↦ hR x k.val]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hsupp x k.val n hn, mul_zero]
  have hT (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (shearFourierProjection a M (p ^ α) t)).coeff n =
      ∑ x : (ZMod (p ^ α))ˣ, (qExpansion 1 (shearEigencomponent a M (p ^ α) x
        (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)))).coeff n := by
    have := IsPeriodicHolomorphicBounded.q_expansion_coeff_sum_smul Finset.univ (fun _ ↦ (1 : ℂ)) (F := fun x : (ZMod (p ^ α))ˣ ↦
      shearEigencomponent a M (p ^ α) x (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))) (fun x _ ↦ hS _ _) n
    simp only [one_smul, one_mul] at this
    rw [← this]
    simp only [shearFourierProjection, shearEigencomponent, mul_assoc]
  have hCoeffNonunitZero (t : ZMod (p ^ α)) (n : ℕ) (hn : ¬ IsUnit (n : ZMod (p ^ α))) :
      (qExpansion 1 (shearFourierProjection a M (p ^ α) t)).coeff n = 0 := by
    rw [hT]
    exact Finset.sum_eq_zero fun x _ ↦ hCoeffOffZero _ _ n fun h ↦ hn (h ▸ x.isUnit)
  have hmul (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (shearFourierProjection a M (p ^ α) t)).coeff n =
      (qExpansion 1 (shearFourierProjection a M (p ^ α) t)).coeff 1 * a n := by
    refine congrFun (coeff_eq_of_recurrence_away_from_prime (M := M) hp (fun l ↦ primeTrace W l)
      (b := fun n ↦ (qExpansion 1 (shearFourierProjection a M (p ^ α) t)).coeff n)
      (d := fun n ↦ (qExpansion 1 (shearFourierProjection a M (p ^ α) t)).coeff 1 * a n)
      (hCoeffNonunitZero t 0 (not_is_unit_prime_pow_of_dvd hp hα (dvd_zero p))) (by simp [hE.1])
      (fun n ↦ hCoeffNonunitZero t _ (not_is_unit_prime_pow_of_dvd hp hα (dvd_mul_right p n))) (fun n ↦ by simp [hap n])
      (fun l hl hLNeP n ↦ hLocalCoeff a M (p ^ α) l (primeTrace W l) t hM hh ⟨f, hf⟩ hl
        (fun hd ↦ hLNeP ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)))
        (hecke_recurrence_at_minimal_level hPrimeExclusion hdvd hE hL l hl) n)
      (fun l hl _ n ↦ ?_) (by simp [hE.2.1])) n
    rw [hecke_recurrence_at_minimal_level hPrimeExclusion hdvd hE hL l hl n]
    split_ifs <;> push_cast <;> ring
  set c : ZMod (p ^ α) → ℂ := fun t ↦ (qExpansion 1 (shearFourierProjection a M (p ^ α) t)).coeff 1
  have hTwistEq (x : (ZMod (p ^ α))ˣ) (y : ZMod (p ^ α)) :
      shearEigencomponent a M (p ^ α) x y = c (y * x) • residueClassSeries a (p ^ α) x := by
    refine IsPeriodicHolomorphicBounded.ext (hS _ _) ((hSeriesProp _).const_smul2 _) fun n ↦ ?_
    rw [IsPeriodicHolomorphicBounded.q_expansion_coeff_eq_of_has_sum ((hSeriesProp _).const_smul2 (c (y * x)))
      (c := fun n ↦ c (y * x) * ((if (n : ZMod (p ^ α)) = x then (a n : ℂ) else 0))) (fun τ ↦ by
        simpa [mul_assoc] using (has_sum_residue_class_series hf (x : ZMod (p ^ α)) τ).mul_left (c (y * x)))]
    by_cases hn : (n : ZMod (p ^ α)) = x
    · have := hT (y * x) n
      rw [Finset.sum_eq_single x
        (fun z _ hzx ↦ hCoeffOffZero _ _ n fun h ↦ hzx (Units.ext (h.symm.trans hn))) (by simp),
        Units.mul_inv_cancel_right] at this
      rw [← this, hmul, ite_eq_left_of_eq_true _ _ (eq_true hn)]
    · rw [hCoeffOffZero _ _ n hn, ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]
  have hCoeffNe (x : (ZMod (p ^ α))ˣ) (t : ZMod (p ^ α)) (ht : c t ≠ 0) :
      residueClassSeries a (p ^ α) x ∣[(2 : ℤ)] lowerUnipotent3 (M / p ^ α) =
        ZMod.stdAddChar (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)) • residueClassSeries a (p ^ α) x := by
    have h1 := slash_shear_eigencomponent hM hh hf (x : ZMod (p ^ α)) (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))
    rw [hTwistEq x, Units.inv_mul_cancel_right, ModularForm.SL_smul_slash, smul_comm] at h1
    exact smul_right_injective _ ht h1
  have hR1 : residueClassSeries a (p ^ α) 1 ≠ 0 := fun h0 ↦ by
    have e1 := IsPeriodicHolomorphicBounded.q_expansion_coeff_eq_of_has_sum (hSeriesProp 1) (fun τ ↦ has_sum_residue_class_series hf 1 τ) 1
    rw [IsPeriodicHolomorphicBounded.q_expansion_coeff_eq_of_has_sum (hSeriesProp 1) (c := fun _ ↦ 0) (fun τ ↦ by simp [h0, hasSum_zero]) 1] at e1
    simp [hE.2.1] at e1
  have hsum : ∑ y, c y = 1 := by
    have h1 := sum_shear_eigencomponents a M (p ^ α) 1
    simp only [fun y ↦ (by simpa using hTwistEq 1 y : shearEigencomponent a M (p ^ α) 1 y =
      c y • residueClassSeries a (p    ^ α) 1), ← Finset.sum_smul] at h1
    have h3 : ((∑ y, c y) - 1) • residueClassSeries a (p ^ α) 1 = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hR1)
  obtain ⟨t0, -, hTZeroNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  by_cases hu : IsUnit t0
  · exact ⟨hu.unit, by simpa using hCoeffNe 1 t0 hTZeroNe⟩
  exfalso
  obtain ⟨w, hw⟩ : p ∣ t0.val := not_not.mp fun hpn ↦
    hu (ZMod.natCast_zmod_val t0 ▸ is_unit_nat_cast_zmod_prime_pow hp hpn)
  have hz : ((p ^ α / p : ℕ) : ZMod (p ^ α)) * t0 = 0 := by
    rw [← ZMod.natCast_zmod_val t0, hw, ← Nat.cast_mul, ← mul_assoc,
      Nat.div_mul_cancel hpq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hfix (x : ZMod (p ^ α)) :
      residueClassSeries a (p ^ α) x ∣[(2 : ℤ)] (lowerUnipotent3 (M / p ^ α) ^ (p ^ α / p)) =
        residueClassSeries a (p ^ α) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [slash_pow_of_eigenvalue (hCoeffNe u t0 hTZeroNe), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ← mul_assoc, hz, zero_mul, AddChar.map_zero_eq_one, one_smul]
    · simp [residue_series_zero_of_nonunit hp hap hx]
  have hShearPow : lowerUnipotent3 (M / p ^ α) ^ (p ^ α / p) = lowerUnipotent3 (M / p) := by
    rw [lower_unipotent_pow2]
    congr 1
    obtain ⟨m, hm⟩ := hPowDvd
    obtain ⟨r, hr⟩ := hpq
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne _)), hr,
      Nat.mul_div_cancel_left _ hp.pos, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, mul_comm]
  have hfv : (f : ℍ → ℂ) ∣[(2 : ℤ)] lowerUnipotent3 (M / p) = f := by
    rw [← sum_residue_class_series (h := p ^ α) hf, ← hShearPow, SlashAction.sum_slash]
    exact Finset.sum_congr rfl fun x _ ↦ hfix x
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [SlashAction.slash_mul, hx, hy]
      one_mem' := SlashAction.slash_one _ _
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        conv_lhs => rw [← hx]
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hle : Gamma0 (M / p) ≤ S := by
    rw [← hDvdM (M / p) p hp, Nat.mul_div_cancel' hPDvd]
    refine sup_le (fun γ hγ ↦ ?_) (Subgroup.zpowers_le.mpr hfv)
    change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  exact hL.2.2 p hp hPDvd (hPrimeAux14 M (M / p) f a hM (Nat.div_pos (Nat.le_of_dvd hM hPDvd) hp.pos) hf
    fun γ hγ ↦ hle hγ)

end ArithmeticResults
