/- Reading edition
Combines translated q-expansions, valuations of roots of unity and Galois compatibility of
Fricke values to express inertia matrices as signed conjugates of upper unipotent
matrices.
-/

module
public import P.Consequences.F.FrickeApproximationAltExpansionPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3
public import P.Consequences.R.RamificationSumOverPrimesAbovePart3
import P.Consequences.J.JFunctionMatchesCurveInvariantPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma std_add_char_one_is_primitive_root2 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hCharPow : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [hCharPow, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hCharPow, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma add_val_root_of_unity_eq_zero {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have hOmegaNe5 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hOmegaNe5)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma root_of_unity_eq_one_of_pos_val_sub {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra hNonzero
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hNonzero)
  have hValNonneg : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have hValLe : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg hValNonneg j
    exact le_add_of_nonneg_left this
  have hSumEq : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν hValLe
  rw [hSumEq, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma q_param_translate_pow (p : ℕ) [NeZero p] (m : ℕ) (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T ^ (m : ℤ) • τ : ℍ) : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ m * Function.Periodic.qParam p τ := by
  rw [ModularGroup.coe_T_zpow_smul_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Function.Periodic.qParam,
    Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma q_expansion_translate_pow {p : ℕ} [NeZero p] {f f' : ℍ → ℂ} {β γ : ℕ → ℂ} (m : ℕ)
    (hf : HasShiftedQExpansion p p f β) (hf' : HasShiftedQExpansion p p f' γ)
    (he : ∀ τ, f' τ = f (ModularGroup.T ^ (m : ℤ) • τ)) :
    HasShiftedQExpansion p p f' (fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (m * n)) := by
  refine ⟨hf'.1, fun τ => ?_⟩
  have h := hf.2 (ModularGroup.T ^ (m : ℤ) • τ)
  rw [q_param_translate_pow, ← he] at h
  have hp1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  convert h using 1
  · funext n
    beta_reduce
    rw [mul_pow, pow_mul]
    ring
  · rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hp1, one_pow, one_mul]

private lemma map_sl2_mul_mod_prime {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma map_point_x_rep_eq_aut {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma aut_algebraic_fricke_value {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : RepresentsTorsionAction e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (algebraicFrickeValue2 e k a) = algebraicFrickeValue2 e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, map_point_x_rep_eq_aut]
  fin_cases k <;>
    simp [algebraicFrickeValue2, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

private lemma j_tau_eq_embedded_j_inv (hIndexJ : latticeJEqJ) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : CompatibleTorsionBasis F L W p ι ζ) :
    modularJ P.τ = ι (algebraMap F L (jInv2 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hDeltaNe : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [jFunction_eq_jInvariant_of_ratio hIndexJ _ hDeltaNe Λ hΛ P.τ hτ]
  simp [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma add_val_prime_eq_zero_of_unramified_six_p {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) {p : ℕ} (hp : p ≠ 0)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have hVal6p : v.valuation F (6 * p : F) = 1 := by
    have hNonzero : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold projectiveVanishingOrder at hOrdZero3
    rw [← WithZero.exp_log hNonzero, neg_eq_zero.1 hOrdZero3, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have hSixVal : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have hPVal : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt hSixVal
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, hVal6p] at this
    exact lt_irrefl _ this
  have hPOrderF : projectiveVanishingOrder v (p : F) = 0 := by
    unfold projectiveVanishingOrder
    rw [hPVal, WithZero.log_one, neg_zero]
  have hPOrderL : projectiveVanishingOrder w (p : L) = 0 := by
    have := vanishing_order_algebraMap_eq_mul_ramification hwv (p : F)
    rwa [map_natCast, hPOrderF, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, hPOrderL, Int.cast_zero, WithTop.coe_zero] at this


theorem inertia_action_signed_unipotent
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeAux : frickeGaloisAction) (hFrickeRel : frickeRelations)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hRigidity5 : matrixAgreementRigidity) (hJSurj : jSurjectiveOrbits)
    (hJRamification : jRamificationOrder) (hIndexJ : latticeJEqJ) (hPuiseux : puiseuxRootBound) (hQExpPoly : QExpansionPolynomialInJ)
    (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hTwoVarQExp : TwoVariableQExpansionPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) (hWitness : 0 < -projectiveVanishingOrder v (jInv2 W) ∧ -projectiveVanishingOrder v (jInv2 W) < p)
    (σ : L ≃ₐ[F] L) (hσ : IsInertiaAt2 w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : RepresentsTorsionAction P.e σ M) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ' : ∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (hValInvariant : ∀ z, ν (σ' z) = ν z) (κ : cyclotomicIntegers p →+* L) (hκ : ∀ z, ι (κ z) = z) :
    ∃ Λ : ℝ, ∀ (q : F) (x : Ω) (g : SL(2, ℤ)), projectiveVanishingOrder v q = -projectiveVanishingOrder v (jInv2 W) →
      x ^ p = algebraMap L Ω (algebraMap F L q) → FrickeValuationApprox P.e ν κ x g Λ →
      ∃ ε r : ZMod p, (ε = 1 ∨ ε = -1) ∧
        σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) ^
          (-r).val * x ∧
        M = ε • ((g.1.map ((↑) : ℤ → ZMod p))⁻¹ * !![1, r; 0, 1] * g.1.map ((↑) : ℤ → ZMod p)) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨stdChar, hg0⟩ : ∃ stdChar : cyclotomicIntegers p,
      stdChar = ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ := ⟨_, rfl⟩
  obtain ⟨zeta, hZetaEq⟩ : ∃ z : L, z = κ stdChar := ⟨_, rfl⟩
  have hZetaPrimitive : IsPrimitiveRoot zeta p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι)
      (by rw [hZetaEq, hκ, hg0]; exact std_add_char_one_is_primitive_root2 p) ι.injective
  have hω : IsPrimitiveRoot (algebraMap L Ω zeta) p :=
    hZetaPrimitive.map_of_injective (algebraMap L Ω).injective
  have hOmegaNe5 : algebraMap L Ω zeta ≠ 0 := hω.ne_zero hpP.ne_zero
  have hNuP : ν (p : Ω) = 0 := add_val_prime_eq_zero_of_unramified_six_p hwv hpP.ne_zero hOrdZero3 ν hν
  have hSigmaZeta : σ zeta = zeta := by
    have hle : w.valuation L zeta ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : w.valuation L zeta ^ p = 1 := by rw [← map_pow, hZetaPrimitive.pow_eq_one, map_one]
      exact (one_lt_pow₀ h hpP.ne_zero).ne' h2
    by_contra hNonzero
    have hSubNeZero : σ zeta - zeta ≠ 0 := sub_ne_zero.2 hNonzero
    have hpos : 0 < ν (algebraMap L Ω (σ zeta - zeta)) := by
      have hValNeZero : w.valuation L (σ zeta - zeta) ≠ 0 := (Valuation.ne_zero_iff _).2 hSubNeZero
      have hl : WithZero.log (w.valuation L (σ zeta - zeta)) < 0 := by
        rw [WithZero.log_lt_iff_lt_exp hValNeZero, WithZero.exp_zero]
        exact hσ zeta hle
      have ho : (0 : ℝ) < (projectiveVanishingOrder w (σ zeta - zeta) : ℝ) := by
        unfold projectiveVanishingOrder
        exact_mod_cast (by omega : (0 : ℤ) < -WithZero.log (w.valuation L (σ zeta - zeta)))
      rw [hν _ hSubNeZero]
      exact WithTop.coe_pos.2 ho
    have hSigmaZetaPow : (σ zeta) ^ p = 1 := by rw [← map_pow, hZetaPrimitive.pow_eq_one, map_one]
    have hη : algebraMap L Ω (σ zeta) * (algebraMap L Ω zeta)⁻¹ = 1 := by
      refine root_of_unity_eq_one_of_pos_val_sub ν hNuP ?_ ?_
      · rw [mul_pow, ← map_pow, hSigmaZetaPow, map_one, inv_pow, hω.pow_eq_one, inv_one, mul_one]
      · have e : algebraMap L Ω (σ zeta) * (algebraMap L Ω zeta)⁻¹ - 1 =
            algebraMap L Ω (σ zeta - zeta) * (algebraMap L Ω zeta)⁻¹ := by
          rw [map_sub, sub_mul, mul_inv_cancel₀ hOmegaNe5]
        rw [e, AddValuation.map_mul, AddValuation.map_inv,
          add_val_root_of_unity_eq_zero ν hp0 hω.pow_eq_one, neg_zero, add_zero]
        exact hpos
    rw [mul_inv_eq_one₀ hOmegaNe5] at hη
    exact hNonzero ((algebraMap L Ω).injective hη)
  have hSigmaFix : ∀ z, σ (κ z) = κ z := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [hZetaEq, hg0] at hSigmaZeta
      exact hSigmaZeta
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : cyclotomicIntegers p) = 0 := rfl
      rw [h, map_zero, map_zero]
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : cyclotomicIntegers p) = 1 := rfl
      rw [h, map_one, map_one]
    | add y y' hy hy' ih ih' =>
      have h : (⟨y + y', Subring.add_mem _ hy hy'⟩ : cyclotomicIntegers p) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
      rw [h, map_add, map_add, ih, ih']
    | neg y hy ih =>
      have h : (⟨-y, Subring.neg_mem _ hy⟩ : cyclotomicIntegers p) = -⟨y, hy⟩ := rfl
      rw [h, map_neg, map_neg, ih]
    | mul y y' hy hy' ih ih' =>
      have h : (⟨y * y', Subring.mul_mem _ hy hy'⟩ : cyclotomicIntegers p) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
      rw [h, map_mul, map_mul, ih, ih']
  have hJNeZero : jInv2 W ≠ 0 := by
    intro h
    have h1 := hWitness.1
    rw [h] at h1
    simp [projectiveVanishingOrder] at h1
  have hJNe1728_3 : jInv2 W ≠ 1728 := by
    intro h
    have h1 := hWitness.1
    rw [h] at h1
    have hle : v.valuation F (1728 : F) ≤ 1 := by
      exact_mod_cast v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F)
    have hNonzero : v.valuation F (1728 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)
    have hl : WithZero.log (v.valuation F (1728 : F)) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp hNonzero, WithZero.exp_zero]
    unfold projectiveVanishingOrder at h1
    omega
  have hTauSpec := j_tau_eq_embedded_j_inv hIndexJ hΔ P
  have hj0 : modularJ P.τ ≠ 0 := by
    rw [hTauSpec]
    intro h
    exact hJNeZero ((map_eq_zero _).1 ((map_eq_zero _).1 h))
  have hJTauNe1728 : modularJ P.τ ≠ 1728 := by
    rw [hTauSpec]
    intro h
    apply hJNe1728_3
    apply (ι.comp (algebraMap F L)).injective
    simp only [RingHom.comp_apply, map_ofNat]
    exact h
  have hL := hIndexJ P.τ
  have hD0 : latticeDiscriminant P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, latticeJ, h, div_zero]
  have hE4TauNeZero : latticeC4 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, latticeJ, h]
    simp
  have hE6TauNeZero : latticeC6 P.τ ≠ 0 := by
    intro h
    apply hJTauNe1728
    have e : latticeDiscriminant P.τ = latticeC4 P.τ ^ 3 / 1728 := by
      rw [latticeDiscriminant, h]
      ring
    rw [← hL, latticeJ, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 hE4TauNeZero)]
  have hX : ∀ b b', frickeFunction 0 p b P.τ = frickeFunction 0 p b' P.τ →
      torsionWeierstrassP p b P.τ = torsionWeierstrassP p b' P.τ := by
    intro b b' h
    simp only [frickeFunction] at h
    have hc : latticeC4 P.τ * latticeC6 P.τ / latticeDiscriminant P.τ ≠ 0 :=
      div_ne_zero (mul_ne_zero hE4TauNeZero hE6TauNeZero) hD0
    refine mul_left_cancel₀ hc ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact h
  have hScaleNeZero : (frickeScale 0 p : L) ≠ 0 := Nat.cast_ne_zero.2 (by unfold frickeScale; positivity)
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ZMod p) → L,
      V = fun b => (frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun b : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => projectiveVanishingOrder w (V b.1 - V b.2))).bddAbove
  have hDiffOrderLe : ∀ b b', projectiveVanishingOrder w (V b - V b') ≤ B := fun b b' => hB ⟨(b, b'), rfl⟩
  refine ⟨(B : ℝ) + ((relativeRamificationIndex (F := F) w * (-projectiveVanishingOrder v (jInv2 W)) : ℤ) : ℝ) + 1, ?_⟩
  intro q x g hq hxp hm
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    have h1 := hWitness.1
    rw [← hq] at h1
    simp [projectiveVanishingOrder] at h1
  have hqNeZero : algebraMap F L q ≠ 0 := (map_ne_zero _).2 hQNeZero
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hxp
    exact hqNeZero ((algebraMap L Ω).injective (by rw [← hxp, map_zero]))
  have hNuPow : ν (x ^ p) = ((projectiveVanishingOrder w (algebraMap F L q) : ℝ) : WithTop ℝ) := by
    rw [hxp, hν _ hqNeZero]
  have hOrderQ : projectiveVanishingOrder w (algebraMap F L q) = relativeRamificationIndex (F := F) w * (-projectiveVanishingOrder v (jInv2 W)) := by
    rw [vanishing_order_algebraMap_eq_mul_ramification hwv, hq]
  have hRatioPow : (σ' x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hxp, hσ', AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 hqNeZero
  obtain ⟨i, hip, hi⟩ := hω.eq_pow_of_pow_eq_one hRatioPow
  have hSigmaX : σ' x = algebraMap L Ω zeta ^ i * x := by rw [hi, div_mul_cancel₀ _ hx0]
  have hValCast : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hip
  have hMulInv : g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
    rw [← map_sl2_mul_mod_prime, mul_inv_cancel]
    simp
  have hInvMul : (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
    rw [← map_sl2_mul_mod_prime, inv_mul_cancel]
    simp
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set gInvMod := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with hIntegrable
  obtain ⟨t', ht'⟩ : ∃ t' : Matrix (Fin 2) (Fin 2) (ZMod p), t' = !![1, -(i : ZMod p); 0, 1] :=
    ⟨_, rfl⟩
  set Ti := (ModularGroup.T ^ (i : ℤ)).1.map ((↑) : ℤ → ZMod p) with hTi
  have hTiMul : Ti * t' = 1 := by
    rw [hTi, ModularGroup.coe_T_zpow, ht']
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hGInj : ∀ b, b ≠ 0 → G *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    rw [← one_mulVec b, ← hInvMul, ← mulVec_mulVec, h, mulVec_zero]
  have hMInj : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.hInjective45
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hMDichotomy : ∀ a, a ≠ 0 →
      M *ᵥ a = gInvMod *ᵥ (t' *ᵥ (G *ᵥ a)) ∨ M *ᵥ a = -(gInvMod *ᵥ (t' *ᵥ (G *ᵥ a))) := by
    intro a ha
    obtain ⟨a', ha'⟩ : ∃ a', a' = gInvMod *ᵥ (t' *ᵥ (G *ᵥ a)) := ⟨_, rfl⟩
    rw [← ha']
    have hGaShift : G *ᵥ a' = t' *ᵥ (G *ᵥ a) := by rw [ha', mulVec_mulVec, hMulInv, one_mulVec]
    have hGa : G *ᵥ a = Ti *ᵥ (G *ᵥ a') := by rw [hGaShift, mulVec_mulVec, hTiMul, one_mulVec]
    have haNeZero : a' ≠ 0 := by
      intro h0
      apply hGInj a ha
      rw [hGa, h0, mulVec_zero, mulVec_zero]
    obtain ⟨β, hBetaBound, hβ⟩ := hFrickeExp 0 p (G *ᵥ a) (hGInj a ha)
    obtain ⟨γ, -, hγ⟩ := hFrickeExp 0 p (G *ᵥ a') (hGInj a' haNeZero)
    have hFrickeTransform2 : ∀ τ, (frickeScale 0 p : ℂ) * frickeFunction 0 p (G *ᵥ a') τ =
        (frickeScale 0 p : ℂ) * frickeFunction 0 p (G *ᵥ a) (ModularGroup.T ^ (i : ℤ) • τ) := by
      intro τ
      have h := hFrickeInv 0 p (ModularGroup.T ^ (i : ℤ)) (G *ᵥ a') τ
      rw [← hTi, ← hGa] at h
      rw [h]
    have hβ' := q_expansion_translate_pow i hβ hγ hFrickeTransform2
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ → cyclotomicIntegers p, β₀ = fun j => ⟨β j, hBetaBound j⟩ := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℕ → cyclotomicIntegers p, β₁ = fun j => β₀ j * stdChar ^ (i * j) :=
      ⟨_, rfl⟩
    have hFourierA : HasShiftedQExpansion p p (fun τ => (frickeScale 0 p : ℂ) * frickeFunction 0 p (G *ᵥ a) τ)
        (fun j => (β₀ j : ℂ)) := by
      rw [hβ₀]
      exact hβ
    have hFourierB : HasShiftedQExpansion p p (fun τ => (frickeScale 0 p : ℂ) * frickeFunction 0 p (G *ᵥ a') τ)
        (fun j => (β₁ j : ℂ)) := by
      have e : (fun j => (β₁ j : ℂ)) =
          fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (i * n) := by
        funext j
        rw [hβ₁, hβ₀, hg0]
        simp
      rw [e]
      exact hβ'
    obtain ⟨D₀, hDZeroBound⟩ := hm 0 a β₀ ha hFourierA
    obtain ⟨D₁, hDOneBound⟩ := hm 0 a' β₁ haNeZero hFourierB
    have hE := hDZeroBound (max D₀ D₁) (le_max_left _ _)
    have hEstShift := hDOneBound (max D₀ D₁) (le_max_right _ _)
    obtain ⟨S, hS⟩ : ∃ S : Ω,
        S = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₀ j)) * x ^ j := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Ω,
        S' = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₁ j)) * x ^ j := ⟨_, rfl⟩
    rw [← hS] at hE
    rw [← hS'] at hEstShift
    have hSigmaS : σ' S = S' := by
      rw [hS, hS', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ', hSigmaFix, hSigmaX]
      simp only [hβ₁, map_mul, map_pow, ← hZetaEq]
      ring
    have hSigmaExpr : σ' (algebraMap L Ω ((frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 a) * x ^ p -
        S) = algebraMap L Ω (V (M *ᵥ a)) * x ^ p - S' := by
      rw [map_sub, hSigmaS, map_mul, map_pow, hσ', hSigmaX, map_mul, map_natCast,
        aut_algebraic_fricke_value hM, mul_pow, ← pow_mul, mul_comm i p, pow_mul,
        hω.pow_eq_one, one_pow, one_mul, hV]
    have e : σ' (algebraMap L Ω ((frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 a) * x ^ p -
        S) - (algebraMap L Ω ((frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 a') * x ^ p - S') =
        algebraMap L Ω (V (M *ᵥ a) - V a') * x ^ p := by
      rw [hSigmaExpr, hV]
      simp only [map_sub]
      ring
    have hValSub := AddValuation.map_sub ν
      (σ' (algebraMap L Ω ((frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 a) * x ^ p - S))
      (algebraMap L Ω ((frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 a') * x ^ p - S')
    rw [hValInvariant, e] at hValSub
    have hdiff := le_trans (le_min hE hEstShift) hValSub
    have hd : V (M *ᵥ a) - V a' = 0 := by
      by_contra hd
      rw [AddValuation.map_mul, hν _ hd, hNuPow, hOrderQ, ← WithTop.coe_add, WithTop.coe_le_coe] at hdiff
      have h2 : ((projectiveVanishingOrder w (V (M *ᵥ a) - V a') : ℤ) : ℝ) ≤ B := by exact_mod_cast hDiffOrderLe (M *ᵥ a) a'
      push_cast at hdiff
      linarith
    have hV0 : algebraicFrickeValue2 P.e 0 (M *ᵥ a) = algebraicFrickeValue2 P.e 0 a' := by
      simp only [hV, sub_eq_zero] at hd
      exact mul_left_cancel₀ hScaleNeZero hd
    have hw := congrArg ι hV0
    rw [map_algebraic_fricke_value hΔ P 0 (hMInj a ha), map_algebraic_fricke_value hΔ P 0 haNeZero] at hw
    by_contra hNonzero
    push Not at hNonzero
    exact (hWpUnits p (M *ᵥ a) a' (hMInj a ha) haNeZero hNonzero.1 hNonzero.2).1 P.τ (hX _ _ hw)
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    Finset.card_le_two.trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := hRigidity5 p {1, -1} M (gInvMod * t' * G) (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    · rcases hMDichotomy a ha with h | h
      · exact ⟨1, by simp, by rw [h, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩
      · exact ⟨-1, by simp, by rw [h, neg_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩)
  have hGInvEq : G⁻¹ = gInvMod := Matrix.inv_eq_left_inv hInvMul
  have hx' : σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ),
      Subring.subset_closure rfl⟩) ^ (-(-(i : ZMod p))).val * x := by
    rw [neg_neg, hValCast, hSigmaX, hZetaEq, hg0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact ⟨1, -(i : ZMod p), Or.inl rfl, hx', by rw [hMU, one_mul, one_smul, hGInvEq, ht']⟩
  · exact ⟨-1, -(i : ZMod p), Or.inr rfl, hx', by
      rw [hMU, neg_one_mul, neg_one_smul, hGInvEq, ht']⟩

end ArithmeticResults
