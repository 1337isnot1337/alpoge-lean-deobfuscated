/- Reading edition
Supplies elementary power inequalities and a quadratic bound for Killing values of integer
matrix images, then combines these estimates with auxiliary hypotheses to assemble
framework and uniform descent statements.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)

theorem add_le_pow_of_le_pows {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem pow_le_pow_mul6 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

open IntermediateField in
theorem kerFixedField {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∃ e : ℕ, ∀ d (x : κ → ℂ), Siegel2.F.BoundedAlgebraicDegree ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ e * d := by
  refine ⟨finrank ℚ ℚ⟮ζ⟯, fun d x ⟨L, fL, hFinrankLe, hL⟩ => ⟨Module.finrank_pos.trans_le hFinrankLe, ?_⟩⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ hFinrankLe))⟩

theorem framework_assembly : LevelThreeDescriptionReduction := by
  intro hInitialCondition t0 all_statements_of_orthogonal_to_both S exists_scheme_bound_of_orthogonality ht lt D
  obtain ⟨c₁, exists_scheme_bound_of_orthogonality⟩ := exists_scheme_bound_of_orthogonality D
  obtain ⟨c₂, lt⟩ := lt D
  obtain ⟨c₃, ht⟩ := ht D
  replace all_statements_of_orthogonal_to_both := (all_statements_of_orthogonal_to_both D).2
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ y k, (S.C D).Support2 k y → finrank ℚ (D.partner y) < r →
      ∃ N, D.KernelTestBounds y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := hInitialCondition.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun y k hk hr => ?_⟩
      have e := (all_statements_of_orthogonal_to_both y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, hFlatY, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := exists_scheme_bound_of_orthogonality y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk hFlatY nm n0 nd
        obtain ⟨N₁, c1, hInductionSpec⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast hInductionSpec).trans
          (pow_le_pow_mul6 (by positivity) (add_le_pow_of_le_pows p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((pow_le_pow_mul6 (by positivity)
          (add_le_pow_of_le_pows p2 (add_le_pow_of_le_pows p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (finrank ℚ (Vec2 D.n ℚ) + 1)
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨e, fl⟩ := kerFixedField (κ := Fin ((S.C D).r 3)) hζ
  refine ⟨(e + 2) ^ b, b, fun d y hy hd => ?_⟩
  obtain ⟨d0, k, hDimensionCondition, hKAddTwo, hLower, hChainDim⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, hDimensionCondition, hKAddTwo, hLower⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.partner y)))
  refine ⟨N, hN.trans ?_, (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((all_statements_of_orthogonal_to_both y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem le_pow_of_le_pow {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem abs_dotProduct_le2 {n : ℕ} (a b : Vec2 n ℤ) {s : ℤ} (h : ∀ i, |a i| ≤ s) : |a ⬝ᵥ b| ≤ s * ∑ i, |b i| := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)))

theorem exists_quadratic_killing_bound (D : Datum2) (t : Vec2 D.n ℤ) : ∃ B : ℕ, ∀ (v : SquareMatrix D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |bounded_generated_field_properties D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (killingMatrix2 D.L ℤ i j))
  refine ⟨T ^ 2 * K, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ abs_dotProduct_le2 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(killingMatrix2 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (abs_dotProduct_le2 w _ a)
  refine (abs_dotProduct_le2 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem uniform_descent_from_aux_bounds : uniformDescentFromAuxiliaryBounds := by
  classical
  intro re hReductionAux lv hLevelCondition m0 pt t1 t2 hPointAux hActionCondition all_statements_of_orthogonal_to_both both_finiteness_of_orthogonality S D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C hReductionAux using fun P => hReductionAux D P c c0
  choose κ hPointAux using fun P P' => hPointAux D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := exists_quadratic_killing_bound D t
  obtain ⟨κ', both_finiteness_of_orthogonality⟩ := both_finiteness_of_orthogonality D
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, C P ≤ A := ⟨PP.sup fun P => ⌈C P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈C P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K + κ', fun y₀ k U₀ X hk₀ hPosOne hDomination hNonzero hAdditionalBound => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have hGammaCondition := (((lv D 3).1 γ).1 hγ).1
  have hk := (hActionCondition D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, hFlatY⟩ := hLevelCondition D D _ U₀ y₀ ((lv D 3).2 γ hGammaCondition) hPosOne.1
  rw [PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at cm hFlatY
  replace hFlatY := hFlatY hPosOne
  have de := PrimeFiltrationFamily.projection_level_map_aut hGammaCondition hAdditionalBound
  have le : U₀.map (castMap2 γ).mulVecLin ≤ D.partner (act2 γ y₀) := (Submodule.map_mono hDomination).trans cm.ge
  have hActionFinrankLe : finrank ℚ (D.partner (act2 γ y₀)) ≤ finrank ℚ (D.partner y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (castMap2 γ).mulVecLin ≠ ⊥ := fun e => hNonzero (le_bot_iff.1 fun a ha => by
    have z : hgZero2 ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (cast_integral_matrix_inv_products γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.KernelTestBounds (act2 γ y₀) N → D.KernelTestBounds y₀ N := fun N h => by
    have := (((all_statements_of_orthogonal_to_both D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply] at this
  generalize U₀.map (castMap2 γ).mulVecLin = U at hFlatY de le ne
  clear cm
  generalize act2 γ y₀ = y at hr hk hFlatY le hActionFinrankLe back
  obtain ⟨v, hVSpec, hVRelation⟩ := hReductionAux P U y X hr hFlatY.1 de
  obtain ⟨y₁, w, hwSpec⟩ := t1 D t U y X v pt hFlatY.1 ⟨de.1, hVRelation⟩
  choose Q countable4 hQ using fun P' => hPointAux P P' y U X (B * (A * X ^ 2) ^ 2) hr hFlatY de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (hVSpec p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := (hActionCondition D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (hActionCondition D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, hTransferSpec⟩ := t2 D _ σ y u U _ y₁ mk hFlatY w hwSpec
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (hTransferSpec ▸ tr) r'⟩, _,
      ((m0 D (correspondenceOfDatum (S.C D)) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    fun P' h => (countable4 P').trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h))
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((le_pow_of_le_pow le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((all_statements_of_orthogonal_to_both D).1 U _ y y₁ hFlatY le ne w hwSpec)).trans_le hActionFinrankLe, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := both_finiteness_of_orthogonality U y y₁ X N₁ hFlatY.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end PureShimura2.LinearGroup.CoordinateAgreement
