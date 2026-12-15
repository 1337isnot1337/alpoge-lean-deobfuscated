/- Reading edition
Shows torsion points of suitable level have dense image under the theta map, and combines
this with homogeneous relations to prove that equal theta fibers come from congruence
symplectic matrices.
-/

import P.Siegel.T.ThetaFunctionLevelStructures
import P.AbelianHeights.T.ThetaLevelTwoTranslationClassification

set_option autoImplicit false

noncomputable section
namespace Siegel2.Relations2
open ArithmeticCore.AbelianHeights2 Matrix Complex MvPolynomial

theorem exists_nontrivial_linear_relation (g N : ℕ) (hN : 0 < N) : ∃ k : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ W : (ThetaCharacteristic g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
        ∀ z, eval (W (thetaVector N τ z)) F = 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = ((g + 1) * N ^ 2) ^ g := ⟨_, rfl⟩
  have hNPos : 0 < n := by rw [hn]; positivity
  refine ⟨(g + 1) * n, fun τ hτ W => ?_⟩
  let d : (Option (Fin g) → Fin (n + 1)) → Option (Option (Fin g)) →₀ ℕ := fun e =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((g + 1) * n - ∑ j, (e j : ℕ)) fun j => e j
  have hdi : Function.Injective d := fun e e' h => funext fun j => Fin.ext (by
    simpa [d] using DFunLike.congr_fun h (some j))
  have hMonomialHomogeneous : ∀ e, (monomial (d e) (1 : ℂ)).IsHomogeneous ((g + 1) * n) := by
    intro e
    refine isHomogeneous_monomial _ ?_
    have hle : ∑ j, (e j : ℕ) ≤ (g + 1) * n := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (e j : ℕ)) n fun j _ => Nat.lt_succ_iff.1 (e j).2
      simpa using this
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel hle
  have hb := theta_polynomial_finrank_bound g N ((g + 1) * n) τ hN (by positivity) hτ
  generalize thetaVector N τ = φ at hb ⊢
  clear_value d
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ | ∃ G : MvPolynomial (ThetaCharacteristic g N) ℂ,
    G.IsHomogeneous ((g + 1) * n) ∧ f = fun z => eval (φ z) G} with hV
  let Λ : MvPolynomial (ThetaCharacteristic g N) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ :=
    { toFun := fun G z => eval (φ z) G
      map_add' := fun G H => funext fun z => by simp
      map_smul' := fun c G => funext fun z => by simp [smul_eval] }
  have hfin : FiniteDimensional ℂ V := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (restrictTotalDegree (ThetaCharacteristic g N) ℂ ((g + 1) * n)).map Λ) (Submodule.span_le.2 ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_restrictTotalDegree _ _ _).2 hG.totalDegree_le, rfl⟩
  have hmem : ∀ e, (fun z => eval (W (φ z)) (monomial (d e) (1 : ℂ))) ∈ V := by
    intro e
    obtain ⟨P, hP, hPEq⟩ := ConeMap.isForm_comp_linear (hMonomialHomogeneous e) W
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    funext z
    exact hPEq (φ z)
  obtain ⟨f, hf⟩ : ∃ f : (Option (Fin g) → Fin (n + 1)) → V,
      ∀ e z, (f e).1 z = eval (W (φ z)) (monomial (d e) (1 : ℂ)) := ⟨fun e => ⟨_, hmem e⟩, fun _ _ => rfl⟩
  have hnl : ¬ LinearIndependent ℂ f := by
    intro hl
    have h1 := hl.fintype_card_le_finrank.trans hb
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] at h1
    have h2 : ((g + 1) * n * N ^ 2) ^ g = n ^ (g + 1) := by
      rw [mul_right_comm, mul_pow, ← hn, pow_succ']
    rw [h2] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero g)))
  obtain ⟨c, hc, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨∑ e, C (c e) * monomial (d e) 1, fun h0 => he₀ ?_,
    IsHomogeneous.sum _ _ _ fun e _ => (hMonomialHomogeneous e).C_mul _, fun z => ?_⟩
  · have := congrArg (fun P : MvPolynomial (Option (Option (Fin g))) ℂ => P.coeff (d e₀)) h0
    simpa [coeff_sum, coeff_monomial, hdi.eq_iff] using this
  · have := congrFun (congrArg Subtype.val hc) z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf,
      Submodule.coe_zero, Pi.zero_apply] at this
    simp only [map_sum, map_mul, eval_C]
    exact this

def activeTorusProduct {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ Fin g → ℂ :=
  AddMonoidHom.mk' (fun a => scaledPeriodVector τ M a.1 a.2) fun a b => by
    ext j
    simp only [scaledPeriodVector, periodVector2, mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, Prod.fst_add,
      Prod.snd_add, smul_eq_mul, Int.cast_add, mul_add, Finset.sum_add_distrib]
    ring

theorem exists_level_dense_torsion (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∃ m : ℕ, 0 < m ∧ ∀ M : ℕ, 0 < M → m ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ConeMap.HasDenseRange (thetaVector N τ) (activeTorusProduct τ M) K := by
  choose m hm h using fun k => ThetaNonvanishing3.homogeneous_vanishing_on_torsion g N (k + 1) hN h2 (Nat.succ_pos k)
  refine ⟨∏ k ∈ Finset.range K, m k, Finset.prod_pos fun k _ => hm k, fun M hM hd τ hτ k hk G hG hGCondition z => ?_⟩
  cases k with
  | zero =>
    have h1 := hG.smul_eq_pow_mul 0 (thetaVector N τ z)
    have h2 := hG.smul_eq_pow_mul 0 (thetaVector N τ (activeTorusProduct τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, hGCondition]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ := (Finset.dvd_prod_of_mem m (Finset.mem_range.2 hk)).trans hd
    rw [e]
    refine h k τ P hτ hP (fun p q => ?_) z
    have hCastLNeZero : (l : ℂ) ≠ 0 := by
      rintro h0
      rw [Nat.cast_eq_zero.1 h0] at hl
      omega
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hm k).ne'
    have : activeTorusProduct τ M (l • (p, q)) = scaledPeriodVector τ (m k) p q := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
      show (l : ℂ) • (M : ℂ)⁻¹ • periodVector2 τ p q = (m k : ℂ)⁻¹ • periodVector2 τ p q
      rw [smul_smul, hl]
      congr 1
      push_cast; field_simp
    rw [← this, ← e]
    exact hGCondition _

theorem nonempty_lift_int {g n : ℕ} (hn : 0 < n) (c : ThetaCharacteristic g 2) : ∃ c' : ThetaCharacteristic g (2 * n),
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), thetaSeries (2 * n) τ z c' = thetaSeries 2 τ z c := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have e : ∀ x : ℕ, ((x * n : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ) = (x : ℂ) / ((2 : ℕ) : ℂ) := fun x => by
    push_cast; field_simp
  exact ⟨(fun j => ⟨c.1 j * n, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hn⟩,
    fun j => ⟨c.2 j * n, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hn⟩), fun τ z => by
      simp only [thetaSeries, e]⟩

theorem theta_fiber_symplectic_relation : ThetaConstantsDetermineModulus := by
  intro g
  obtain ⟨n, hn, hNProperty⟩ := exists_level_graded_thetaVector g
  have hN : 0 < 2 * n := by omega
  obtain ⟨k, hrel⟩ := exists_nontrivial_linear_relation g (2 * n) hN
  obtain ⟨m, hm, hden⟩ := exists_level_dense_torsion g (2 * n) (Fintype.card (ThetaCharacteristic g (2 * n)) * k + k + 16) hN ⟨n, rfl⟩
  refine ⟨n * m, by positivity, fun M hM hDvdM τ τ' hτ hτ' hTauRel => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨n * m, rfl⟩ hDvdM
  have hmM : m ∣ M := dvd_trans ⟨2 * n, by ring⟩ hDvdM
  have hNM : 2 * n ∣ M := dvd_trans ⟨m, by ring⟩ hDvdM
  obtain ⟨R, b, hR⟩ := ConeMap.exists_affine_projective_equivalence (κ := Option (Fin g)) (hNProperty τ hτ) (hNProperty τ' hτ') (activeTorusProduct τ M) (activeTorusProduct τ' M)
    (by simp [add_comm]) (hrel τ hτ) (by omega) (by omega) (by omega) (hden M hM hmM τ hτ) (hden M hM hmM τ' hτ')
    fun a => by
      obtain ⟨s, hs, e⟩ := theta_torsion_projective_invariance g (2 * n) M τ τ' a.1 a.2 hM hNM hτ.1 hτ'.1 hTauRel
      refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
      show thetaVector (2 * n) τ (scaledPeriodVector τ M a.1 a.2) =
        s⁻¹ • thetaVector (2 * n) τ' (scaledPeriodVector τ' M a.1 a.2)
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hF : ∀ z, ProjectivelyEqualThetaVectors 2 τ τ' z
      (LinearMap.toMatrix' (R : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) *ᵥ z + b) := by
    intro z
    obtain ⟨s, hs, e⟩ := hR z
    refine ⟨s, hs, funext fun c => ?_⟩
    obtain ⟨c', hc'⟩ := nonempty_lift_int hn c
    have := congrFun e c'
    simp only [thetaVector, Pi.smul_apply, hc'] at this
    rw [LinearMap.toMatrix'_mulVec]
    exact this
  refine torsion_preserving_map_symplectic theta_translation_formula ThetaNonvanishing3.theta_values_not_all_zero
    (level_two_affine_theta_periods theta_series_differentiable ThetaNonvanishing3.theta_values_not_all_zero
      ThetaNonvanishing3.theta_level_two_equiv_translate_proof theta_translation_formula nonvanishing_quasiperiodic_exp_quadratic)
    g M τ τ' _ b hM h2 hτ hτ' hF fun p q => ?_
  obtain ⟨κ₁, hκ₁, e₁⟩ := hF (scaledPeriodVector τ M p q)
  obtain ⟨κ₂, hκ₂, e₂⟩ := theta_torsion_projective_invariance g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hTauRel
  rw [Nat.cast_ofNat]
  refine ThetaNonvanishing3.theta_level_two_equiv_translate_proof g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
  rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]

end Siegel2.Relations2
