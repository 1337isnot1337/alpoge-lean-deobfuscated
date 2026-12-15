/- Reading edition
Proves that congruent integer matrices with polynomially bounded powers are unipotent,
together with the level bound statement and the bounded lattice span statement for twisted
cocycles.
-/

import P.PureShimura.F.FinitenessEstimateStatements
import P.Siegel.N.NestedPowerArithmeticBound
import P.Siegel.S.ShortWordsAvoidingSubspaces
import P.Siegel.S.ShortWordNonvanishing
import P.Siegel.T.TwoAdicPowerVanishing
import P.Siegel.I.IntegralGramDeterminantBounds
import P.Siegel.U.UnipotenceFromLinearGrowth
import P.Siegel.S.SiegelActionBasics
import P.Siegel.M.MatrixEntryBoundsAndChains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt entry_bound_mul bound_mono7 exists_stable_of_increasing_chain)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)

theorem unique_up_to_congruence : PolyGrowthCongruentIsUnipotent := fun κ _ _ T C c h4 h => by
  have hb : ∀ n : ℕ, Control (|C| * (n + 1) ^ c) (T ^ n) := fun n => bound_mono7 (h n)
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have C0 := abs_nonneg C
  generalize |C| = C at hb C0
  constructor
  · have d : ∀ k j : ℕ, Control (2 ^ k * (C * (j + k + 1) ^ c)) ((T - 1) ^ k * T ^ j) := fun k => by
      induction k with
      | zero => simpa using hb
      | succ k ih =>
        intro j a b
        rw [pow_succ (T - 1), mul_assoc, sub_one_mul, ← pow_succ', mul_sub, Matrix.sub_apply, pow_succ' (2 : ℝ), mul_assoc (2 : ℝ),
          two_mul]
        refine (norm_sub_le _ _).trans (add_le_add ((ih _ a b).trans_eq (by push_cast; ring)) ((ih _ a b).trans ?_))
        gcongr
        exact k.le_succ
    obtain ⟨k, hk⟩ := (((((tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).const_mul C).comp
      (tendsto_add_atTop_nat 1)).eventually_lt_const (by rw [mul_zero]; exact one_half_pos))).exists
    choose A hA using h4
    have e : T - 1 = (4 : ℤ) • of A := Matrix.ext hA
    refine ⟨k, Matrix.ext fun a b => ?_⟩
    have := d k 0 a b
    rw [pow_zero, mul_one] at this
    rw [e, smul_pow, Matrix.smul_apply, smul_eq_mul] at this ⊢
    refine mul_eq_zero_of_right _ (Int.abs_lt_one_iff.1 (Int.cast_lt.1 (lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ k * 2 ^ k) ?_
      (by positivity))))
    rw [norm_mul, norm_pow, Int.norm_eq_abs, Int.norm_eq_abs, show |((4 : ℤ) : ℝ)| = 2 * 2 by norm_num, mul_pow] at this
    rw [Function.comp_apply, ← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ (2 : ℝ)] at hk
    push_cast at this hk ⊢
    rw [zero_add] at this
    exact this.trans_lt (by rw [mul_one]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity))
  · rintro rfl
    simp only [pow_zero, mul_one] at hb
    have e := Siegel2.uniformHeightOrSubspace.one_add_nilpotent_pow _ (Siegel2.uniformHeightOrSubspace.wittVariables κ T C h4 fun n => bound_mono7 (hb n) (le_mul_of_one_le_right C0 (by simp)))
    obtain ⟨n, hn⟩ := exists_nat_gt (C + C)
    refine sub_eq_zero.1 (Matrix.ext fun a b => Int.abs_lt_one_iff.1 (Int.cast_lt.1 (lt_of_mul_lt_mul_left (a := (n : ℝ)) ?_
      n.cast_nonneg)))
    have := (norm_sub_le _ _).trans (add_le_add (hb n a b) (hb 0 a b))
    rw [add_sub_cancel] at e
    rw [← Matrix.sub_apply, e, pow_zero, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul, norm_mul, Int.norm_natCast,
      Int.norm_eq_abs] at this
    push_cast
    linarith

theorem fourPermutations : QuadraticFieldExtensionBound := by
  classical
  intro n
  let p := Fin n × Fin n
  obtain ⟨c₀, hc₀⟩ := Siegel2.uniformHeightOrSubspace.blockMinGram p
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, fun G _ y A K B hA hy hB hb => ?_⟩
  let u : SquareMatrix n ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ SquareMatrix n ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : IsAffineModFour fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := Siegel2.uniformHeightOrSubspace.scaled_adjoint_product_nonneg Siegel2.uniformHeightOrSubspace.nonvanishing_short_word Siegel2.uniformHeightOrSubspace.exists_torsion_mul_eval_ne_zero G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (Siegel2.uniformHeightOrSubspace.nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  haveI := Fact.mk hl
  let ψ : (p → ℤ) →+ SquareMatrix n (ZMod l) := φ.comp ((AddMonoidHom.id _ + 4 • M).comp u')
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  have h4 : ψ _ = 0 := (Submodule.span_le (p := LinearMap.ker ψ.toIntLinearMap)).2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (hψ _).trans (Set.mem_toFinset.1 (hsub hj) :)) (hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _))
  rw [map_zsmul, hψ, mul_inv_cancel_left, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)] at h4
  exact (smul_eq_zero.1 h4).resolve_left fun h => hN (((ZMod.natCast_eq_zero_iff _ _).1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))

theorem height_bound_of_growth_and_placement : SpanCongruenceBound := by
  intro D
  have hmul : ∀ γ δ : D.level2 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine ⟨Module.finrank ℝ (SquareMatrix D.n ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : Control 1 (1 : SquareMatrix D.n ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* D.level2 3, TaggedSlotIndex τ A B → ∀ k γ, IsShortProduct A k γ →
        Control (B ^ ((N + 2) * k)) ((τ γ).1.1) ∧ Control (B ^ ((N + 2) * k)) ((τ γ)⁻¹.1.1) := by
      rintro τ hτ k _ ⟨L, hL, hListLength, rfl⟩
      suffices h : Control (B ^ ((N + 2) * L.length)) ((τ L.prod).1.1) ∧ Control (B ^ ((N + 2) * L.length)) ((τ L.prod)⁻¹.1.1) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨bound_mono7 h.1 this, bound_mono7 h.2 this⟩
      clear hL
      induction L with
      | nil =>
        rw [List.prod_nil, map_one, _root_.inv_one, List.length_nil, mul_zero, pow_zero]
        exact ⟨h1, h1⟩
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => hListLength x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (hListLength δ List.mem_cons_self)
        have hProductStepBound : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨bound_mono7 (entry_bound_mul (bound_mono7 h4 (le_self_pow₀ hB1 two_ne_zero)) h2) hProductStepBound,
          bound_mono7 (entry_bound_mul h3 (bound_mono7 h5 (le_self_pow₀ hB1 two_ne_zero))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ hA k γ hγ
    obtain ⟨-, h4⟩ := word σ' hA' k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (SquareMatrix D.n ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨bound_mono7 (entry_bound_mul (entry_bound_mul h2 hy) h4) ?_, fun _ e => Set.eq_of_mem_singleton e ▸ ⟨bound_mono7 h2 h5, bound_mono7 h3 h5⟩⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (SquareMatrix D.n ℝ) * (k + 1))])
  set o : G → SquareMatrix D.n ℤ := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 with ho
  have tmul : ∀ a b : SquareMatrix D.n ℤ, toReal2 (a * b) = toReal2 a * toReal2 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (SquareMatrix D.n ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // IsShortProduct A k γ} => toReal2 (o γ))
  have hGeneratedMono : ∀ k m γ, k ≤ m → IsShortProduct A k γ → IsShortProduct A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := exists_stable_of_increasing_chain U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, hGeneratedMono _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have hOrbitMul : ∀ a γ, toReal2 (o (a * γ)) = toReal2 ((σ a).1.1) * toReal2 (o γ) * toReal2 ((σ' a)⁻¹.1.1) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have hClosureImageMem : ∀ γ ∈ Submonoid.closure A, toReal2 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [hOrbitMul]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (toReal2 ((σ' a)⁻¹.1.1))).comp
        (LinearMap.mulLeft ℝ (toReal2 ((σ a).1.1))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, hOrbitMul _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, hSpanEq, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // IsShortProduct A k γ} => toReal2 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => hGeneratedMono _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (hSpanEq.symm.le (hClosureImageMem γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end PureShimura2.FinitenessEstimates.encodedChartWitness
