/- Reading edition
Proves the bounded-level statement for affine mod-four cocycles of integer matrices. Bad
primes are controlled by an integer whose size is polynomial in the generator bound,
combined from auxiliary subspace lemmas.
-/

import Mathlib
import P.PureShimura.F.FinitenessEstimateStatements
import P.Siegel.S.ShortWordsAvoidingSubspaces
import P.Siegel.T.TwoAdicPowerVanishing
import P.Siegel.I.IntegralGramDeterminantBounds
import P.Siegel.N.NestedPowerArithmeticBound
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates
open Matrix
open Siegel2.uniformHeightOrSubspace (Control IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt countable_algebraicClosure_rat)

theorem level_bound_of_sub_lemmas : QuadraticFieldExtensionBound := by
  classical
  have pos : Siegel2.uniformHeightOrSubspace.GlobalPositivityFromOnePoint := Siegel2.uniformHeightOrSubspace.scaled_adjoint_product_nonneg Siegel2.uniformHeightOrSubspace.nonvanishing_short_word Siegel2.uniformHeightOrSubspace.exists_torsion_mul_eval_ne_zero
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
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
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
  have : Fact l.Prime := ⟨hl⟩
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  ext a b
  let ψ : (p → ℤ) →+ ZMod l := (AddMonoidHom.mk' (fun z : SquareMatrix n (ZMod l) => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), ψ z = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ, Set.mem_toFinset.1 (hsub hj)]
      rfl
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add, h, h', add_zero]
    | smul r _ _ h => rw [map_zsmul, h, smul_zero]
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, zsmul_eq_mul] at h4
  have hDeltaNe2 : ((Δ s : ℤ) : ZMod l) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hN (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  simpa using (mul_eq_zero.1 h4).resolve_left hDeltaNe2

end PureShimura2.FinitenessEstimates
