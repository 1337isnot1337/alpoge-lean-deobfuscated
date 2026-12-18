/- Reading edition
Derives a residue multiplier criterion over the algebraic closure of ℚ and combines it
with adapted basis and filtration hypotheses to obtain the forward step.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.R.ResidueLiftingAndJacobianBounds
import P.AdditionalResults.F.FrameMatrixMainAssembly
set_option autoImplicit false

namespace UniformBounds2.ValuationDescent2.ForwardStep
open IntermediateField Set DerivationHeights.Frame2.J BoundContext Submodule Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan base_scale_input)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
theorem hFlatRep {K : Type} [Field K] [Algebra Qbar K] (h : FinitelyGeneratedExtension Qbar K) : boundedStrip Qbar K :=
  { charZero_of_injective_algebraMap (algebraMap Qbar K).injective with
    fg := h
    reg := fun _ p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
noncomputable def limitForm {K : Type} [Field K] (V : ValuationSubring K) : V →+* upperThreshold V := IsLocalRing.residue V
theorem level_reduce_of_mem {K : Type} [Field K] {V : ValuationSubring K} {a : K} (h : a ∈ V) : LevelFunction (limitForm V) a (residueImage2 V a) := ⟨h, (dif_pos h : residueImage2 V a = limitForm V ⟨a, h⟩).symm⟩
theorem reduce_eq_of_level {K : Type} [Field K] {V : ValuationSubring K} {a : K} {b : upperThreshold V} (h : LevelFunction (limitForm V) a b) : residueImage2 V a = b := (level_reduce_of_mem h.1).2.symm.trans h.2

theorem family_congr {W : ValuationFamily Qbar} (red : IntegralChangeOfBasis W) {S σ : Type} [Field S] [Algebra Qbar S] [boundedStrip Qbar S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation Qbar S S}
    (f : TranscendenceBasisWithDualDerivations w Δ) {A : S} {r : ℕ} {G H N : Submodule Qbar S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (hGrowth46 : DerivationHeights.ModPReduction.Good W w 1 G {r + 1} (fun _ => H) U)
    (a : A * ∏ j, h j ∈ G) (b : A ^ (r + 1) * (∏ j, h j) ^ r * map_log_jacobian_det Δ h ∈ H) : A * map_log_jacobian_det Δ h ∈ N := by
  by_cases z : map_log_jacobian_det Δ h = 0
  · rw [z, mul_zero]
    exact zero_mem N
  have : boundedStrip Qbar Qbar := hFlatRep (fg_top_iff.2 inferInstance)
  have : primesAtTop.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
  obtain ⟨hAdjPairs, -, hAddTwo, hRest⟩ := DerivationHeights.ModPReduction.reductionAxioms_holds W red Qbar S
  have e1 : ∀ᶠ p in primesAtTop, p.Prime ∧ r + 1 ≤ p := Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (eventually_ge_atTop _))
  obtain ⟨p, ⟨⟨pp, l⟩, ⟨o⟩, _, _⟩, ⟨hBoundedDefinable, hExistsScalars⟩, ⟨hEvalAdNeg, fourCoordTensor⟩, m1, hRhoInvMul, hCanonHeight⟩ := ((e1.and hAdjPairs).and (((hAddTwo {A * map_log_jacobian_det Δ h} (finite_singleton _)).and
    (hRest _ N (fg_span_singleton (A * map_log_jacobian_det Δ h)) fN).1).and ((((DerivationHeights.ModPReduction.residue_degree_trace_compat W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (finiteDimensional_and_separable_over_adjoin f).1, (finiteDimensional_and_separable_over_adjoin f).2⟩).and hGrowth46).and
      ((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (map_log_jacobian_det Δ h)⁻¹)))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨D, fr, d⟩ := hEvalAdNeg
  obtain ⟨C, c⟩ := DerivationHeights.Frame2.exists_cartier_operator _ _ _ σ _ D pp fr
  have J : LevelFunction (limitForm _) (map_log_jacobian_det Δ h) (base_scale_input D (residueImage2 (W S (j + (r + 1))) ∘ h)) := LevelFunction.det fun a b => (level_reduce_of_mem (d a _ (hRhoInvMul b)).1).imp fun _ q => q.trans (d a _ (hRhoInvMul b)).2.symm
  have T : LevelFunction (limitForm _) (∏ i, h i) (∏ i, (residueImage2 (W S (j + (r + 1))) ∘ h) i) := LevelFunction.abelianProd fun i => level_reduce_of_mem (hRhoInvMul i)
  have hJMul := J.mul (level_reduce_of_mem hCanonHeight)
  rw [mul_inv_cancel₀ z] at hJMul
  obtain ⟨C', c', e⟩ := DerivationHeights.Frame2.segre_closed_of_polynomial_maps _ _ _ σ _ D pp fr C _ c (left_ne_zero_of_mul_eq_one (hJMul.2.symm.trans (map_one _)))
  have hSubmoduleMem : ∀ (X : Submodule Qbar S) a b, a ∈ X → LevelFunction (limitForm _) a b → b ∈ residueImageSpan (W Qbar (j + (r + 1))) (W S (j + (r + 1))) X := fun X a b m q =>
    subset_span ⟨a, m, reduce_eq_of_level q⟩
  have x := fourCoordTensor C c j _ (Finset.mem_singleton_self _) (by rw [one_mul]) _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hSubmoduleMem _ _ _ a ((level_reduce_of_mem m1).mul T)) j)
    (hSubmoduleMem _ _ _ b ((((level_reduce_of_mem m1).pow (r + 1)).mul (T.pow r)).mul J)))
  have y : C' ((∏ i, (residueImage2 (W S (j + (r + 1))) ∘ h) i) ^ (j + r)) = 1 := (congrArg C' (Finset.prod_pow _ _ _).symm).trans
    ((c'.mon fun _ => ⟨j + r, (j + r).lt_succ_self⟩).trans (ite_eq_left fun _ => rfl))
  rw [show ∀ a T J : upperThreshold (W S (j + (r + 1))), (a * T) ^ j * (a ^ (r + 1) * T ^ r * J) = a ^ (j + (r + 1)) * T ^ (j + r) * J from fun _ _ _ => by ring,
    e, c'.lin, y, mul_one, ← reduce_eq_of_level ((level_reduce_of_mem m1).mul J)] at x
  exact hExistsScalars.2.2 (hBoundedDefinable.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem residue_multiplier_criterion (dvr_of_transcendence_center : adaptedBasisProperties) (conductor_bounds_of_weight_zero_quotient : localJacobianBoundProperties) (lim : ExistsGrowthSubmodule) (res : ModPReductionGrowth) {L S σ : Type} [Field L] [Field S] [Algebra Qbar L] [Algebra Qbar S] [Fintype σ] [DecidableEq σ]
    {O : ValuationSubring L} {φ : O →+* S} (hSurj21 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : Qbar, LevelFunction φ (algebraMap Qbar L c) (algebraMap Qbar S c))
    (i : σ) : ResidueMultiplierCriterion Qbar φ i := by
  intro u E w Δ f coordWeight un hw f' g η A h r hg hη
  obtain ⟨W, red⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  have := hFlatRep f.fg
  have := hFlatRep f'.fg
  obtain ⟨M, hMSpec, hGrowth46, -, l⟩ := lim W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, hDSpec, -⟩ := dvr_of_transcendence_center Qbar L f.fg σ O u i coordWeight
  have hSpanMul : ∀ a b, a * b ∈ O → ∀ b' ∈ span Qbar {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have hMulMem : ∀ m ∈ M, u i * m ∈ O := fun m q => exists_prime_valuation_of_not_integral conductor_bounds_of_weight_zero_quotient f d coordWeight un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [pow_one, map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1, of_mem_span ⟨u, hDSpec, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      ((one_mul _).trans (pow_zero _)).symm⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := commutant_bound_of_pow_sub cs hMSpec hMulMem
  obtain ⟨m, q, e⟩ := (hN _).1 (family_congr (A := A) (h := h) (U := endoRange φ ((u i * ·) '' M)) red f' fN (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, hMulMem m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (res W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) S O i φ w M coordWeight un hSurj21 lo cs hw hMSpec
      (fun b q => one_mul b ▸ hSpanMul 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (hSpanMul _ _ hη.1 a p) (hMulMem a' p')) hGrowth46) (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  refine ⟨m, e, fun U hUMem a β hBetaPos x y => l U hUMem a β hBetaPos (.inr ⟨of_mem_span ?_ hUMem.2, of_mem_span y hUMem.2⟩) m q⟩
  rwa [one_mul, pow_one]

end UniformBounds2.ValuationDescent2.ForwardStep

theorem UniformBounds2.ValuationDescent2.forward_step_from_residue_criterion : UniformBounds2.MainImplicationChain := by
  intro hSetup dvr_of_transcendence_center _ conductor_bounds_of_weight_zero_quotient rel log lim res Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s y' D Δ fg _ coordWeight hSurj21 lo cs hs hy f f' M x x' ρ a w c h
  exact UniformBounds2.ValuationDescent2.ForwardStep.forward_step_tagged_image hSetup dvr_of_transcendence_center conductor_bounds_of_weight_zero_quotient rel log (UniformBounds2.ValuationDescent2.ForwardStep.residue_multiplier_criterion dvr_of_transcendence_center conductor_bounds_of_weight_zero_quotient lim res hSurj21 lo cs _) fg coordWeight hSurj21 lo cs hs hy f f'
    (fun U => pow_ne_zero a (one_pos.trans_le (le_max_left _ _)).ne') h
