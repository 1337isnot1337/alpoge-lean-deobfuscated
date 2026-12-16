/- Reading edition
Uses strong induction on transcendence degree and a dichotomy between field generation and
dimension growth to assemble a uniform generation bound.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.B.BoxBoundsAndTranscendenceDegreeDrop

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.BoxDimensionInduction
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Filter Module
open Fintype (card)
open Coordinates4 (Qbar)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
def H (n m : ℕ) : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k K → Algebra.trdeg k K = n → GeneralType2 k K → HasNonzeroTaggedElement k K m
theorem tagged_or_growth_step (sub : GeneralTypeStableUnderBaseChange) (sum_option_split : BoxStabilityProperties) (tow : box_gives_logT_and_growth) [CharZero k] [IsScalarTower k F K] [Algebra Qbar k] (q : FinitelyGeneratedExtension Qbar k) {z : σ → K} (f : TranscendenceBasisWithDualDerivations z D)
    (hFiniteK : FinitenessOverClosure k K) (gt : GeneralType2 k K) (g : FinitenessOverClosure F K) {d μ m : ℕ} (m0 : 0 < m) (h : H d m) (e : Algebra.trdeg F K = d) (B : HasBoxAtLevel F D μ) :
    HasNonzeroTaggedElement k K (2 * μ + 2) ∨ HasLargeGrowth F D d ((2 * μ + 2) * m * d + 1) := by
  obtain ⟨w, baseIndicator, N, hNFirst, hNSecond, B⟩ := B
  letI : Algebra Qbar F := ((algebraMap k F).comp (algebraMap Qbar k)).toAlgebra
  haveI : IsScalarTower Qbar k F := .of_algebraMap_eq fun _ => rfl
  have := charZero_of_algebra k F
  have T := tow k F K q f.fg hFiniteK σ z D (2 * μ + 1) w f baseIndicator (box_mono (((sum_option_split k F K _ N).2 B).1 (2 * μ + 1) _ (by nlinarith)) (graded_piece_pow_le _ _))
  rcases d.eq_zero_or_pos with rfl | d0
  · refine .inl (T.1 fun x => ?_)
    have : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    exact IntermediateField.mem_bot.1 (g x (this.isAlgebraic x))
  · have hFK : GeneralType2 F K := sub k F K K (.id k K) gt (FinitelyGeneratedExtension.top F f.fg)
      ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin F _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k K)))⟩
    obtain ⟨u, hu⟩ := T.2 gt m m0 d (h F K (q.trans (fg_extension_of_box B)) g e hFK) e
    refine .inr ⟨_, w * (u + 1), by positivity, ?_, lt_of_lt_of_le ?_ (hu (d * (u + 1)))⟩
    · have : u ≤ w * (u + 1) := by nlinarith
      calc _ = (2 * μ + 2) * m * d * (w * (u + 1)) + u := by ring
        _ ≤ (2 * μ + 2) * m * d * (w * (u + 1)) + w * (u + 1) := Nat.add_le_add_left this _
        _ = _ := by ring
    · rw [mul_left_comm]
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0.ne').trans_le (succ_pow_le_choose _ _)
end
theorem exists_tagged_linear_bound (sub : GeneralTypeStableUnderBaseChange) (box : UniformBoxFromLargeDimension) (sum_option_split : BoxStabilityProperties) (derivation_space_properties_proof : DerivationSpaceProperties) (tow : box_gives_logT_and_growth) (n m : ℕ) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∃ C, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra Qbar k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), FinitelyGeneratedExtension Qbar k → TranscendenceBasisWithDualDerivations z D → FinitenessOverClosure k K → GeneralType2 k K →
    FinitenessOverClosure F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, HasBoxAtLevel F D μ → HasLargeGrowth F D d μ → ∃ l > 0, l ≤ C * μ ∧ HasNonzeroTaggedElement k K l := by
  obtain ⟨c, hc⟩ := exists_descent_step2 box sum_option_split derivation_space_properties_proof n
  induction s with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero⟩
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + 2 * c := ⟨_, rfl⟩
    refine ⟨2 * a + 2 + C * ((2 * a + 2) * m * n + 1 + a), fun k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f hFiniteK gt g d degBound down e μ hMu B L => ?_⟩
    obtain ⟨E, hE, ⟨d', hDPrime, e'⟩, B'⟩ := hc k F K σ z D f gt g d μ down e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : HasBoxAtLevel E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases tagged_or_growth_step sub sum_option_split tow q f hFiniteK gt hE m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), r⟩
    · obtain ⟨l, hlPos8, t, r⟩ := hC k E K σ z D q f hFiniteK gt hE d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le hMu (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, hlPos8, t.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), r⟩
theorem uniform_generation_by_strong_induction : UniformBounds2.UniformExponentAssembly := fun baseBound sub box sum_option_split derivation_space_properties_proof tow towBound lastInput n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ d < n, H d m := by
    choose! M M0 hM using ih
    have p := Finset.prod_pos fun d (h : d ∈ Finset.range n) => M0 d (Finset.mem_range.1 h)
    exact ⟨_, p, fun d h k K _ _ _ _ _ a b c e => generation_of_positive_multiple derivation_space_properties_proof (hM d h k K a b c e) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)) p⟩
  obtain ⟨C, hC⟩ := exists_tagged_linear_bound sub box sum_option_split derivation_space_properties_proof tow n m m0 hm (n + 1)
  obtain ⟨t, ht'⟩ : ∃ t, t = 2 * (C + 1) * ((n + 1) * (n + 3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by subst ht'; positivity
  obtain ⟨m₁, m1, h₁⟩ := lastInput n ((n + 1) * t ^ n)
  have pos : 0 < m₁ * (2 * C).factorial := by positivity
  refine ⟨_, pos, fun k K _ _ _ _ _ q g e gt => ?_⟩
  have ex : ∃ l, 0 < l ∧ HasNonzeroTaggedElement k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (baseBound k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (derivation_space_properties_proof k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (derivation_space_properties_proof k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨hlPos8, lv⟩, hMin⟩ : ∃ l, (0 < l ∧ HasNonzeroTaggedElement k K l) ∧ ∀ l', 0 < l' ∧ HasNonzeroTaggedElement k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := id lv
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := exists_primitive_ratio _ (towBound k K f.fg σ z D f q l u u0 hu)
  rw [hc] at hr hs
  have a : u ∈ inWidth D l := mem_weightedDerivationSpace_iff.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (one_le_height7 _ _))
  have b : ∀ i, z i * u ∈ inWidth D l := fun i => mem_weightedDerivationSpace_iff.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (valuation_le_inv_height _ _ i) (height_pos _ _).le)
  let ε := (Fintype.equivFinOfCardEq hc).symm
  rcases pow_le_finrank_or_exists_aeval_eq_zero (Fin.cons (r / s) (z ∘ ε) : Fin (n + 1) → K) _ _ (derivation_space_properties_proof k K f.fg σ z D f _).1 (t ^ n) _ (mul_ne_zero u0 s0) (mul_mem_graded_piece_add a hs) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact mul_mem_graded_piece_add a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact mul_mem_graded_piece_add (b _) hs) (graded_piece_pow_le _ _) with p | p <;> rw [Fintype.card_fin] at p
  · have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
    have v' := Nat.mul_div_le l (2 * (C + 1))
    generalize l / (2 * (C + 1)) = Q at v v'
    obtain ⟨l', p0, p1, p2⟩ := hC k k K σ z D q f g gt g n n.lt_succ_self le_rfl e (Q + 1) Q.succ_pos
      ⟨l, hlPos8, l, hlPos8, Nat.le_mul_of_pos_left _ Q.succ_pos, (sum_option_split k k K _ l).1 fun h => u0 (by simpa [h] using a)⟩
      ⟨(n + 1) * t ^ n * (l + ((n + 1) * l + 1)), t ^ (n + 1), by positivity, by
        have y : l + ((n + 1) * l + 1) ≤ (n + 3) * l := by nlinarith
        calc _ ≤ (n + 1) * t ^ n * ((n + 3) * (2 * (C + 1) * (Q + 1))) := by gcongr; exact y.trans (by gcongr)
          _ = (Q + 1) * (t ^ n * (2 * (C + 1) * ((n + 1) * (n + 3)))) := by ring
          _ = _ := by rw [← ht', ← _root_.pow_succ], by
        rw [growthRate, span_eq, ← pow_mul, mul_comm (n + 1) n, pow_mul]
        exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero).trans_le p⟩
    have := (hMin l' ⟨p0, p2⟩).trans p1
    exact generation_of_positive_multiple derivation_space_properties_proof lv ((Nat.dvd_factorial hlPos8 (by nlinarith)).mul_left _) pos
  · refine generation_of_positive_multiple derivation_space_properties_proof (h₁ k K _ ?_ e g p gt) (dvd_mul_right _ _) pos
    rw [Fin.range_cons, ε.surjective.range_comp, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
end UniformBounds2.BoxDimensionInduction
