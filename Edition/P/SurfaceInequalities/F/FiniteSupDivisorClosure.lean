/- Reading edition
Shows finitely bounded divisors are closed under sums, nonnegative rational multiples, and
domination, identifies spans of scaled products, and proves the nef pairing step.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.S.ScalingInvarianceOfFamilies

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

open budget7 in
theorem finite_sup_bounded_closure : DivisorConeGenerationStatement := by
  intro K _ _
  have h0 : IsPolarizedBound (0 : RationalDivisor K) := ⟨{1}, fun V => by simp [budget_zero]⟩
  have h1 : ∀ D D' : RationalDivisor K, IsPolarizedBound D → IsPolarizedBound D' → IsPolarizedBound (D + D') := fun D D' ⟨S, h⟩ ⟨S', h'⟩ =>
    ⟨(S ×ˢ S').image fun p => p.1 * p.2, fun V => by
      rw [divisorValue_add, h, h', Finset.sup_image, Finset.sup_product_left, mul_comm, ← InfiniteDepthScaling.sup_mul_left]
      exact Finset.sup_congr rfl fun a _ => by simp [mul_comm (S'.sup _), ← InfiniteDepthScaling.sup_mul_left]⟩
  have h2 : ∀ (q : ℚ) (D : RationalDivisor K), 0 ≤ q → IsPolarizedBound D → IsPolarizedBound (q • D) := fun q D hq ⟨S, h⟩ => by
    choose f hf using fun s : K => IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.den_pos
    refine ⟨S.image f, fun V => pow_left_injective2 q.den_ne_zero ?_⟩
    obtain ⟨s, hs, e⟩ := S.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => budget_ne_zero D V (by
      simp [h, e, bot_eq_zero])) V.valuation
    have : (S.image f).sup V.valuation = V.valuation (f s) :=
      le_antisymm (Finset.sup_le fun a ha => by
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        rw [← pow_le_pow_iff_of_ne_zero q.den_ne_zero, ← map_pow, ← map_pow, hf, hf, map_pow, map_pow]
        exact pow_le_pow_left₀ zero_le (e ▸ Finset.le_sup ha') _) (Finset.le_sup (Finset.mem_image_of_mem _ hs))
    rw [this, ← map_pow, hf, map_pow, ← e, ← h, ← budget_nsmul, ← budget_nsmul, smul_smul, Rat.den_mul_eq_num,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  refine ⟨fun ι _ s => ?_, h1, h2, fun D => ?_⟩
  · rw [localSelection]
    split_ifs
    · exact ⟨_, budget_single _⟩
    · exact h0
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, h0, by simpa using h0⟩
  | add f g hf hg =>
    obtain ⟨⟨D, a, b⟩, D', a', b'⟩ := And.intro hf hg
    exact ⟨D + D', h1 _ _ a a', by convert h1 _ _ b b' using 1; abel⟩
  | single S q =>
    refine ⟨|q| • Finsupp.single S 1, h2 _ _ (abs_nonneg q) ⟨_, budget_single S⟩, ?_⟩
    convert h2 _ _ (sub_nonneg.2 (le_abs_self q)) ⟨_, budget_single S⟩ using 1
    simp [sub_smul]

theorem span_image2_eq_toFamily {K W : Type} [Field K] [AddCommGroup W] [Module K W] {V : ValuationSubring K} {S : Finset K} {a : K}
    (ha : a ≠ 0) (h : S.sup V.valuation = V.valuation a) (G : Set W) :
    Submodule.span V (Set.image2 (· • ·) (S : Set K) G) = scaledSpan V a G := by
  refine le_antisymm (Submodule.span_le.2 ?_) (scaled_span_le fun g hg => ?_)
  · rintro _ ⟨s, hs, g, hg, rfl⟩
    exact smul_mem_toFamily_of_div ha ((valuation_le_iff_div_mem5 V ha).1 (h ▸ Finset.le_sup hs)) hg
  · exact linear_map_mem_of_mem_span (LinearMap.toSpanSingleton K W g) (fun s hs => Submodule.subset_span ⟨s, hs, g, hg, rfl⟩)
      ((mem_span_iff_val_le_sup V S a).2 h.ge)

open budget7 in
theorem finite_span_combination : FiniteSpanCombinationStatement := by
  intro K W _ _ _ _ G₁ G₂ D D₁ D₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
  refine ⟨Finset.image₂ (· • ·) S₁ G₁ ∪ Finset.image₂ (· • ·) S₂ G₂, fun V u u₁ hu1 g g₁ g₂ => ?_⟩
  rw [unitSubmodule, Finset.coe_union, Submodule.span_union, Finset.coe_image₂, Finset.coe_image₂,
    span_image2_eq_toFamily (div_ne_zero (ne_zero_of_realizes g) (ne_zero_of_realizes g₁)) (by rw [← h₁, budget_sub, map_div₀, generalPosition_iff_valuation_eq.1 g, generalPosition_iff_valuation_eq.1 g₁]),
    span_image2_eq_toFamily (div_ne_zero (ne_zero_of_realizes g) (ne_zero_of_realizes g₂)) (by rw [← h₂, budget_sub, map_div₀, generalPosition_iff_valuation_eq.1 g, generalPosition_iff_valuation_eq.1 g₂])]

open budget7 in
theorem nef_pairing_proof : NefPairingStep := by
  intro o L Ω K _ _ _ _ _ t x hb hK B hI
  have := hK.closed
  have hSupBound : ∀ (D : RationalDivisor K) (S : Finset K), (∀ V, Over L Ω V → divisorValue D V = S.sup V.valuation) → isNef L Ω B D := by
    intro D S h N hN
    have hS : ∃ s ∈ S, s ≠ 0 := by
      by_contra! h0
      refine budget_ne_zero D ⊤ ?_
      rw [h ⊤ fun _ => trivial]
      exact le_zero_iff.1 (Finset.sup_le fun s hs => by simp [h0 s hs])
    rw [hI.symm, (MutuallyComparable.toMvPolynomial3 (D' := Finsupp.single ⟨S, hS⟩ 1) fun V hV =>
      (h V hV).trans (budget_single ⟨S, hS⟩ V).symm).right hI, hI.symm]
    exact hI.hNonneg61 _ N hN
  refine ⟨fun D ⟨S, h⟩ => hSupBound D S fun V _ => h V, fun r G G' D D' ε e M hS he hM =>
    hSupBound _ (G'.image (e.coord (Fin.last r).castSucc)) fun V hV => ?_⟩
  have last : ∀ w, e.repr w (Fin.last _) = w.2 := fun w =>
    LinearMap.congr_fun (e.ext (f₁ := e.coord (Fin.last _)) (f₂ := LinearMap.snd K _ _) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Basis.coord_apply, Basis.repr_self, he.2]
        simp
      · rw [Basis.coord_apply, Basis.repr_self, he.1]
        simp [up, (Fin.castSucc_lt_last i).ne]) w
  obtain ⟨y, hy⟩ := exists_generalPosition (M (Fin.last r).castSucc) V
  obtain ⟨u, hu⟩ := exists_generalPosition D V
  obtain ⟨u', hu'⟩ := exists_generalPosition D' V
  have u0 := ne_zero_of_realizes hu
  have huPrimeNe := ne_zero_of_realizes hu'
  have hyNe := ne_zero_of_realizes hy
  rw [divisorValue_add, budget_sub, ← generalPosition_iff_valuation_eq.1 hy, ← generalPosition_iff_valuation_eq.1 hu, ← generalPosition_iff_valuation_eq.1 hu', ← map_div₀, ← map_mul]
  refine le_antisymm ((mem_span_iff_val_le_sup V _ _).1 ?_) (Finset.sup_le fun a ha => ?_)
  · obtain ⟨w, hw, h1, h2⟩ := hM.1 V hV _ y hy
    have := linear_map_mem_of_mem_span (e.coord (Fin.last r).castSucc) (U := unitSubmodule (G'.image (e.coord (Fin.last r).castSucc)) V)
      (fun s hs => Submodule.subset_span (Finset.mem_image_of_mem _ hs)) ((hS V hV u u' hu hu' (u⁻¹ • w)).2
        ⟨by rw [Prod.smul_snd, ← last, h1 _ (Fin.castSucc_lt_last _), smul_zero], by rwa [smul_inv_smul₀ u0]⟩)
    convert this using 1
    simp only [map_smul, Basis.coord_apply, h2, smul_eq_mul]
    ring
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h1, h2⟩ := (hS V hV u u' hu hu' (u'⁻¹ • g)).1 (by rw [smul_inv_smul₀ huPrimeNe]; exact Submodule.subset_span hg)
    have := hM.2 V hV _ y _ hy ⟨_, h2, fun j hj => by
      rw [show j = Fin.last _ from Fin.ext (by have := j.2; simp [Fin.lt_def] at hj ⊢; omega), last, Prod.smul_snd, h1,
        smul_zero], rfl⟩
    refine (valuation_le_iff_div_mem5 V (mul_ne_zero (div_ne_zero hyNe u0) huPrimeNe)).2 ?_
    convert this using 1
    simp only [map_smul, Basis.coord_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
