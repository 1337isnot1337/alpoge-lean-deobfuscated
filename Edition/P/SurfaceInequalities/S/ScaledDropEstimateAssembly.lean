/- Reading edition
Assembles the scaled local drop estimate from the base hypothesis by introducing the
frame, model, scale and degree data, then combining the stated bounds.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.A.AdmissibleSystemsFromBranchFrames

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

open AdmissibleExtensionBuild in
theorem scaled_drop_estimate_holds : PackageAdmissibleStep := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hL hN hS hl h
  have pre := hP.model.pre
  obtain ⟨d₀, hd₀, trivial_case, -⟩ := h.includeDirections
  have hLaNeZero : ∀ j, la j ≠ 0 := fun j h0 => by simpa [h0] using hl.size j
  have hExistsBeta : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∃ β, DominatesBranchChart M P β V ∧ V.valuation (selectedParameter M P β) = 1 ∧
      supScalarValuation d V = V.valuation (G β) ∧ (V = ⊤ ∨ ∃ y : Place5 Ω F, y.R = V ∧ M.sp y = β) := fun V hV => by
    obtain ⟨β, hO, hc⟩ := exists_branch_dominated (X := E.X) o.k o.projectiveIndex hB pre V hV
    refine ⟨β, ⟨hO, ?_⟩, valuation_weighted_param_eq_one hP hV hO, (trivial_case V).trans (hd₀.size β V hO), hc⟩
    rw [← V.valuation_le_one_iff, map_div₀, valuation_weighted_param_eq_one hP hV hO, div_one, V.valuation_le_one_iff]
    exact weighted_param_mem hP hO _ (.inr rfl)
  have fill : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
      i.s • up F e ∈ unitSubmodule (auxiliaryImage d) V ⊓ unitSubmodule (auxiliaryImage d') V := fun V hV i hi e => by
    obtain ⟨β, hβ, hx, hs, -⟩ := hExistsBeta V hV
    have a0 : G β * selectedParameter M P β ^ k β ≠ 0 := mul_ne_zero (hG.coneGenerators.ne β) (pow_ne_zero _ fun h0 => by simp [h0] at hx)
    have a1 : i.s / (G β * selectedParameter M P β ^ k β) ∈ V := by
      rw [← valuation_le_iff_div_mem5 V a0, map_mul, map_pow, hx, one_pow, mul_one, ← hs]
      exact Finset.le_sup (f := fun i => V.valuation i.s) hi
    convert h.fill β V hβ (Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
      smul_mem_of_mem_integer (hV (e j / la j)) (smul_mem_toFamily_of_div a0 a1 ⟨j, rfl⟩)) using 1
    ext j
    · have := (map_ne_zero (algebraMap Ω F)).2 (hLaNeZero j)
      simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      field_simp
    · simp [up, Prod.snd_sum]
  refine ⟨⟨⟨?_, ?_⟩, fun V hV => ?_⟩, fun V hV i hi e => (fill V hV i hi e).1, fun V hV i hi e => (fill V hV i hi e).2⟩
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (h.normalizedCoords.2.ge (Set.mem_insert _ _)))
    exact ⟨i, hi, h.normalizedCoords.1 i hi ▸ one_ne_zero⟩
  · rw [eq_top_iff, h.normalizedCoords.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (Submodule.smul_mem_iff _ (hLaNeZero j)).1 (Submodule.subset_span (.inr ⟨j, ?_⟩))
    simp [← Pi.single_smul]
  obtain ⟨β, hβ, hx, hs, hc⟩ := hExistsBeta V hV
  have hBetaSpec := o.canonical2 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at hBetaSpec
  have hl : E.l.sup V.valuation = (V.valuation (M.gen E.X β))⁻¹ ^ 3 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hBetaSpec
  have hPreSpec := valuation_generator_eq_gen_pow o.k o.projectiveIndex hB pre hG.coneGenerators hG.poleDivisor hc
  have hsg := h.top β V hβ
  rw [map_pow, map_inv₀] at hPreSpec
  rw [map_div₀, map_mul, map_pow, hx, one_pow, mul_one, div_eq_mul_inv] at hsg
  refine ⟨by rw [hs, hPreSpec, hl, ← pow_mul, ← pow_mul, Nat.mul_comm],
    by rw [hsg, hPreSpec, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm], fun i hi j => ?_⟩
  have c1 : ∀ a, V.valuation (algebraMap Ω F a) ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (hV a)
  have a1 := valuation_le_on_span (LinearMap.proj j ∘ₗ LinearMap.fst F (Fin ρ → F) F) (V.valuation (G β)) (by
    rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩ <;> simpa [up, hx] using mul_le_of_le_one_right' (c1 _))
    (h.sec β V hβ _ (Finset.mem_image_of_mem _ hi))
  have a2 := (V.valuation_le_one_iff _).2 (twisted_coord_mul_sub_mem o.k o.projectiveIndex hB hP hF hc β (.inl rfl) j)
  rw [map_mul, map_div₀, hx, one_div] at a2
  rw [hs, ← sub_add_sub_cancel _ (i.g.2 * lam β j), ← mul_sub]
  refine V.valuation.map_add_le a1 ?_
  rw [map_mul]
  exact (mul_le_mul_left ((Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.g.2) hi).trans_eq hsg) _).trans
    ((mul_assoc _ _ _).trans_le (mul_le_of_le_one_right' a2))

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
