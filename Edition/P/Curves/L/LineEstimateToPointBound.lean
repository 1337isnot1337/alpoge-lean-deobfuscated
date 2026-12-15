/- Reading edition
Uses a coefficient estimate along rational lines through points with distinct coordinates
α to derive a local point bound of size m·diffHeight(α) + [F:ℚ]·log κ, then packages the
implication.
-/

import P.Curves.B.BoundedDegreeParameterFramework
import P.Curves.G.GenusZeroModelsFromLineHeights

noncomputable section
namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open Polynomial IntermediateField KaehlerDifferential NumberField Height MilnorWood2 Module
open SmoothCurveData.MainAssembly SmoothCurveData.MainAssembly.Evaluation8

private theorem HasBoundedRatioWitnesses.move {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {m M N : ℕ} {s t T d : K}
    (h : HasBoundedRatioWitnesses σ m M N s t) (hd : d ≠ 0) (hDerivEq31 : D F K t = d • D F K T) : HasBoundedRatioWitnesses σ m M N (s * d ^ m) T := by
  classical
  obtain ⟨Z, hZCard, hs, hχ⟩ := h
  refine ⟨Z.image fun z => (z.1, z.2 * d), Finset.card_image_le.trans hZCard, fun w hw => ?_, fun χ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨by rw [(hs z hz).1, hDerivEq31, smul_smul], mul_ne_zero (hs z hz).2.1 hd, (hs z hz).2.2⟩
  · obtain ⟨z, hz, le⟩ := hχ χ
    refine ⟨_, Finset.mem_image_of_mem _ hz, le_of_eq_of_le ?_ le⟩
    have := (hs z hz).2.1
    congr 2
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp

private theorem point_bound_of_line_estimate (b : WeightedCopyFamily.BaseIngredients) {F : Type} [Field F] [NumberField F] {C : SmoothCurveData F} {x : C.RationalPoint2}
    {n m M N κ : ℕ} (hκ : 0 < κ) (line : ∀ (σ : F →+* ℂ) (T s : C.field) (n e : ℕ) (β : Fin n → F) (p : F[X]) (R : ℝ),
      Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
      s * (∏ j, (1 - algebraMap F _ (β j) * T)) ^ e = aeval T p → HasBoundedRatioWitnesses σ m M N s T → ‖σ (p.coeff 0)‖ ≤ κ * R ^ m)
    {y : Fin n → C.X} {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ localRing2 x.centre2) (hy : ∀ l, VanishesAt2 (y l) (U - algebraMap F _ (α l))) :
    SectionLogSumBound x (Set.range y) m M N (m * diffHeight2 α + finrank ℚ F * Real.log κ) := by
  obtain ⟨e, he, hEBound, hp, -, ht⟩ := exists_point_valuation_equiv b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.centre2).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.centre2).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have hBaseFact := valuation_inv_lt_one_of_not_mem3 h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := eq_top_of_mem hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at hBaseFact hT hg hβ
  have hValLeOne := (ValuationSubring.valuation_le_one_iff _ _).1 hBaseFact.le
  obtain ⟨inj, -⟩ := (b.parameter_and_mass_invariance F C m).2 T hT
  have lt := (hEBound _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, hDerivEq31⟩ := exists_derivative_coeff hg hW hValLeOne ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, hValLt22⟩ := (par T).1 ((hEBound _ _).2 hBaseFact)
    exact not_valuation_lt_one_of_derivative_ratio hg hW hm inj.1 lt ((he _ _).2 hc) hValLt22 hDerivEq31 (by simpa using hε)
  have eq (s : C.field) : s • power2 F m (D F _ t) = (s * d ^ m) • power2 F m (D F _ T) := by
    rw [hDerivEq31, pow_smul2, mul_smul]
  have key {s a} (h : PluriformTangentCondition x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, hScaledEvalEq⟩ := exists_pow_mem (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW hWProp => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuation_mul_lt_one8 (aeval_mem hW hWProp _) (valuation_mul_lt_one8 hWProp ((hEBound _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, hValLt22⟩ := exists_coeff_pluriform hg hW hWProp
          (by rwa [show ((e z).1 : Set C.field) = localRing2 z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans hValLt22) ▸ hc)
    exact ⟨p, N, hScaledEvalEq, coeff_zero_eq_of_valuation_lt_one hW hBaseFact hScaledEvalEq (valuation_mul_pow_sub_lt_one hW ((hEBound _ _).1 h.2.1) hε m)⟩
  have d0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, hValLt22⟩ := (par T).1 ((hEBound _ _).2 hBaseFact)
    exact not_valuation_lt_one_of_derivative_ratio hg hW hm inj.1 lt ((he _ _).2 hc) hValLt22 hDerivEq31 (by simp)
  have hKappaNe : (κ : F) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  have hKappaPos : (0 : ℝ) < κ := Nat.cast_pos.2 hκ
  have hPlaceKappa (v : InfinitePlace F) : v κ = κ := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  have main := (sum_log_le_logHeight (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2)) (a := fun v => a v / κ) (m := m)
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨div_ne_zero (hs v).1.2.2 hKappaNe, abs_le_sup_scaled_differences_pow hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, abs_le_sup_scaled_differences_pow hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · have h2 : ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) =
        ∑ v : InfinitePlace F, v.mult * Real.log (v (a v / κ)) + finrank ℚ F * Real.log κ := by
      rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_div₀, hPlaceKappa, Real.log_div (InfinitePlace.pos_iff.2 (hs v).1.2.2).ne' hKappaPos.ne']
      ring
    rw [h2, add_right_comm]
    exact add_le_add_left main _
  · obtain ⟨p, N', hScaledEvalEq, e0⟩ := key (hs v).1
    have := line v.embedding T _ n N' _ p R hT hg hR (fun l => (v.norm_embedding_eq _).trans_le (le l))
      (by rw [← hScaledEvalEq]; simp [den, map_prod]) (((hs v).2 _ v.mk_embedding).move d0 hDerivEq31)
    rw [v.norm_embedding_eq, e0] at this
    change v (a v / κ * ε ^ m) ≤ _
    rwa [div_mul_eq_mul_div, map_div₀, hPlaceKappa, div_le_iff₀' hKappaPos]
  · obtain ⟨p, N, hScaledEvalEq, e0⟩ := key (hs' v).1
    rw [← e0]
    exact coeff_zero_le_pow hT hg v.add_le hR le hScaledEvalEq inj.1 (by rw [← eq]; exact (hs' v).2)

theorem line_estimate_implies_point_bound : CopyFamilyHypotheses → RationalCoefficientBound → GenusZeroSectionBound := by
  intro hK line n hn m M N hm
  have b := hK.toBaseIngredients
  obtain ⟨c, hc1, hc⟩ := line m M N
  have ne : (⟨1, hn⟩ : Fin n) ≠ ⟨0, two_pos.trans_le hn⟩ := by simp
  refine ⟨Real.log (⌈c⌉₊ : ℕ), fun F E _ _ _ _ _ P σ h g hh => ?_⟩
  obtain ⟨u, f, hf⟩ := ((b.genus_zero_monic_model F).1 P).1.1 g
  obtain ⟨U, α, e, inj, hU, hx, hy⟩ := exists_split_generator b σ hf
  have le := hh.1 E u f n α hf e
  intro t s a s' a' h1 h2 h3 h4
  rw [σ.divisor] at h2 h3
  refine (point_bound_of_line_estimate b (κ := ⌈c⌉₊) (Nat.ceil_pos.2 (by linarith)) (fun ρ T s n e β p R hAdjointPairs hEigenZero hProjAnnih hWeightedLe hDiffMemSpan hCardRootsLe =>
    (hc E _ (b.words' E σ.C).1 ρ T s n e β p R hAdjointPairs hEigenZero hProjAnnih hWeightedLe hDiffMemSpan hCardRootsLe).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)))
    (inj.ne ne) hm hU hx hy t s a s' a' h1 h2 h3 h4).trans ?_
  have := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) m)
  linarith

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
