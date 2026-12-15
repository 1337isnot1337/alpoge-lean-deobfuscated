/- Reading edition
Constructs a valuation extending b by taking the infimal size of constants scaling an
element into a valuation ring, proving it multiplicative and ultrametric using density of
the value group.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace valuation_extension_exists2

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem exists_valuation_between (hAlgClosed5 : IsAlgClosed Ω) (hs : ∃ c : Ω, c ≠ 0 ∧ b c < 1) (r s : ℝ≥0) (h : r < s) :
    ∃ c : Ω, r < b c ∧ b c < s := by
  obtain ⟨t, hTLower, hTUpper⟩ := hs
  have hs0 : 0 < s := zero_le.trans_lt h
  have hbt : 0 < b t := pos_iff_ne_zero.2 ((map_ne_zero b).2 hTLower)
  rcases eq_zero_or_pos r with rfl | hr
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs0 hTUpper
    exact ⟨t ^ n, by rw [map_pow]; exact pow_pos hbt n, by rwa [map_pow]⟩
  · have hq : r / s < 1 := (div_lt_iff₀ hs0).2 (by rwa [one_mul])
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hbt hq
    have hnNeZero : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      exact lt_asymm hn hTUpper
    obtain ⟨ρ, hρ⟩ := @IsAlgClosed.exists_pow_nat_eq Ω _ hAlgClosed5 t n (Nat.pos_of_ne_zero hnNeZero)
    have hb : b ρ ^ n = b t := by rw [← map_pow, hρ]
    have h1 : r / s < b ρ := lt_of_pow_lt_pow_left₀ n zero_le (hb ▸ hn)
    have h2 : b ρ < 1 := (pow_lt_one_iff_of_nonneg zero_le hnNeZero).1 (hb ▸ hTUpper)
    have hBRhoPos : 0 < b ρ := zero_le.trans_lt h1
    have hu : 1 < (b ρ)⁻¹ := (one_lt_inv₀ hBRhoPos).2 h2
    obtain ⟨m, hm1, hZpowUpper⟩ := NNReal.exists_mem_Ico_zpow hr.ne' hu
    refine ⟨ρ⁻¹ ^ (m + 1), ?_, ?_⟩
    · rw [map_zpow₀, map_inv₀]; exact hZpowUpper
    · rw [map_zpow₀, map_inv₀, zpow_add_one₀ (inv_ne_zero hBRhoPos.ne')]
      calc (b ρ)⁻¹ ^ m * (b ρ)⁻¹ ≤ r * (b ρ)⁻¹ := mul_le_mul_of_nonneg_right hm1 zero_le
        _ < s := by rw [mul_inv_lt_iff₀ hBRhoPos, mul_comm]; exact (div_lt_iff₀ hs0).1 h1

def sizeBounds (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : Set ℝ≥0 :=
  {x | ∃ c : Ω, c ≠ 0 ∧ b c = x ∧ f / algebraMap Ω F c ∈ V}

def size (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : ℝ≥0 := sInf (sizeBounds b V f)

theorem size_le_of_div_mem {V : ValuationSubring F} {f : F} {c : Ω} (hc : c ≠ 0)
    (hf : f / algebraMap Ω F c ∈ V) : size b V f ≤ b c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, hc, rfl, hf⟩

theorem size_bounds_nonempty {V : ValuationSubring F} (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) (f : F) :
    (sizeBounds b V f).Nonempty := by
  obtain ⟨c, hc, h⟩ := hF f
  refine ⟨b c⁻¹, c⁻¹, inv_ne_zero hc, rfl, ?_⟩
  rwa [map_inv₀, div_inv_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]

section

variable {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1)
  (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V)
  (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s)

omit [Field F] [Algebra Ω F] in
theorem le_of_forall_lt_imp_le (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s) {x y : ℝ≥0}
    (h : ∀ c : Ω, x < b c → y ≤ b c) : y ≤ x := by
  by_contra hxy
  obtain ⟨c, h1, h2⟩ := hd x y (not_le.1 hxy)
  exact absurd (h c h1) (not_le.2 h2)

include hV in
theorem mono {f : F} {c c' : Ω} (hc : c ≠ 0) (hc' : c' ≠ 0) (hf : f / algebraMap Ω F c ∈ V)
    (h : b c ≤ b c') : f / algebraMap Ω F c' ∈ V := by
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  have hA' : algebraMap Ω F c' ≠ 0 := (map_ne_zero _).2 hc'
  have h1 : algebraMap Ω F (c / c') ∈ V := (hV _).2 (by
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc'))]; exact h)
  have e : f / algebraMap Ω F c' = f / algebraMap Ω F c * algebraMap Ω F (c / c') := by
    rw [map_div₀]; field_simp
  rw [e]; exact mul_mem hf h1

include hV hF in
theorem div_scalar_mem_of_size_lt {f : F} {c : Ω} (h : size b V f < b c) : f / algebraMap Ω F c ∈ V := by
  obtain ⟨x, ⟨d, hdNe7, rfl, hfd⟩, hx⟩ := exists_lt_of_csInf_lt (size_bounds_nonempty hF f) h
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hx
  exact mono hV hdNe7 hc hfd hx.le

theorem scalar_div_mem_of_lt_size {f : F} {c : Ω} (hc : c ≠ 0) (h : b c < size b V f) :
    algebraMap Ω F c / f ∈ V := by
  rcases V.mem_or_inv_mem (f / algebraMap Ω F c) with h' | h'
  · exact absurd (size_le_of_div_mem hc h') (not_le.2 h)
  · rwa [inv_div] at h'

include hV hF hd in
theorem size_algebraMap (a : Ω) : size b V (algebraMap Ω F a) = b a := by
  apply le_antisymm
  · refine le_of_forall_lt_imp_le hd fun c hc => ?_
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine size_le_of_div_mem hc0 ?_
    rw [← map_div₀]
    refine (hV _).2 ?_
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0))]
    exact hc.le
  · refine le_csInf (size_bounds_nonempty hF _) fun x ⟨d, hdNe7, hx, hm⟩ => ?_
    rw [← hx]
    rw [← map_div₀, hV, map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hdNe7))] at hm
    exact hm

include hV hF hd in
theorem size_zero2 : size b V (0 : F) = 0 := by
  simpa using size_algebraMap hV hF hd (0 : Ω)

include hV hF hd in
theorem size_add_le_max (f g : F) : size b V (f + g) ≤ max (size b V f) (size b V g) :=
  le_of_forall_lt_imp_le hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine size_le_of_div_mem hc0 ?_
    rw [add_div]
    exact add_mem (div_scalar_mem_of_size_lt hV hF (lt_of_le_of_lt (le_max_left _ _) hc))
      (div_scalar_mem_of_size_lt hV hF (lt_of_le_of_lt (le_max_right _ _) hc))

include hV hF hd in
theorem size_mul_le2 (f g : F) : size b V (f * g) ≤ size b V f * size b V g :=
  le_of_forall_lt_imp_le hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hpc : 0 < b c := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0)
    obtain ⟨c1, h1, h2⟩ : ∃ c1 : Ω, size b V f < b c1 ∧ b c1 * size b V g < b c := by
      rcases eq_zero_or_pos (size b V g) with h0 | h0
      · obtain ⟨c1, h1, -⟩ := hd (size b V f) (size b V f + 1) (lt_add_one _)
        exact ⟨c1, h1, by rw [h0, mul_zero]; exact hpc⟩
      · obtain ⟨c1, h1, h2⟩ := hd (size b V f) (b c / size b V g) (by rwa [lt_div_iff₀ h0])
        exact ⟨c1, h1, by rwa [lt_div_iff₀ h0] at h2⟩
    have hc1 : c1 ≠ 0 := by
      rintro rfl
      simp at h1
    have hp1 : 0 < b c1 := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc1)
    have h3 : size b V g < b (c / c1) := by
      rw [map_div₀, lt_div_iff₀ hp1, mul_comm]; exact h2
    have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
    have hA1 : algebraMap Ω F c1 ≠ 0 := (map_ne_zero _).2 hc1
    have e : f * g / algebraMap Ω F c =
        f / algebraMap Ω F c1 * (g / algebraMap Ω F (c / c1)) := by
      rw [map_div₀]; field_simp
    refine size_le_of_div_mem hc0 ?_
    rw [e]
    exact mul_mem (div_scalar_mem_of_size_lt hV hF h1) (div_scalar_mem_of_size_lt hV hF h3)

include hV hF hd in
theorem le_size_mul (f g : F) : size b V f * size b V g ≤ size b V (f * g) := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [size_zero2 hV hF hd, zero_mul]; exact zero_le
  refine le_of_forall_lt_imp_le hd fun c hc => ?_
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hfg := div_scalar_mem_of_size_lt hV hF hc
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hg0 : 0 < size b V g := by
    rcases eq_zero_or_pos (size b V g) with h0 | h0
    · rw [h0, mul_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    · exact h0
  obtain ⟨d, hDivLtD, hDLtSize⟩ := hd (b c / size b V g) (size b V f) (by rwa [div_lt_iff₀ hg0])
  have hdNe7 : d ≠ 0 := by
    rintro rfl
    simp at hDivLtD
  have hpd : 0 < b d := pos_iff_ne_zero.2 ((map_ne_zero b).2 hdNe7)
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
  have hMapDNeZero : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 hdNe7
  have e : g / algebraMap Ω F (c / d) =
      f * g / algebraMap Ω F c * (algebraMap Ω F d / f) := by
    rw [map_div₀]; field_simp
  have hm : g / algebraMap Ω F (c / d) ∈ V := by
    rw [e]; exact mul_mem hfg (scalar_div_mem_of_lt_size hdNe7 hDLtSize)
  have h4 := size_le_of_div_mem (b := b) (div_ne_zero hc0 hdNe7) hm
  rw [map_div₀, le_div_iff₀ hpd] at h4
  rw [div_lt_iff₀ hg0] at hDivLtD
  exact absurd (lt_of_lt_of_le hDivLtD (by rw [mul_comm]; exact h4)) (lt_irrefl _)

def val : Valuation F ℝ≥0 where
  toFun := size b V
  map_zero' := size_zero2 hV hF hd
  map_one' := by simpa using size_algebraMap hV hF hd (1 : Ω)
  map_mul' f g := le_antisymm (size_mul_le2 hV hF hd f g) (le_size_mul hV hF hd f g)
  map_add_le_max' := size_add_le_max hV hF hd

end

end valuation_extension_exists2

theorem valuation_extension_exists2 : ValuationExtensionReduction := by
  intro _
  unfold ValuationExtensionExists4 holdsForResidueSettings
  intro L Ω F _ _ _ _ _ b hb V hV hF
  have hd := valuation_extension_exists2.exists_valuation_between (b := b) hb.closed hb.small
  refine ⟨valuation_extension_exists2.val hV hF hd, fun c => valuation_extension_exists2.size_algebraMap hV hF hd c, fun f => ⟨?_, ?_⟩⟩
  · intro h
    change valuation_extension_exists2.size b V f < 1 at h
    have := valuation_extension_exists2.div_scalar_mem_of_size_lt hV hF (f := f) (c := (1 : Ω)) (by simpa using h)
    simpa using this
  · intro h
    change valuation_extension_exists2.size b V f ≤ 1
    exact (valuation_extension_exists2.size_le_of_div_mem (b := b) (c := (1 : Ω)) one_ne_zero (by simpa using h)).trans
      (by simp)

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
