/- Reading edition
Shows a rational number with small valuation is zero and slope approximations are unique,
then proves slope approximating rationals are unique, have finite degree steps and
vanishing first moment.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open IntermediateField
open scoped NNReal Classical

namespace SlopeUniquenessProof

theorem rational_eq_zero_of_val_lt_one {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [CharZero L] (b : NormalizedPlace L t) (q : ℚ)
    (h : b.1 (q : Ω) < 1) : q = 0 := by
  by_contra hq
  have := b.2.1 (q : L) (Rat.cast_ne_zero.mpr hq)
  rw [map_ratCast] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem valuation_sub_lt_one {Ω : Type} [Field Ω] (v : Valuation Ω ℝ≥0) {x y : Ω} (hx : v x < 1) (hy : v y < 1) :
    v (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem rational_parameter_unique {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : FunctionFieldBase L t) (b : NormalizedPlace L t)
    (τ : Ω) (ρ ρ' : ℚ) (h : IsSlopeApprox b τ ρ) (h' : IsSlopeApprox b τ ρ') : ρ = ρ' := by
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have key : ∀ x : Ω, b.1 (x - ρ) < 1 → b.1 (x - ρ') < 1 → ρ = ρ' := fun x h1 h2 => by
    have := valuation_sub_lt_one b.1 h2 h1
    rw [show x - (ρ' : Ω) - (x - ρ) = ((ρ - ρ' : ℚ) : Ω) by push_cast; ring] at this
    exact sub_eq_zero.mp (rational_eq_zero_of_val_lt_one b _ this)
  rcases b.2.2 with hi | ⟨c, hc⟩
  · exact key _ (h.1 hi) (h'.1 hi)
  · exact key _ (h.2 c hc) (h'.2 c hc)

end SlopeUniquenessProof

set_option maxHeartbeats 2000000 in
open SlopeUniquenessProof in
theorem slope_approx_unique_growth : SlopeUniquenessStep := by
  intro hUniformTheta hGrowth L Ω _ _ _ t hB τ φ hφ
  have hMean := hGrowth.mean L Ω t hB
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine ⟨fun b ρ hρ => rational_parameter_unique hB b τ ρ (φ b) hρ (hφ b), ?_⟩
  obtain ⟨N, -, hs, -⟩ := hMean.level ⟨⊥, inferInstance⟩ {τ}
  have hτ : τ ∈ N.1 := hs _ (by simp)
  have ht : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  obtain ⟨hFinite, π, hsurj, -, hlg, hLogBound, hK⟩ := hMean.slot_optional_label_card_le N
  letI := hFinite
  set tElem : N.1 := ⟨t, ht⟩ with htReal2
  set tauElem : N.1 := ⟨τ, hτ⟩ with hTauEq
  have hnc : ∀ c : L, tElem ≠ algebraMap L N.1 c := fun c h => hB.trans (by
    have : t = algebraMap L Ω c := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_algebraMap c)
  have hTNe : tElem ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨D, hD⟩ := hUniformTheta.valMul2 L N.1 tElem hnc
  set X : Frame L N.1 := ⟨tElem, D, hD⟩ with hX
  have hKX := hK X rfl
  have loc : ∀ b : NormalizedPlace L t, ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.residue4 (π b) tauElem ∧ (m : ℝ) * b.positiveOrderInf N = 1 := by
    intro b
    have hu := (hMean.exists_local_uniformizer_pow_factorization N b).1
    set P := π b with hP
    have bpos : ∀ x : N.1, x ≠ 0 → (0 : ℝ) < b.1 (x : Ω) := fun x hx => by
      have : b.1 (x : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hx (Subtype.ext h))
      exact_mod_cast pos_iff_ne_zero.mpr this
    have hTail12 : ∀ x : N.1, b.1 (x : Ω) < 1 → P.OrderAtLeast3 1 x := fun x h => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have hl := Real.log_neg (bpos x hx) (by exact_mod_cast h)
        have e := hlg b x
        unfold size2 at e
        have : (0 : ℝ) < P.order3 x := by
          by_contra hh; push_neg at hh; nlinarith
        exact_mod_cast (show (0 : ℤ) < P.order3 x by exact_mod_cast this)
    have fin : ∀ (s h : N.1) (K0 : ℤ), s ≠ 0 → tauElem = (algebraMap L N.1 (φ b : L) + h) * (D s / s) → P.OrderAtLeast3 1 h →
        P.OrderAtLeast3 (-K0 - 1) (D s / s) → X.K P = K0 → size2 (b.1 (s : Ω)) = 1 →
        ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.residue4 P tauElem ∧ (m : ℝ) * b.positiveOrderInf N = 1 := by
      intro s h K0 hs0 hsProp hh hw hK0 hls
      refine ⟨P.order3 s, ?_, ?_⟩
      · have hreg : X.residue4 P (h * (D s / s)) = 0 := by
          apply hUniformTheta.basisSpec L N.1 X P
          have := Place5.bounded_mul67 P hUniformTheta.existence3 hh hw
          rw [hK0]; convert this using 1; ring
        have hResidue : X.residue4 P (X.D s / s) = (P.order3 s : L) := hUniformTheta.dualCount L N.1 X P s hs0
        rw [hsProp, add_mul, (hUniformTheta.basisData3 L N.1 X P _ _ 0).1, (hUniformTheta.basisData3 L N.1 X P (D s / s) 0 (φ b : L)).2,
          hreg, add_zero]
        rw [show X.D = D from rfl] at hResidue
        rw [hResidue]; push_cast; ring
      · rw [← hls, hlg b s]
    rcases b.2.2 with hi | ⟨c, hc⟩
    ·
      set s : N.1 := tElem⁻¹ with hDEq13
      have hs0 : s ≠ 0 := inv_ne_zero hTNe
      have hDs : D s / s = -s := by
        rw [hDEq13, Derivation.leibniz_inv, hD, smul_eq_mul, mul_one]
        field_simp
      have hls : size2 (b.1 (s : Ω)) = 1 := by
        rw [hDEq13, show ((tElem⁻¹ : N.1) : Ω) = t⁻¹ from rfl, map_inv₀]
        unfold size2 at hi ⊢
        rw [NNReal.coe_inv, Real.log_inv]; linarith
      set m := P.order3 s with hm
      have hMulScale2 : (m : ℝ) * b.positiveOrderInf N = 1 := by rw [← hls, hlg b s]
      have hKXAt := hKX b
      rw [hi] at hKXAt
      have hKEq8 : X.K P = -m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.positiveOrderInf N = ((-m - 1 : ℤ) : ℝ) * b.positiveOrderInf N := by
          push_cast; rw [hKXAt]; norm_num; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (-tElem * tauElem - algebraMap L N.1 (φ b : L)) (-m - 1) hs0 ?_ ?_ ?_ hKEq8 hls
      · rw [hDs, hDEq13]; field_simp; ring
      · apply hTail12
        have := (hφ b).1 hi
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (Place5.upperTail_iff_of_ne_zero P (neg_ne_zero.mpr hs0)).mpr ?_
        rw [Place5.order_neg10 P hUniformTheta.existence3]; omega
    ·
      set s : N.1 := tElem - algebraMap L N.1 c with hDEq13
      have hs0 : s ≠ 0 := fun h => hnc c (sub_eq_zero.mp h)
      have hDs : D s / s = 1 / s := by
        rw [hDEq13, map_sub, hD, Derivation.map_algebraMap, sub_zero]
      have hls : size2 (b.1 (s : Ω)) = 1 := hc
      set m := P.order3 s with hm
      have hMulScale2 : (m : ℝ) * b.positiveOrderInf N = 1 := by rw [← hls, hlg b s]
      have hbt : 0 ≤ size2 (b.1 t) := by
        have h1 : b.1 (t - algebraMap L Ω c) < 1 := by
          have hp := bpos s hs0
          have : Real.log (b.1 (s : Ω)) = -1 := by unfold size2 at hls; linarith
          have h2 : (b.1 (s : Ω) : ℝ) < 1 := by
            rw [← Real.exp_log hp, this, ← Real.exp_zero, Real.exp_lt_exp]; norm_num
          exact_mod_cast h2
        have h2 : b.1 (algebraMap L Ω c) ≤ 1 := by
          by_cases hc0 : c = 0
          · rw [hc0, map_zero, map_zero]; exact zero_le_one
          · rw [b.2.1 c hc0]
        have h3 : b.1 t ≤ 1 := by
          have := Valuation.map_add b.1 (t - algebraMap L Ω c) (algebraMap L Ω c)
          rw [sub_add_cancel] at this
          exact le_trans this (max_le h1.le h2)
        unfold size2
        have : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h3)
        linarith
      have hKXAt := hKX b
      rw [min_eq_left hbt] at hKXAt
      have hKEq8 : X.K P = m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.positiveOrderInf N = ((m - 1 : ℤ) : ℝ) * b.positiveOrderInf N := by
          push_cast; rw [hKXAt]; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (s * tauElem - algebraMap L N.1 (φ b : L)) (m - 1) hs0 ?_ ?_ ?_ hKEq8 hls
      · rw [hDs]; field_simp; ring
      · apply hTail12
        have := (hφ b).2 c hc
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (Place5.upperTail_iff_of_ne_zero P (one_div_ne_zero hs0)).mpr ?_
        rw [one_div, Place5.valuation_order_inv P hUniformTheta.existence3 hs0]; omega
  choose m hm using loc
  set sectionMap := Function.surjInv hsurj with hbData
  set r : Place5 L N.1 → ℚ := fun P => φ (sectionMap P) * m (sectionMap P) with hr
  have hres : ∀ P, (r P : L) = X.residue4 P tauElem := fun P => by
    have e := (hm (sectionMap P)).1
    rw [Function.surjInv_eq hsurj P] at e
    exact e
  have hRComp : ∀ b, r (π b) = φ b * m b := fun b =>
    Rat.cast_injective ((hres (π b)).trans (hm b).1.symm)
  have hPhiEq : ∀ b, (φ b : ℝ) = (r (π b) : ℝ) * b.positiveOrderInf N := fun b => by
    rw [hRComp b]; push_cast; rw [mul_assoc, (hm b).2, mul_one]
  obtain ⟨S, hS0, hSumZero⟩ := hUniformTheta.normFull L N.1 X tauElem
  have supp : ∀ P, (fun P => (r P : ℝ)) P ≠ 0 → P ∈ S := fun P hP => by
    by_contra hPIn
    apply hP
    have := hS0 P hPIn
    rw [← hres P] at this
    simp only [Rat.cast_eq_zero] at this ⊢
    exact this
  set ψ : Place5 L N.1 →₀ ℝ := Finsupp.onFinset S (fun P => (r P : ℝ)) supp with hψ
  have hPhiFun : (fun b => (φ b : ℝ)) = fun b => ψ (π b) * b.positiveOrderInf N := funext fun b => by
    rw [hψ, Finsupp.onFinset_apply, hPhiEq b]
  rw [hPhiFun]
  refine ⟨(hLogBound ψ).1, ?_⟩
  rw [(hLogBound ψ).2, hψ, Finsupp.onFinset_sum _ (fun _ => rfl)]
  have hRSumZero : ((∑ P ∈ S, r P : ℚ) : L) = 0 := by
    rw [Rat.cast_sum, Finset.sum_congr rfl (fun P _ => hres P)]
    exact hSumZero
  have h0 : ∑ P ∈ S, r P = 0 := by exact_mod_cast hRSumZero
  rw [show ∑ P ∈ S, (r P : ℝ) = ((∑ P ∈ S, r P : ℚ) : ℝ) by push_cast; rfl, h0]
  simp

end ArithmeticCore.ValuedFunctionFields.Conjugation
