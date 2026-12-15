/- Reading edition
Transfers a valuation inequality on torsion coordinates through a change of variables to a
congruence involving the special automorphism at j equal to 0 or 1728.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace TorsionInertia2

private lemma valuation_two_three_of_twelve_eq_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have hValProdOne : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [hValProdOne] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma map_point_base_change {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (curve4 : WeierstrassCurve L) (P : curve4.toAffine.Point) :
    (Affine.Point.map (W' := curve4) (Algebra.ofId L L')
      (P : (curve4.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (curve4.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma x_rep_eq_of_apply_zero_eq {K : Type} [Field K] {W : WeierstrassCurve K}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some hP' =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some hQ' =>
      simp only [Affine.Point.xRep_some] at h ⊢
      simpa using h

lemma special_j_x_congr_of_variable_change {L : Type} [Field L] [NumberField L] (curve4 : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : curve4.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (hCases : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L curve4.c₄ ^ 3 = w.valuation L curve4.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L curve4.c₆ ^ 2 = w.valuation L curve4.Δ))
    (h12 : w.valuation L 12 = 1) (hTNe12 : T ≠ 0) (hXNeOne : T.xRep 0 ≠ 1)
    (hGaloisAct : l • T ≠ 0)
    (hDataZ : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * curve4.b₂) ^ 6 <
      w.valuation L curve4.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • curve4.baseChange L').toAffine.Point ≃+ (curve4.baseChange L').toAffine.Point)
      (T' : (C • curve4.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • curve4.baseChange L' = specialJFamily j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - specialJAutomorphismX j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he hTZero hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := valuation_two_three_of_twelve_eq_one w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • curve4.baseChange L').b₂ = 0 := by
    rw [hC]; unfold specialJFamily; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (curve4.baseChange L').b₂ = algebraMap L L' curve4.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' curve4.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have hTPrimeNe : T' ≠ 0 := by
    rintro rfl
    apply hXNeOne
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set mappedTorsion : (curve4.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := curve4) (Algebra.ofId L L') (T : (curve4.baseChange L).toAffine.Point) with hTLe4
  have hMapEqZero : ∀ P : (curve4.baseChange L).toAffine.Point,
      Affine.Point.map (W' := curve4) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := curve4) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have hMappedTNe : mappedTorsion ≠ 0 := fun h => hTNe12 (hMapEqZero _ h)
  have hEpsilonTNe : ε T' ≠ 0 := by
    intro h; apply hTPrimeNe; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = mappedTorsion.xRep := by
    apply x_rep_eq_of_apply_zero_eq hEpsilonTNe hMappedTNe
    rw [hT', hTLe4, map_point_base_change]
  have hPointEqOrNeg := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have hlTMap : l • mappedTorsion = Affine.Point.map (W' := curve4) (Algebra.ofId L L')
      ((l • T : curve4.toAffine.Point) : (curve4.baseChange L).toAffine.Point) := by
    rw [hTLe4]
    exact (map_nsmul (Affine.Point.map (W' := curve4) (Algebra.ofId L L')) l
      (T : (curve4.baseChange L).toAffine.Point)).symm
  have hMapEqOrNeg : ε (l • T') = l • mappedTorsion ∨ ε (l • T') = -(l • mappedTorsion) := by
    rw [map_nsmul]
    rcases hPointEqOrNeg with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have hlMappedTNe : l • mappedTorsion ≠ 0 := by
    rw [hlTMap]; intro h; exact hGaloisAct (hMapEqZero _ h)
  have hlTPrimeNe : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at hMapEqOrNeg
    rcases hMapEqOrNeg with h' | h'
    · exact hlMappedTNe h'.symm
    · exact hlMappedTNe (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • mappedTorsion).xRep := by
      rcases hMapEqOrNeg with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, hlTMap, map_point_base_change]
  have e1 := hε _ hlTPrimeNe
  have e2 := hε _ hTPrimeNe
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [hTZero, hx, one_pow]
  have hValSix : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have hValSixExt : w'.valuation L' 6 = 1 := by
    have := hv' 6 hValSix; rwa [map_ofNat] at this
  have hValTwelve : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have hValUPow : w'.valuation L' (C.u : L') ^ 12 = w.valuation L curve4.Δ ^ e := by
    rcases hCases with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have hC4Eq : (C • curve4.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold specialJFamily; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at hC4Eq
      have hC4BaseChange : (curve4.baseChange L').c₄ = algebraMap L L' curve4.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [hC4BaseChange] at hC4Eq
      have key : algebraMap L L' curve4.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * hC4Eq - algebraMap L L' curve4.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [hTZero, map_mul, map_pow, map_pow, hValSixExt, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have hC6Eq : (C • curve4.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold specialJFamily; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at hC6Eq
      have hC6BaseChange : (curve4.baseChange L').c₆ = algebraMap L L' curve4.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [hC6BaseChange] at hC6Eq
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' curve4.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have hUnitPow : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * hC6Eq - algebraMap L L' curve4.c₆ * hUnitPow
      have := congrArg (w'.valuation L') key
      rw [hTZero, map_mul, map_pow, map_pow, hValSixExt, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have hActionX : specialJAutomorphismX j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases hCases with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [specialJAutomorphismX]
  rw [hActionX]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with hqDef
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * curve4.b₂) := by
    simp only [hqDef, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have hValEq := congrArg (w'.valuation L') hq
  rw [hTZero, map_mul, map_mul, map_pow, hValTwelve, one_mul] at hValEq
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * curve4.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, hValUPow]
    exact pow_lt_pow_left₀ hDataZ zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [hValEq] at this
  exact absurd hlt (not_lt.mpr this)


end TorsionInertia2

end ArithmeticResults
