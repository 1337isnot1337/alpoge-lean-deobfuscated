/- Reading edition
Proves the rational three-dimensional bracket algebra is simple via explicit basis
brackets, shows ideals closed under partial derivatives vanish, and uses these to derive
independence and coupled coordinate isomorphism steps.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps
import P.AdditionalResults.S.StabilizerLieSubalgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

namespace ModularLieProofs

theorem rat3_induction_on_basis (P : (Fin 3 → ℚ) → Prop) (hAdd2 : ∀ p q, P p → P q → P (p + q))
    (hSmul11 : ∀ (t : ℚ) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact hAdd2 _ _ (hAdd2 _ _ (hSmul11 _ _ h0) (hSmul11 _ _ h1)) (hSmul11 _ _ h2)

theorem bracket_zero_right (p : Fin 3 → ℚ) : monoElt p 0 = 0 := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_zero_left (p : Fin 3 → ℚ) : monoElt 0 p = 0 := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e0_e1_eq_e0 : monoElt ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem half_bracket_e0_e2 : (1 / 2 : ℚ) • monoElt ![1, 0, 0] ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem neg_bracket_e2_e1 : (-1 : ℚ) • monoElt ![0, 0, 1] ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e2_e0_scaled : (-1 / 2 : ℚ) • monoElt ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_closed_spans_all (P : (Fin 3 → ℚ) → Prop) (hAdd2 : ∀ p q, P p → P q → P (p + q))
    (hSmul11 : ∀ (t : ℚ) p, P p → P (t • p)) (hMul15 : ∀ r p, P p → P (monoElt r p)) (p : Fin 3 → ℚ)
    (hp : P p) (hNonzero : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply hNonzero; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : ℚ) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact hSmul11 _ _ hp
      · have e : ((p 1)⁻¹ : ℚ) • monoElt ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [monoElt, h1, h2]
        rw [← e]; exact hSmul11 _ _ (hMul15 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : ℚ) • monoElt ![1, 0, 0] (monoElt ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [monoElt]; field_simp
      rw [← e]; exact hSmul11 _ _ (hMul15 _ _ (hMul15 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← bracket_e2_e0_scaled]; exact hSmul11 _ _ (hMul15 _ _ he0)
  have hP001 : P ![0, 0, 1] := by
    rw [← neg_bracket_e2_e1]; exact hSmul11 _ _ (hMul15 _ _ he1)
  exact rat3_induction_on_basis P hAdd2 hSmul11 he0 he1 hP001

theorem sl2_simple_proof : SlTwoIsSimple := by
  intro J hJ hNonzero
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
  rw [eq_top_iff]
  intro q _
  exact bracket_closed_spans_all (· ∈ J) (fun _ _ => J.add_mem) (fun t _ h => J.smul_mem t h) hJ p hp hp0 q

end ModularLieProofs

theorem sl2_simple : SlTwoIsSimple := ModularLieProofs.sl2_simple_proof

end ModularUnlikelyIntersections.I

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

namespace ModularLieProofs

theorem totalDegree_pderiv_lt3 {σ : Type} (b : σ) (Q : MvPolynomial σ ℂ) (h : MvPolynomial.pderiv b Q ≠ 0) :
    (MvPolynomial.pderiv b Q).totalDegree < Q.totalDegree := by
  classical
  have hsup : ∀ m ∈ (MvPolynomial.pderiv b Q).support,
      (m.sum fun _ e => e) + 1 ≤ Q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm' : m + Finsupp.single b 1 ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hm
      rw [h0, zero_mul]
    have := MvPolynomial.le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h
  have h1 : 1 ≤ Q.totalDegree :=
    le_trans (Nat.le_add_left 1 _) (hsup m (MvPolynomial.mem_support_iff.mpr hm))
  have h2 : (MvPolynomial.pderiv b Q).totalDegree ≤ Q.totalDegree - 1 := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m' hm'
    have := hsup m' hm'
    unfold MvPolynomial.totalDegree at this
    omega
  omega

theorem eq_C_coeff_zero_of_pderiv_eq_zero {σ : Type} (Q : MvPolynomial σ ℂ)
    (h : ∀ b, MvPolynomial.pderiv b Q = 0) : Q = MvPolynomial.C (Q.coeff 0) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨b, hb⟩ : ∃ b, m b ≠ 0 := by
      by_contra hh
      apply hm
      ext x
      by_contra hx
      exact hh ⟨x, fun h0 => hx (by rw [h0]; rfl)⟩
    have hle : Finsupp.single b 1 ≤ m := by
      intro x
      by_cases hx : x = b
      · subst hx; simp only [Finsupp.single_eq_same]; omega
      · simp [Ne.symm hx]
    have e := MvPolynomial.coeff_pderiv (i := b) Q (m - Finsupp.single b 1)
    rw [h b, MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (Nat.cast_add_one_ne_zero _)

theorem eq_zero_of_pderiv_closed {σ : Type} (I : Set (MvPolynomial σ ℂ))
    (hd : ∀ Q ∈ I, ∀ b, MvPolynomial.pderiv b Q ∈ I)
    (hc : ∀ c : ℂ, MvPolynomial.C c ∈ I → c = 0) : ∀ Q ∈ I, Q = 0 := by
  intro Q
  induction hdeg : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ d ih =>
    intro hQ
    have hp : ∀ b, MvPolynomial.pderiv b Q = 0 := by
      intro b
      by_contra hNonzero
      exact hNonzero (ih _ (hdeg ▸ totalDegree_pderiv_lt3 b Q hNonzero) _ rfl (hd Q hQ b))
    have e := eq_C_coeff_zero_of_pderiv_eq_zero Q hp
    have hQ' : MvPolynomial.C (Q.coeff 0) ∈ I := e ▸ hQ
    rw [e, hc _ hQ', map_zero]

theorem independence_of_separating_proof (hBase43 : StabilizerIsLieSubalgebra) : IndependenceOfSeparatingFields := by
  intro n X hsurj hN
  classical
  obtain ⟨h0, hAdd2, hSmul11, hClosedOp⟩ := hBase43 n X.α0 X.S0
  have hSep : ∀ a b : X.S0, a ≠ b → ∀ p, ∃ ξ ∈ stabilizingFields X.α0 X.S0, ξ a = 0 ∧ ξ b = p := by
    intro a b hab
    obtain ⟨hXi1, hXi1Mem, hXiVanishes, hXiSeparates⟩ := hN a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    have hXiAZero : hXi1 a = 0 := hXiVanishes
    have hXiBNeZero : hXi1 b ≠ 0 := hXiSeparates
    refine bracket_closed_spans_all (fun q => ∃ ξ ∈ stabilizingFields X.α0 X.S0, ξ a = 0 ∧ ξ b = q) ?_ ?_ ?_ (hXi1 b)
      ⟨hXi1, hXi1Mem, hXiAZero, rfl⟩ hXiBNeZero
    · rintro p q ⟨ξ, hξ, ha, hb⟩ ⟨baseHom2, hMem90, ha', hb'⟩
      exact ⟨ξ + baseHom2, hAdd2 _ hξ _ hMem90, by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨ξ, hξ, ha, hb⟩
      exact ⟨t • ξ, hSmul11 t _ hξ, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨ξ, hξ, ha, hb⟩
      obtain ⟨η, hη, hEval34⟩ := hsurj b.1 b.2 r
      have hEtaB : η b = r := hEval34
      refine ⟨bracketField η ξ, hClosedOp _ hη _ hξ, ?_, ?_⟩
      · simp only [bracketField, ha, bracket_zero_right]
      · simp only [bracketField, hb, hEtaB]
  have hExtend : ∀ (A : Finset X.S0) (b : X.S0), b ∉ A → ∀ p, ∃ ξ ∈ stabilizingFields X.α0 X.S0,
      ξ b = p ∧ ∀ a ∈ A, ξ a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨ξ, hξ, h⟩ := hsurj b.1 b.2 p
      exact ⟨ξ, hξ, h, by simp⟩
    | @insert a A hAbsLe ih =>
      intro b hb
      have hba : b ≠ a := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have hBNotMem : b ∉ A := fun h => hb (Finset.mem_insert_of_mem h)
      have key : ∀ r s, ∃ ξ ∈ stabilizingFields X.α0 X.S0, ξ b = monoElt r s ∧ ∀ x ∈ insert a A, ξ x = 0 := by
        intro r s
        obtain ⟨η, hη, hEval34, hEtaB2⟩ := ih b hBNotMem r
        obtain ⟨ζ, hζ, hZetaA, hZetaB⟩ := hSep a b (Ne.symm hba) s
        refine ⟨bracketField η ζ, hClosedOp _ hη _ hζ, by simp only [bracketField, hEval34, hZetaB], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [bracketField, hZetaA, bracket_zero_right]
        · simp only [bracketField, hEtaB2 x hx, bracket_zero_left]
      refine rat3_induction_on_basis (fun q => ∃ ξ ∈ stabilizingFields X.α0 X.S0, ξ b = q ∧ ∀ x ∈ insert a A, ξ x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨ξ, hξ, hb1, hb2⟩ ⟨baseHom2, hMem90, hB1Prime, hb2'⟩
        exact ⟨ξ + baseHom2, hAdd2 _ hξ _ hMem90, by simp [hb1, hB1Prime],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨ξ, hξ, hb1, hb2⟩
        exact ⟨t • ξ, hSmul11 t _ hξ, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨ξ, hξ, hb1.trans bracket_e0_e1_eq_e0, hb2⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : ℚ) • ξ, hSmul11 _ _ hξ, by rw [Pi.smul_apply, hb1, half_bracket_e0_e2],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨ξ, hξ, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : ℚ) • ξ, hSmul11 _ _ hξ, by rw [Pi.smul_apply, hb1, neg_bracket_e2_e1],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  have hPderiv : ∀ b : X.S0, ∃ ξ ∈ stabilizingFields X.α0 X.S0, shiftDerivation ξ = MvPolynomial.pderiv b := by
    intro b
    obtain ⟨ξ, hξ, hb, hz⟩ := hExtend (Finset.univ.erase b) b (by simp) ![1, 0, 0]
    refine ⟨ξ, hξ, ?_⟩
    apply MvPolynomial.derivation_ext
    intro x
    rw [shiftDerivation, MvPolynomial.mkDerivation_X]
    by_cases hx : x = b
    · subst hx
      rw [hb, MvPolynomial.pderiv_X_self]
      simp [quadraticAtVariable]
    · rw [hz x (by simp [hx]), MvPolynomial.pderiv_X_of_ne hx]
      simp [quadraticAtVariable]
  have hd : ∀ Q ∈ vanishingSet2 X.α0 X.S0, ∀ b, MvPolynomial.pderiv b Q ∈ vanishingSet2 X.α0 X.S0 := by
    intro Q hQ b
    obtain ⟨ξ, hξ, he⟩ := hPderiv b
    rw [← he]
    exact hξ Q hQ
  have hc : ∀ c : ℂ, MvPolynomial.C c ∈ vanishingSet2 X.α0 X.S0 → c = 0 := by
    intro c hc
    have := hc Complex.I (by show (0 : ℝ) < Complex.I.im; simp)
    simpa using this
  intro Q hQ
  exact eq_zero_of_pderiv_closed _ hd hc Q hQ

theorem coupled_isomorphism_proof (hBase43 : StabilizerIsLieSubalgebra) : CoupledCoordinatesIsomorphism := by
  intro n X hsurj i hi k hk _ hSurj
  classical
  obtain ⟨_, hAdd2, hSmul11, hClosedOp⟩ := hBase43 n X.α0 X.S0
  have hsub : ∀ ξ ∈ stabilizingFields X.α0 X.S0, ∀ baseHom2 ∈ stabilizingFields X.α0 X.S0, ξ - baseHom2 ∈ stabilizingFields X.α0 X.S0 := by
    intro ξ hξ baseHom2 hMem90
    have := hAdd2 ξ hξ _ (hSmul11 (-1) baseHom2 hMem90)
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  choose F hFg hFi using fun p => hsurj i hi p
  have key : ∀ ξ ∈ stabilizingFields X.α0 X.S0, F (ξ ⟨i, hi⟩) ⟨k, hk⟩ = ξ ⟨k, hk⟩ := by
    intro ξ hξ
    have hd := hsub _ (hFg (ξ ⟨i, hi⟩)) ξ hξ
    have := hSurj _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun p => F p ⟨k, hk⟩
      map_add' := fun p q => by
        have := key _ (hAdd2 _ (hFg p) _ (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (hSmul11 t _ (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p ⟨k, hk⟩ := fun _ => rfl
  have hLSurj : Function.Surjective L := by
    intro q
    obtain ⟨ξ, hξ, hXiQ⟩ := hsurj k hk q
    exact ⟨ξ ⟨i, hi⟩, by rw [hL, key ξ hξ, hXiQ]⟩
  have hLInj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hLSurj
  have hbij : Function.Bijective L := ⟨hLInj, hLSurj⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p r => ?_, fun ξ hξ => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (hClosedOp _ (hFg p) _ (hFg r))
    simp only [bracketField, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key ξ hξ).symm

end ModularLieProofs

theorem independence_of_separating : IndependenceOfSeparatingFields := ModularLieProofs.independence_of_separating_proof stabilizer_is_lie_subalgebra

theorem coupled_isomorphism : CoupledCoordinatesIsomorphism := ModularLieProofs.coupled_isomorphism_proof stabilizer_is_lie_subalgebra

end ModularUnlikelyIntersections.I
