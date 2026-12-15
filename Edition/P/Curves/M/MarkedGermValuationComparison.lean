/- Reading edition
Compares smallness of valuations on a model with smallness after the residue map for
marked germs, proves such germ subalgebras are unique, and assembles the resulting
proposition.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace marked_germ_assembly

variable {M : ImportedModel} {Γ : RelativeHeightBounds M}

theorem mem_V_of_germ {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : IsComponentGerm Γ Q A) {x : M.K}
    (hx : x ∈ A) : x ∈ Γ.V :=
  hA.le hx

theorem rho_mem_of_mem2 {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} (hA : IsComponentGerm Γ Q A) (x : Γ.V)
    (hx : x.1 ∈ A) : Γ.ρ x ∈ Q := by
  have : Γ.ρ x ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨x, hx, rfl⟩
  exact this

theorem valuation_lt_one_of_rho_lt {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : IsComponentGerm Γ Q A) (hW : InvClosedOnUnits W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hq : Q.valuation (Γ.ρ x) < 1) : W.valuation x.1 < 1 := by
  rcases lt_or_eq_of_le ((W.valuation_le_one_iff x.1).2 (hW.1 hx)) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by rintro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : x.1⁻¹ ∈ A := hW.2 x.1 hx h
    have hxV : x.1⁻¹ ∈ Γ.V := mem_V_of_germ hA hinv
    have h1 : Γ.ρ x * Γ.ρ ⟨x.1⁻¹, hxV⟩ = 1 := by
      rw [← map_mul]
      have : x * ⟨x.1⁻¹, hxV⟩ = 1 := Subtype.ext (by simp [hx0])
      rw [this, map_one]
    have hmem : Γ.ρ ⟨x.1⁻¹, hxV⟩ ∈ Q := rho_mem_of_mem2 hA ⟨x.1⁻¹, hxV⟩ hinv
    have h2 := (Q.valuation_le_one_iff _).2 hmem
    have h3 := congrArg Q.valuation h1
    rw [map_mul, map_one] at h3
    have : Q.valuation (Γ.ρ x) * Q.valuation (Γ.ρ ⟨x.1⁻¹, hxV⟩) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hq
    rw [h3] at this
    exact lt_irrefl _ this

theorem rho_lt_one_of_valuation_lt {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K} {W : ValuationSubring M.K}
    (hA : IsComponentGerm Γ Q A) (hW : InvClosedOnUnits W (A : Set M.K)) (x : Γ.V) (hx : x.1 ∈ A)
    (hw : W.valuation x.1 < 1) : Q.valuation (Γ.ρ x) < 1 := by
  have hmem : Γ.ρ x ∈ Q := rho_mem_of_mem2 hA x hx
  rcases lt_or_eq_of_le ((Q.valuation_le_one_iff _).2 hmem) with h | h
  · exact h
  · exfalso
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have : x = 0 := Subtype.ext h0
      rw [this, map_zero, map_zero] at h; exact zero_ne_one h
    have hinv := hA.unit x hx h
    have hInvLe16 : W.valuation x.1⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 (hW.1 hinv)
    have h3 : W.valuation x.1 * W.valuation x.1⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have : W.valuation x.1 * W.valuation x.1⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hInvLe16) hw
    rw [h3] at this
    exact lt_irrefl _ this

theorem germ_subalgebra_unique (hData28 : CurveArithmeticPrerequisites) {Q : ValuationSubring Γ.L} {A A' : Subalgebra M.O M.K}
    (hA : IsComponentGerm Γ Q A) (hA' : IsComponentGerm Γ Q A') : A = A' := by
  obtain ⟨-, hTraceBound, -, hTraceEst⟩ := hData28.hEstimates3 M.K Γ.L Γ.V Γ.ρ Q Γ.surjective_to_field
  have dom : ∀ A : Subalgebra M.O M.K, IsComponentGerm Γ Q A → InvClosedOnUnits hTraceBound (A : Set M.K) := by
    intro A hA
    refine ⟨fun x hx => ?_, fun x hx h => ?_⟩
    · exact (hTraceEst ⟨x, mem_V_of_germ hA hx⟩).1.2 (rho_mem_of_mem2 hA ⟨x, mem_V_of_germ hA hx⟩ hx)
    · exact hA.unit ⟨x, mem_V_of_germ hA hx⟩ hx ((hTraceEst ⟨x, mem_V_of_germ hA hx⟩).2.1 h)
  exact (hData28.hFiniteAux3 M Γ Γ Q Q A A' hA hA').1 hTraceBound (dom A hA) (dom A' hA')

end marked_germ_assembly

theorem marked_germ_assembly : ModelComparisonOfConstruction := by
  classical
  intro hData28 hLargeBound hTLeG hTop M Γ P₀ T B hO y hy
  have hAdmissible : ShiftChainCondition M.toImportedCharts T := fun c hc => by
    obtain ⟨J, hBound, hu⟩ := hO.components2 c hc
    exact ⟨J, fun f hf P hP => hBound f hf P (Set.mem_insert_of_mem _ hP), hu⟩
  have hTOver : ∀ P ∈ T, Over M.F P ∧ P ≠ ⊤ := fun P hP =>
    hO.place P (Set.mem_insert_of_mem _ hP)
  have hTNe : ∀ P ∈ T, P ≠ P₀ := fun P hP h => hO.off (h ▸ hP)
  obtain ⟨e, heB, hValLt2, hValOne2⟩ :
      ∃ e ∈ B, (∀ P ∈ T, P.valuation e < 1) ∧ Γ.V.valuation e = 1 := by
    set D := Algebra.adjoin M.F (B : Set M.K) with hDDef
    have hD := hO.generic2
    have := hD.fraction
    have hDSubP : ∀ P : ValuationSubring M.K, P ≠ P₀ → Over M.F P → ∀ x ∈ D, x ∈ P := by
      intro P hP hF x hx
      let S : Subalgebra M.F M.K := { P.toSubring with algebraMap_mem' := hF }
      have hle : D ≤ S := Algebra.adjoin_le (fun f hf => ((hO.mem f).1 hf).2 P hP hF)
      exact hle hx
    have hd : ∀ P ∈ T, ∃ d ∈ D, d ≠ 0 ∧ P.valuation d < 1 := by
      intro P hP
      obtain ⟨hF, hPNeTop⟩ := hTOver P hP
      obtain ⟨x, hx⟩ : ∃ x, x ∉ P := by
        by_contra hc; exact hPNeTop (eq_top_iff.2 fun x _ => not_not.1 fun h => hc ⟨x, h⟩)
      obtain ⟨d1, d2, hD2Mem, hxd⟩ := IsFractionRing.div_surjective (A := D) x
      have e1 : algebraMap D M.K d1 = (d1 : M.K) := rfl
      have e2 : algebraMap D M.K d2 = (d2 : M.K) := rfl
      rw [e1, e2] at hxd
      have hD2Ne : (d2 : M.K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hD2Mem (Subtype.ext h0)
      refine ⟨d2, d2.2, hD2Ne, ?_⟩
      by_contra hControl4
      have h1 : P.valuation (d2 : M.K) = 1 :=
        le_antisymm ((P.valuation_le_one_iff _).2 (hDSubP P (hTNe P hP) hF _ d2.2)) (not_lt.1 hControl4)
      have h2 : P.valuation (d1 : M.K) ≤ 1 :=
        (P.valuation_le_one_iff _).2 (hDSubP P (hTNe P hP) hF _ d1.2)
      have h3 : (d1 : M.K) = x * d2 := by rw [← hxd]; field_simp
      rw [h3, map_mul, h1, mul_one] at h2
      exact hx ((P.valuation_le_one_iff _).1 h2)
    choose! d hMem151 hNe56 hWeightEq using hd
    have hT := hO.finite
    set e0 := ∏ P ∈ hT.toFinset, d P with he0
    have heZeroMem : e0 ∈ D := Subalgebra.prod_mem _ fun P hP => hMem151 P (hT.mem_toFinset.1 hP)
    have heNeZero2 : e0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun P hP => hNe56 P (hT.mem_toFinset.1 hP)
    have heZeroValLtOne : ∀ P ∈ T, P.valuation e0 < 1 := by
      intro P hP
      rw [he0, map_prod, ← Finset.mul_prod_erase _ _ (hT.mem_toFinset.2 hP)]
      refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun P' hP' => ?_))
        (hWeightEq P hP)
      exact (P.valuation_le_one_iff _).2 (hDSubP P (hTNe P hP) (hTOver P hP).1 _
        (hMem151 P' (hT.mem_toFinset.1 (Finset.mem_of_mem_erase hP'))))
    obtain ⟨-, -, hgen, -⟩ := hData28.hFiniteness2 M Γ
    obtain ⟨a, ha⟩ := hgen e0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at ha
      exact heNeZero2 ((Valuation.zero_iff _).1 ha)
    have hValOne : Γ.V.valuation (algebraMap M.F M.K a⁻¹ * e0) = 1 := by
      rw [map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      rw [Ne, Valuation.zero_iff, map_eq_zero]
      exact ha0
    refine ⟨algebraMap M.F M.K a⁻¹ * e0, ?_, fun P hP => ?_, hValOne⟩
    · refine (hO.mem _).2 ⟨(Γ.V.valuation_le_one_iff _).1 hValOne.le, fun P hP hF => ?_⟩
      exact mul_mem (hF a⁻¹) (hDSubP P hP hF e0 heZeroMem)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2
        ((hTOver P hP).1 a⁻¹))) (heZeroValLtOne P hP)
  have heMemV : e ∈ Γ.V := (Γ.V.valuation_le_one_iff e).1 hValOne2.le
  set eElem : Γ.V := ⟨e, heMemV⟩ with heSubtypeDef
  have hRhoNe : Γ.ρ eElem ≠ 0 := by
    obtain ⟨h0, -⟩ := hData28.hEstimates3 M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_to_field
    intro h; have := (h0 eElem).1 h; rw [show eElem.1 = e from rfl, hValOne2] at this
    exact lt_irrefl _ this
  obtain ⟨B', hFibre, hB'⟩ := hO.fibre
  have hDedekind : IsDedekindDomain B'.toSubring := hB'.isDedekind
  have hFraction : IsFractionRing B'.toSubring Γ.L := hB'.fraction
  have hMemBPrimeIff : ∀ z, z ∈ B'.toSubring ↔ ∃ g : Γ.V, g.1 ∈ B ∧ Γ.ρ g = z := by
    intro z
    change z ∈ (B' : Set Γ.L) ↔ _
    rw [hFibre]; rfl
  have hRhoEMem : Γ.ρ eElem ∈ B'.toSubring := (hMemBPrimeIff _).2 ⟨eElem, heB, rfl⟩
  let R : ValuationSubring Γ.L → Γ.V → Prop := fun Q a => ∃ P ∈ T, ∃ A : Subalgebra M.O M.K,
    IsComponentGerm Γ Q A ∧ a.1 ∈ A ∧ (A : Set M.K) ⊆ P ∧ P.valuation (y - a.1) < 1
  let tgt : ValuationSubring Γ.L → Γ.L := fun Q =>
    if hQ : ∃ a, R Q a then Γ.ρ hQ.choose else 0
  have hTgtMem : ∀ Q, tgt Q ∈ Q := by
    intro Q
    by_cases hQ : ∃ a, R Q a
    · have e1 : tgt Q = Γ.ρ hQ.choose := dite_eq_left hQ
      obtain ⟨P, -, A, hA, ha, -⟩ := hQ.choose_spec
      rw [e1]; exact marked_germ_assembly.rho_mem_of_mem2 hA _ ha
    · have e1 : tgt Q = 0 := dite_eq_right hQ
      rw [e1]; exact Q.zero_mem
  have hfin := ((hData28.hNormalize4 Γ.L B'.toSubring hDedekind hFraction).2.1 (Γ.ρ eElem)⁻¹)
  obtain ⟨f, hf1, hf2⟩ := hData28.scaled3 Γ.L B'.toSubring hDedekind hFraction hfin.toFinset tgt (Γ.ρ eElem)⁻¹
    (fun Q hQ => ((hfin.mem_toFinset).1 hQ).1)
  have hfMemBPrime : f ∈ B'.toSubring := by
    refine (hData28.hNormalize4 Γ.L B'.toSubring hDedekind hFraction).1 B'.toSubring le_rfl f (fun Q hQ => ?_)
    by_cases hS : Q ∈ hfin.toFinset
    · have h1 := hf1 Q hS
      have h2 : Γ.ρ eElem ∈ Q := hQ hRhoEMem
      have : f = Γ.ρ eElem * ((Γ.ρ eElem)⁻¹ * (f - tgt Q)) + tgt Q := by
        field_simp
        ring
      rw [this]
      exact add_mem (mul_mem h2 h1) (hTgtMem Q)
    · exact hf2 Q hS hQ
  obtain ⟨g, hgB, hgf⟩ := (hMemBPrimeIff f).1 hfMemBPrime
  refine ⟨g.1, hgB, fun P hP W hWP hValid => ?_⟩
  have hValLtOneTransfer : ∀ z, P.valuation z < 1 → W.valuation z < 1 := fun z hz =>
    (W.mem_nonunits_iff).1
      (ValuationSubring.nonunits_le_nonunits.2 hWP ((P.mem_nonunits_iff).2 hz))
  obtain ⟨Q, A, hA, hLarge⟩ := hLargeBound M Γ W hValid
  obtain ⟨-, hWSpec8⟩ := hTop M Γ P₀ T B hO P hP W hWP hValid
  obtain ⟨hBA, hyA⟩ := hWSpec8 Q A hA hLarge
  obtain ⟨a, hAMem, ha⟩ := (hyA y).1 (hy P hP W hWP hValid)
  have hASub : (A : Set M.K) ⊆ P := fun x hx => hWP (hLarge.1 hx)
  have hex : ∃ a, R Q a := ⟨⟨a, marked_germ_assembly.mem_V_of_germ hA hAMem⟩, P, hP, A, hA, hAMem, hASub, ha⟩
  obtain ⟨P', hP', A', hA', hChoose, hAPrimeSpec4, ha'⟩ := hex.choose_spec
  have hAEq : A' = A := marked_germ_assembly.germ_subalgebra_unique hData28 hA' hA
  subst hAEq
  have hPEq : P' = P := (hTLeG M Γ Q A' T hA hAdmissible hTOver P hP hASub).1 P' hP' hAPrimeSpec4
  subst hPEq
  set a' := hex.choose with haPrimeDef
  have hTgtEq : tgt Q = Γ.ρ a' := dite_eq_left hex
  have hRhoEValLtOne : Q.valuation (Γ.ρ eElem) < 1 :=
    marked_germ_assembly.rho_lt_one_of_valuation_lt hA hLarge eElem (hBA heB) (hValLtOneTransfer e (hValLt2 P' hP'))
  have hQMem : Q ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    refine ⟨fun z hz => ?_, fun hMem => ?_⟩
    · obtain ⟨g', hGMem, rfl⟩ := (hMemBPrimeIff z).1 hz
      exact marked_germ_assembly.rho_mem_of_mem2 hA g' (hBA hGMem)
    · have h3 : Q.valuation (Γ.ρ eElem) * Q.valuation (Γ.ρ eElem)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hRhoNe, map_one]
      have : Q.valuation (Γ.ρ eElem) * Q.valuation (Γ.ρ eElem)⁻¹ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 hMem)) hRhoEValLtOne
      rw [h3] at this
      exact lt_irrefl _ this
  have h1 := hf1 Q hQMem
  rw [hTgtEq] at h1
  have hValLt : Q.valuation (Γ.ρ (a' - g)) < 1 := by
    have : Γ.ρ (a' - g) = -(Γ.ρ eElem * ((Γ.ρ eElem)⁻¹ * (f - Γ.ρ a'))) := by
      rw [map_sub, hgf]; field_simp; ring
    rw [this, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h1)) hRhoEValLtOne
  have hSubMem : (a' - g).1 ∈ A' := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; exact A'.sub_mem hChoose (hBA hgB)
  have hInvLe16 := marked_germ_assembly.valuation_lt_one_of_rho_lt hA hLarge (a' - g) hSubMem hValLt
  have hWValLt := hValLtOneTransfer _ ha'
  have : y - g.1 = (y - a'.1) + (a' - g).1 := by
    have : (a' - g).1 = a'.1 - g.1 := rfl
    rw [this]; ring
  rw [this]
  exact Valuation.map_add_lt _ hWValLt hInvLe16

end ArithmeticCore.SmoothCurveData
