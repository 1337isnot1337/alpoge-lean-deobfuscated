/- Reading edition
Records basic valuation inequalities for nested valuation subrings and products, then uses
a uniformizer of the base discrete valuation ring to derive model construction from
compatibility.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace model_construction_of_compatibility

variable {K : Type} [Field K]

theorem valuation_lt_one_of_le {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem valuation_eq_one_of_unit2 {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem mul_valuation_lt_one {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end model_construction_of_compatibility

theorem model_construction_of_compatibility : ModelConstructionOfCompatibility := by
  intro hb hcg hLevelBounds M Γ P₀ T B hB P hP W hValSub hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hPiMaxIdeal : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have hOver : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hMapAndInvMem : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨hOver _, hOver _⟩
  have hValMapOne : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    model_construction_of_compatibility.valuation_eq_one_of_unit2 (hinj a ha) (hMapAndInvMem a ha).1 (hMapAndInvMem a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have hPiNeZero : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π hPiNeZero
  have hpP : p ∈ P := (hMapAndInvMem π hPiNeZero).1
  have hPInvMem : p⁻¹ ∈ P := (hMapAndInvMem π hPiNeZero).2
  have hpW : W.valuation p < 1 := hW.2 π hPiMaxIdeal
  have hMaxIdealDvd : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have hValLtMemW : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (model_construction_of_compatibility.valuation_lt_one_of_le hValSub hx).le
  have germ : ∀ Q A, IsComponentGerm Γ Q A → InvClosedOnUnits W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have hASubW : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have hASubP : (A : Set M.K) ⊆ P := fun x hx => hValSub (hdom.1 hx)
    obtain ⟨huniq, hPlaceSpec⟩ := hLevelBounds M Γ Q A (insert P₀ T) hA hB.components2 hB.place P
      (Set.mem_insert_of_mem _ hP) hASubP
    have hValLeOne : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
      intro f hf
      have : Γ.ρ f ∈ (Q : Set Γ.L) := hA.image ▸ ⟨f, hf, rfl⟩
      exact (Q.valuation_le_one_iff _).2 this
    have hunit : ∀ r (hr : r ∈ A), Q.valuation (Γ.ρ ⟨r, hA.le hr⟩) = 1 → r ≠ 0 ∧ r⁻¹ ∈ A := by
      intro r hr h1
      refine ⟨?_, hA.unit ⟨r, hA.le hr⟩ hr h1⟩
      rintro rfl
      have h0 : (⟨0, hA.le hr⟩ : Γ.V) = 0 := rfl
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have hValLtImp : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b hbMem33 hQ
      obtain ⟨c, hc, a, haMem29, ha⟩ := hPlaceSpec ⟨b, hA.le hbMem33⟩ hbMem33 hQ
      obtain ⟨c', rfl⟩ := hMaxIdealDvd c hc
      refine ⟨c' • a, A.smul_mem haMem29 c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have hWToQ : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b hbMem33 hValLtOne22
      refine lt_of_le_of_ne (hValLeOne _ hbMem33) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b hbMem33 h1
      exact hValLtOne22.ne (model_construction_of_compatibility.valuation_eq_one_of_unit2 h0 (hASubW b hbMem33) (hASubW _ hinv))
    have hApprox26 : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => hValLtImp b hb (hWToQ b hb h)
    have hpMemW : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b hbMem33 h; exact ⟨b, hbMem33, by simpa using h⟩
      | succ k ih =>
        intro y hy b hbMem33 h
        have hValLtOne22 : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact model_construction_of_compatibility.mul_valuation_lt_one (mul_mem (W.pow_mem hpMemW k) hy) hpW
          have h2 := model_construction_of_compatibility.valuation_lt_one_of_le hValSub h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', hbPrimeMem, hb'⟩ := hApprox26 b hbMem33 hValLtOne22
        refine ih y hy b' hbPrimeMem ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact model_construction_of_compatibility.mul_valuation_lt_one hPInvMem (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, hApprox26, ?_⟩
    intro y hy
    obtain ⟨c, hc, hCSpec, -⟩ := hA.chart2
    obtain ⟨hD, -, hMemIff⟩ := hb.hGenerated11 M c hc
    have hAdjoinSubP : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (hMemIff x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (hMapAndInvMem a ha).2 (hASubP (hCSpec hax))
    obtain ⟨s, hsMem, hs1, hsy⟩ :=
      ((hb.hNormalize4 M.K _ hD.isDedekind hD.fraction).2.2 P hAdjoinSubP).1 y (hValSub hy)
    obtain ⟨a1, haOneNeZero, haOneMem⟩ := (hMemIff s).1 hsMem
    obtain ⟨a2, haTwoNeZero, haTwoMem⟩ := (hMemIff (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haTwoNeZero hπ
    obtain ⟨s2, hsTwoDef⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have hsTwoMem : s2 ∈ A := by rw [hsTwoDef, mul_smul]; exact A.smul_mem (hCSpec haOneMem) _
    obtain ⟨t1, htOneDef⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have htOneMem : t1 ∈ A := by rw [htOneDef]; exact A.smul_mem (hCSpec haTwoMem) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [hsTwoDef, htOneDef, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have hValSTwo : P.valuation s2 = 1 := by
      rw [hsTwoDef, Algebra.smul_def, map_mul, hValMapOne _ (mul_ne_zero u.ne_zero haOneNeZero), one_mul]
      exact hs1
    have hExistsUnit : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have hApprox : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, hsTwoMem, by simp⟩
        | succ n ih =>
          obtain ⟨r, hrMem4, hr⟩ := ih
          rcases lt_or_eq_of_le (hValLeOne ⟨r, hA.le hrMem4⟩ hrMem4) with hlt | heq
          · obtain ⟨b', hbPrimeMem, hb'⟩ := hValLtImp r hrMem4 hlt
            refine ⟨b', hbPrimeMem, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (model_construction_of_compatibility.mul_valuation_lt_one (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r hrMem4 heq
            exact absurd ⟨n, r, hrMem4, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, hASubP a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have hMemJ : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let piA : A := algebraMap M.O A π
      have hPiCast : (piA : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J piA}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, hMemJ] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply model_construction_of_compatibility.valuation_lt_one_of_le hValSub
          have e : ((z * piA - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [hPiCast]
          rw [← e]
          exact hz
        have hZPValLt : W.valuation ((z : M.K) * p) < 1 := model_construction_of_compatibility.mul_valuation_lt_one (hASubW _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation hZPValLt hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, hsTwoMem⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, hrMem4, hr⟩ := hApprox n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, hrMem4⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, hMemJ]
        have e : ((⟨r, hrMem4⟩ * piA ^ n - ⟨s2, hsTwoMem⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [hPiCast]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hMemJ] at hmem
      exact absurd hValSTwo (ne_of_lt hmem)
    obtain ⟨e, r, hrMem4, hr0, hrInvMem, hr⟩ := hExistsUnit
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem htOneMem hrInvMem) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine model_construction_of_compatibility.mul_valuation_lt_one ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (hValSub hy)) (hASubP hrInvMem)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, hApprox26, hsurj⟩ := germ Q A hA hdom
    have hyMemW : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, haMem29, ha⟩ := hsurj y hyMemW
    have haValLt : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (model_construction_of_compatibility.valuation_lt_one_of_le hValSub ha)
    obtain ⟨b', hbPrimeMem, hb'⟩ := hApprox26 a haMem29 haValLt
    refine ⟨π, hPiMaxIdeal, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (hValLtMemW _ (model_construction_of_compatibility.mul_valuation_lt_one hPInvMem ha))
        (hValLtMemW _ (model_construction_of_compatibility.mul_valuation_lt_one hPInvMem hb'))) (hdom.1 hbPrimeMem)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨hfMem, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' hPrimeMem hPPrimeAux2 => by
        by_cases h : P' = P₀
        · rw [h] at hPPrimeAux2
          have h' := huniq P₀ (Set.mem_insert _ _) hPPrimeAux2
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h hPrimeMem
      exact hA.saturated f hfMem a ha haf
    · rintro ⟨a, haMem29, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 haMem29) (hValLtMemW _ ha)

end ArithmeticCore.SmoothCurveData
