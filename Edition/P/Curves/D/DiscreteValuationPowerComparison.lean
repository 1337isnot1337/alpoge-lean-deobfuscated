/- Reading edition
In a discrete valuation subring, the valuation of any element outside the ring has some
power equal to an inverse positive power of the valuation of a nonzero integral element. A
pole-order assembly theorem follows.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace pole_order_reduction

theorem exists_generator_valuation_eq_pow {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q] :
    ∃ γ, ∀ x : K, x ∈ Q → x ≠ 0 → ∃ n : ℕ, Q.valuation x = γ ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Q
  refine ⟨Q.valuation (ϖ : K), fun x hx hx0 => ?_⟩
  have hNonzero : (⟨x, hx⟩ : Q) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hNonzero hϖ
  refine ⟨n, ?_⟩
  have hx' : x = ((u : Q) : K) * (ϖ : K) ^ n := by
    have := congrArg Subtype.val hu
    simpa using this
  rw [hx', map_mul, map_pow, Q.valuation_unit, one_mul]

theorem exists_pow_valuation_eq_inv_pow {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q]
    (τ z : K) (hτ : τ ∈ Q) (hTauNe5 : τ ≠ 0) (hz : z ∉ Q) :
    ∃ p t : ℕ, 0 < p ∧ Q.valuation z ^ t = (Q.valuation τ ^ p)⁻¹ := by
  obtain ⟨γ, hγ⟩ := exists_generator_valuation_eq_pow Q
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    exact hz Q.zero_mem
  have hzi : z⁻¹ ∈ Q := (Q.mem_or_inv_mem z).resolve_left hz
  obtain ⟨a, ha⟩ := hγ z⁻¹ hzi (inv_ne_zero hZNeZero)
  obtain ⟨b, hb⟩ := hγ τ hτ hTauNe5
  rw [map_inv₀] at ha
  have hva : Q.valuation z = (γ ^ a)⁻¹ := by rw [← ha, inv_inv]
  refine ⟨a, b, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      apply hz
      rw [← Q.valuation_le_one_iff, hva, h, pow_zero, inv_one]
    · exact h
  · rw [hva, hb, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end pole_order_reduction

theorem pole_order_reduction : GlobalBoundsOfPoleSpaceBounds := by
  intro hE hPairs hReductionInput hPl hAux hGBound k K _ _ _ _ hExt hF τ S hD hS
  have hPlK := hPl k K hExt
  have hAuxK := hAux k K hExt hF
  have hTauLt : ∀ Q ∈ S, Q.valuation (τ Q) < 1 := fun Q hQ => ((hD.2 Q (hD.1 Q hQ)).2.2).2 hQ
  have hTauNe : ∀ Q : ValuationSubring K, Over k Q → Q.valuation (τ Q) ≠ 0 :=
    fun Q hQ => (Valuation.ne_zero_iff _).2 (hD.2 Q hQ).1
  have hgt : ∀ Q ∈ S, ∀ e : ℕ, 0 < e → 1 < (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ e he
    have h0 : Q.valuation (τ Q) ^ e ≠ 0 := pow_ne_zero _ (hTauNe Q (hD.1 Q hQ))
    rw [one_lt_inv₀ (zero_lt_iff.2 h0)]
    exact pow_lt_one₀ zero_le (hTauLt Q hQ) he.ne'
  have hNeTop : ∀ Q ∈ S, Q ≠ ⊤ := by
    rintro Q hQ rfl
    have h1 : (⊤ : ValuationSubring K).valuation (τ ⊤ ^ 1)⁻¹ ≤ 1 :=
      ((⊤ : ValuationSubring K).valuation_le_one_iff _).2 (ValuationSubring.mem_top _)
    rw [map_inv₀] at h1
    exact absurd h1 (not_le.2 (hgt ⊤ hQ 1 Nat.one_pos |>.trans_eq (by rw [map_pow])))
  have key : ∀ Q, ∃ (z : K) (p t : ℕ), Q ∈ S → 0 < p ∧ z ∉ Q ∧
      (∀ Q', Over k Q' → Q' ≠ Q → z ∈ Q') ∧
      Q.valuation z ^ t = (Q.valuation (τ Q) ^ p)⁻¹ := by
    intro Q
    by_cases hQ : Q ∈ S
    · have hQOver := hD.1 Q hQ
      obtain ⟨hTauNe5, hQSpec, -⟩ := hD.2 Q hQOver
      have := ((hPlK.2.2.2 Q hQOver).1 (hNeTop Q hQ)).1
      obtain ⟨z, hz, hz'⟩ := hAuxK Q hQOver (hNeTop Q hQ)
      obtain ⟨p, t, hp, h⟩ := pole_order_reduction.exists_pow_valuation_eq_inv_pow Q (τ Q) z hQSpec hTauNe5 hz
      exact ⟨z, p, t, fun _ => ⟨hp, hz, fun Q' hO hNonzero => hz' Q' hNonzero hO, h⟩⟩
    · exact ⟨0, 0, 0, fun h => (hQ h).elim⟩
  choose z p t hIterSpec2 using key
  classical
  set e := ∏ Q ∈ S, p Q with he
  have hePos : 0 < e := Finset.prod_pos fun Q hQ => (hIterSpec2 Q hQ).1
  set n : ValuationSubring K → ℕ := fun Q => e / p Q * t Q with hn
  set y := ∑ Q ∈ S, z Q ^ n Q with hy
  have hyS : ∀ Q ∈ S, Q.valuation y = (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ
    obtain ⟨-, -, -, hQLast⟩ := hIterSpec2 Q hQ
    have hValZPow : Q.valuation (z Q ^ n Q) = (Q.valuation (τ Q) ^ e)⁻¹ := by
      rw [map_pow]
      show Q.valuation (z Q) ^ (e / p Q * t Q) = _
      rw [mul_comm, pow_mul, hQLast, inv_pow, ← pow_mul,
        Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p hQ)]
    have hRestValLeOne : Q.valuation (∑ Q' ∈ S.erase Q, z Q' ^ n Q') ≤ 1 := by
      rw [Q.valuation_le_one_iff]
      exact sum_mem fun Q' hQ' => pow_mem ((hIterSpec2 Q' (Finset.mem_of_mem_erase hQ')).2.2.1 Q
        (hD.1 Q hQ) (Finset.ne_of_mem_erase hQ').symm) _
    rw [hy, ← Finset.add_sum_erase S _ hQ,
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hRestValLeOne (hValZPow ▸ hgt Q hQ e hePos)), hValZPow]
  have hYMemAll : ∀ W : ValuationSubring K, Over k W → W ∉ S → y ∈ W := fun W hW hWNotMemS =>
    sum_mem fun Q hQ => pow_mem ((hIterSpec2 Q hQ).2.2.1 W hW fun h => hWNotMemS (h ▸ hQ)) _
  obtain ⟨Q₀, hQZeroMem⟩ := hS
  have hyT : Transcendental k y := by
    intro halg
    have hy0 : y ∈ Q₀ := (hPlK.2.1 y).2 halg Q₀ (hD.1 Q₀ hQZeroMem)
    rw [← Q₀.valuation_le_one_iff, hyS Q₀ hQZeroMem] at hy0
    exact absurd hy0 (not_le.2 (hgt Q₀ hQZeroMem e hePos))
  have hTProp2 := (hReductionInput k K hExt y hyT).2.2.2.1
  have hSeqEq : ∀ m, polePowerSpace k y m = weightedPoleSpace k τ (e * m) := by
    intro m
    have hiff : ∀ f, f ∈ polePowerSpace k y m ↔ ∀ Q, Over k Q → τ Q ^ (e * m) * f ∈ Q := by
      intro f
      rw [hTProp2]
      refine forall_congr' fun W => imp_congr_right fun hW => ?_
      rw [← W.valuation_le_one_iff, map_mul, map_pow]
      by_cases hWNotMemS : W ∈ S
      · rw [hyS W hWNotMemS, max_eq_right (hgt W hWNotMemS e hePos).le, inv_pow, ← pow_mul]
        have hpos : 0 < W.valuation (τ W) ^ (e * m) := zero_lt_iff.2 (pow_ne_zero _ (hTauNe W hW))
        rw [show (W.valuation (τ W) ^ (e * m))⁻¹ = (W.valuation (τ W) ^ (e * m))⁻¹ * 1 from
          (mul_one _).symm, le_inv_mul_iff₀ hpos]
      · have hle : W.valuation y ≤ 1 := (W.valuation_le_one_iff _).2 (hYMemAll W hW hWNotMemS)
        have hτ1 : W.valuation (τ W) = 1 := by
          obtain ⟨-, hMemW, hWProp⟩ := hD.2 W hW
          exact le_antisymm ((W.valuation_le_one_iff _).2 hMemW)
            (not_lt.1 fun h => hWNotMemS (hWProp.1 h))
        rw [max_eq_left hle, hτ1, one_pow, one_pow, one_mul]
    apply le_antisymm
    · intro f hf
      exact Submodule.subset_span ((hiff f).1 hf)
    · rw [weightedPoleSpace, Submodule.span_le]
      intro f hf
      exact (hiff f).2 hf
  obtain ⟨c₁, hc₁⟩ := hGBound k K hExt
  have hfin := (hPairs k K hExt).1 y hyT
  obtain ⟨c₂, hc₂⟩ := hE.slope k K y hyT hfin
  refine ⟨e, y, hePos, hyT, ?_, hSeqEq⟩
  by_contra hlt
  rw [not_le] at hlt
  set N := Module.finrank (IntermediateField.adjoin k {y}) K
  set D := ∑ Q ∈ S, valuationQuotientDimension k Q (τ Q)
  set m := c₁ + c₂.toNat + 1 with hm
  have hA := (abs_le.1 (hc₂ m)).1
  have hB := (hc₁ τ S (e * m) hD).2
  rw [← hSeqEq m] at hB
  have hC : (e * D + 1 : ℤ) ≤ N := by exact_mod_cast hlt
  have hB' : (Module.finrank k (polePowerSpace k y m) : ℤ) ≤ c₁ + (e * m : ℕ) * D := by
    exact_mod_cast hB
  have hc : c₂ ≤ (c₂.toNat : ℤ) := Int.self_le_toNat c₂
  have hm' : (m : ℤ) = c₁ + c₂.toNat + 1 := by rw [hm]; push_cast; ring
  have hmN : (m : ℤ) * (e * D + 1) ≤ m * N := mul_le_mul_of_nonneg_left hC (by positivity)
  push_cast at hB' hA
  nlinarith

end ArithmeticCore.SmoothCurveData
