/- Reading edition
Proves that integrality after scaling by t⁻ᴰ bounds each nonzero coordinate degree plus
the corresponding minimal family member’s pole order by D.
-/

module
public import P.Consequences.M.MinimalIntegralSpanningFamilies

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.IntegralBasisCharts
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem MinimalIntegralFamily.coordinate_degree_add_pole_order_le
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hBelowFind : MinimalIntegralFamily k t ω)
    (c : ι → k[X]) {D : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (c l) * ω l) * t⁻¹ ^ D))
    (l : ι) (hl : c l ≠ 0) : (c l).natDegree + integralityExponentAtInfinity k t (ω l) ≤ D := by
  classical
  have hPos12 := ne_zero_of_transcendental ht
  have hω := hBelowFind.1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, d = fun l => integralityExponentAtInfinity k t (ω l) := ⟨_, rfl⟩
  have hdl : ∀ l, integralityExponentAtInfinity k t (ω l) = d l := fun l => by rw [hd]
  rw [hdl]
  by_contra hcon
  push Not at hcon
  let T := univ.filter fun l => c l ≠ 0
  obtain ⟨M, hMDef⟩ : ∃ M, M = T.sup fun l => (c l).natDegree + d l := ⟨_, rfl⟩
  have hLogT : l ∈ T := mem_filter.2 ⟨mem_univ l, hl⟩
  have hM : ∀ l ∈ T, (c l).natDegree + d l ≤ M := fun l hl => by
    rw [hMDef]
    exact le_sup (f := fun l => (c l).natDegree + d l) hl
  have hDAux6 : D < M := lt_of_lt_of_le hcon (hM l hLogT)
  obtain ⟨l1, hlMaxMemT, hlMaxSup⟩ := exists_mem_eq_sup T ⟨l, hLogT⟩ fun l => (c l).natDegree + d l
  let S := T.filter fun l => (c l).natDegree + d l = M
  have hlMaxMemS : l1 ∈ S := mem_filter.2 ⟨hlMaxMemT, (hMDef.trans hlMaxSup).symm⟩
  obtain ⟨relativeMass, hExtremalMem, hMaxD⟩ := S.exists_max_image d ⟨l1, hlMaxMemS⟩
  have hS : ∀ l ∈ S, c l ≠ 0 ∧ (c l).natDegree + d l = M := fun l hl => by
    simp only [S, T, mem_filter] at hl
    exact ⟨hl.1.2, hl.2⟩
  let lc : ι → k := fun l => (c l).leadingCoeff
  let g : K := ∑ l, if l ∈ S then algebraMap k K (lc l) * t ^ (M - d l) * ω l else 0
  let r : ι → k[X] := fun l => c l - if l ∈ S then C (lc l) * X ^ (M - d l) else 0
  have hr : ∀ l, IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t (r l) * ω l * t⁻¹ ^ (M - 1)) := by
    intro l
    by_cases hr0 : r l = 0
    · rw [hr0, map_zero, zero_mul, zero_mul]
      exact isIntegral_zero
    refine integral_aeval_mul_inv_pow hPos12 (hω.integral l) ?_
    rw [hdl]
    by_cases hLogS : l ∈ S
    · obtain ⟨hc0, hcM⟩ := hS l hLogS
      have hTailBound : r l = (c l).eraseLead := by
        simp only [r, hLogS, ↓reduceIte]
        rw [show M - d l = (c l).natDegree by omega]
        exact sub_eq_of_eq_add (eraseLead_add_C_mul_X_pow (c l)).symm
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero (c l) with hlt | h0
      · rw [hTailBound]
        omega
      · exact absurd (hTailBound.trans h0) hr0
    · have hrc : r l = c l := by simp [r, hLogS]
      by_cases hClosed4 : c l = 0
      · exact absurd (hrc.trans hClosed4) hr0
      have hlMem3 : l ∈ T := mem_filter.2 ⟨mem_univ l, hClosed4⟩
      have hNonzero : (c l).natDegree + d l ≠ M := fun he => hLogS (mem_filter.2 ⟨hlMem3, he⟩)
      have := hM l hlMem3
      rw [hrc]
      omega
  have hsplit : ∑ l, aeval t (c l) * ω l = g + ∑ l, aeval t (r l) * ω l := by
    simp only [g, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases hLogS : l ∈ S
    · simp only [r, hLogS, ↓reduceIte, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      ring
    · simp [r, hLogS]
  have hg : IsIntegral (Algebra.adjoin k {t⁻¹}) (g * t⁻¹ ^ (M - 1)) := by
    have h1 := integral_inv_pow_mono h (show D ≤ M - 1 by omega)
    have h2 : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1)) := by
      rw [sum_mul]
      exact IsIntegral.sum _ fun l _ => hr l
    have hControl4 : g * t⁻¹ ^ (M - 1) = (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ (M - 1) -
        (∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1) := by
      rw [hsplit]
      ring
    rw [hControl4]
    exact h1.sub h2
  have hCoeffAux2 : lc relativeMass ≠ 0 := leadingCoeff_ne_zero.2 (hS relativeMass hExtremalMem).1
  let q : ι → k[X] := fun l => if l ∈ S then C (lc l / lc relativeMass) * X ^ (d relativeMass - d l) else 0
  let e : K := algebraMap k K 1 * ω relativeMass + ∑ l ∈ univ.erase relativeMass, aeval t (q l) * ω l
  have hOmega : IntegralSpanningFamily k t (Function.update ω relativeMass e) := hω.update_scaled_add_combination relativeMass one_ne_zero q
  have hDLeM : d relativeMass ≤ M := by
    have := (hS relativeMass hExtremalMem).2
    omega
  have hM1 : 1 ≤ M := by omega
  have hLeadingCoeff6 : algebraMap k K (lc relativeMass) ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 hCoeffAux2
  have he : e * (algebraMap k K (lc relativeMass) * t ^ (M - d relativeMass)) = g := by
    simp only [e, g, map_one, one_mul, add_mul, sum_mul]
    rw [← add_sum_erase _ _ (mem_univ relativeMass)]
    simp only [hExtremalMem, ↓reduceIte]
    congr 1
    · ring
    · refine sum_congr rfl fun l _ => ?_
      by_cases hLogS : l ∈ S
      · have hle : d l ≤ d relativeMass := hMaxD l hLogS
        simp only [q, hLogS, ↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, map_div₀]
        rw [show M - d l = (d relativeMass - d l) + (M - d relativeMass) by omega, pow_add]
        field_simp
      · simp [q, hLogS]
  have hAux : e * t * t⁻¹ ^ d relativeMass = algebraMap k K (lc relativeMass)⁻¹ * (g * t⁻¹ ^ (M - 1)) := by
    rw [← he, map_inv₀]
    obtain ⟨a, ha⟩ : ∃ a, M - d relativeMass = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, M - 1 = b := ⟨_, rfl⟩
    have hab : a + d relativeMass = b + 1 := by omega
    have h1 : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ hPos12, one_pow]
    have hPowBound8 : t * t⁻¹ ^ d relativeMass = t ^ a * t⁻¹ ^ b := by
      calc t * t⁻¹ ^ d relativeMass = t ^ (b + 1) * t⁻¹ ^ b * t⁻¹ ^ d relativeMass := by
            rw [pow_succ, mul_comm (t ^ b) t, mul_assoc t, h1, mul_one]
        _ = t ^ a * t⁻¹ ^ b * (t ^ d relativeMass * t⁻¹ ^ d relativeMass) := by
            rw [← hab, pow_add]
            ring
        _ = t ^ a * t⁻¹ ^ b := by rw [h1, mul_one]
    rw [ha, hb, mul_assoc e t, hPowBound8]
    field_simp
  have hint : IsIntegral (Algebra.adjoin k {t⁻¹}) (e * t * t⁻¹ ^ d relativeMass) := by
    rw [hAux]
    exact (is_integral_of_mem_adjoin (Subalgebra.algebraMap_mem _ _)).mul hg
  have heAux3 : IsIntegral (Algebra.adjoin k {t}) e := by
    simpa using hOmega.integral relativeMass
  have he0 : e ≠ 0 := by
    simpa using (hOmega.linearIndependent_iterates hcard).ne_zero relativeMass
  rcases Nat.eq_zero_or_pos (d relativeMass) with h0 | hpos
  · apply he0
    refine eq_zero_of_integral_mul_parameter hK ht heAux3 ?_
    simpa [h0] using hint
  · have hle : integralityExponentAtInfinity k t e ≤ d relativeMass - 1 := by
      apply pole_order_le_of_integral
      obtain ⟨j, hj⟩ : ∃ j, d relativeMass = j + 1 := ⟨d relativeMass - 1, by omega⟩
      have hBasisMem2 : e * t * t⁻¹ ^ d relativeMass = e * t⁻¹ ^ (d relativeMass - 1) := by
        rw [hj, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [← hBasisMem2]
      exact hint
    have hsum := hBelowFind.2 _ hOmega
    simp only [hdl] at hsum
    have hUpdate : ∑ l, integralityExponentAtInfinity k t (Function.update ω relativeMass e l) + d relativeMass =
        ∑ l, d l + integralityExponentAtInfinity k t e := by
      rw [← add_sum_erase _ _ (mem_univ relativeMass), ← add_sum_erase _ _ (mem_univ relativeMass)]
      have hRest : ∑ x ∈ univ.erase relativeMass, integralityExponentAtInfinity k t (Function.update ω relativeMass e x) =
          ∑ x ∈ univ.erase relativeMass, d x :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx), hdl]
      rw [hRest, Function.update_self]
      omega
    omega

end ArithmeticResults.Curves2.IntegralBasisCharts
