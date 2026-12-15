/- Reading edition
Shows that for most good primes the reductions of expansion values at integer points stay
within distance one of any reduced expansion, via a weighted counting bound over bad
primes.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ExpansionReductionAgreement

private theorem card_basis_pos (w : Setup2 L) : (0 : ℝ) < Fintype.card w.D := by
  have h := Module.finrank_eq_card_basis w.b
  have h0 : 0 < Module.finrank ℚ L := Module.finrank_pos
  rw [h] at h0
  exact_mod_cast h0

private theorem for_most_good_primes_lt_of_sum_le (w : Setup2 L) {ω : PrimeWeights2} (hω : w.Support2 ω) (f : Place2 L → ℝ) (hf : ∀ q, 0 ≤ f q)
    {B K : ℝ} (hK : 0 < K) (hB : ∀ T : Finset (Place2 L), ∑ q ∈ T, f q * w.logPrimeWeight q ≤ B) :
    ω.ForMostGoodPrimes ((Fintype.card w.D : ℝ) * B / (K * ω.Λ)) fun P => ∀ hP : P ∈ w.SubFamily, f (w.primePoint P hP) < K := by
  classical
  set g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.SubFamily then f (w.primePoint P hP) else 0 with hg
  have hg0 : ∀ P, 0 ≤ g P := by
    intro P
    simp only [hg]
    split_ifs
    · exact hf _
    · exact le_rfl
  have hd := card_basis_pos w
  have hT := hB (ω.S.attach.image fun P => w.primePoint P.1 (hω P.2))
  rw [Finset.sum_image (by
    intro P _ Q _ hPQ
    exact Subtype.ext (congrArg (fun q : Place2 L => q.1.P) hPQ))] at hT
  have key : ∑ P ∈ ω.S.attach, g P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ P ∈ ω.S.attach, f (w.primePoint P.1 (hω P.2)) * w.logPrimeWeight (w.primePoint P.1 (hω P.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [hg, dif_pos (hω P.2), ZeroEstimates.Field.Ext.logPrimeWeight, Setup2.primePoint]
    field_simp
  have hsum : ∑ P ∈ ω.S, g P * Real.log P ≤ (Fintype.card w.D : ℝ) * B := by
    calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P * Real.log P :=
          (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
      _ = _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hd.le
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω g hg0 hK hsum) le_rfl ?_
  intro P _ h hP
  simpa [hg, dif_pos hP] using h

private theorem log_max_one_cast (n : ℕ) : Real.log ((max n 1 : ℕ) : ℝ) = Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [max_eq_left h]

private theorem house_intCast_le2 {x : ℤ} {H : ℕ} (hx : |x| ≤ (H : ℤ)) :
    NumberField.house (((x : 𝓞 L)) : L) ≤ (H : ℝ) := by
  have hc : (((x : 𝓞 L)) : L) = (x : L) := by push_cast; rfl
  rw [hc, NumberField.house_intCast]
  exact_mod_cast hx

end ExpansionReductionAgreement

open ExpansionReductionAgreement in
theorem forMostGoodPrimes_expansion_values_close (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {k : ℕ} (E : w.ExpansionData k) (Q : ℕ) {M : ℝ}
    (hM : w.nodeHeightBudget w.supportedSet E (Q + k) ≤ M) :
    ω.ForMostGoodPrimes (((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.degree2 : ℝ) + 1) * M) / ω.Λ)) fun P =>
      ∀ hP : P ∈ w.SubFamily, ∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction (w.primePoint P hP) E' →
        dist (w.reduce2 P ((E.h w.W.mass).eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.reduce2 P ((E.h w.W.mass).eval2 ((-((v : ℕ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).eval2 ((-((v : ℕ) : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 := by
  classical
  have hTotalRadiusNonneg : (0 : ℝ) ≤ (E.degree2 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.degree2 : ℝ) + 1)) with hKEq
  have hKPos : 0 < K := by rw [hKEq]; positivity
  set Hp : ℕ := max (Q + k) 1 with hHp
  have hOneLeHp : 1 ≤ Hp := le_max_right _ _
  have hMb : w.nodeHeightBudget w.supportedSet E Hp ≤ M := by
    have he : w.nodeHeightBudget w.supportedSet E Hp = w.nodeHeightBudget w.supportedSet E (Q + k) := by
      simp only [hHp, LocalExpansionData.nodeHeightBudget, log_max_one_cast]
    rw [he]
    exact hM
  let pt : Option (Fin k) → ℤ := fun o => match o with
    | none => (Q : ℤ)
    | some v => -((v : ℕ) : ℤ)
  have hAbsPtLeHp : ∀ o, |pt o| ≤ (Hp : ℤ) := by
    intro o
    have h1 : ((Q + k : ℕ) : ℤ) ≤ (Hp : ℤ) := by exact_mod_cast le_max_left (Q + k) 1
    cases o with
    | none =>
      simp only [pt, Nat.abs_cast]
      push_cast at h1
      omega
    | some v =>
      simp only [pt, abs_neg, Nat.abs_cast]
      have hVLt := v.isLt
      push_cast at h1
      omega
  have h1 : |(1 : ℤ)| ≤ (Hp : ℤ) := by rw [abs_one]; exact_mod_cast hOneLeHp
  have key : ∀ o : Option (Fin k), ω.ForMostGoodPrimes ((Fintype.card w.D : ℝ) * (4 * ((E.degree2 : ℝ) + 1) * M) / ω.Λ) fun P =>
      ∀ hP : P ∈ w.SubFamily, ∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction (w.primePoint P hP) E' →
        dist (w.reduce2 P ((E.h w.W.mass).eval2 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).eval2 (((pt o : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 := by
    intro o
    have hp0 : ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
      intro h
      have h2 := congrArg Prod.snd h
      simp at h2
    obtain ⟨-, -, err, hErrProp, hErrAux, hdist⟩ := w.reduction8.node E ((((pt o : ℤ) : 𝓞 L)), (((1 : ℤ) : 𝓞 L))) Hp hp0
      hOneLeHp (house_intCast_le2 (hAbsPtLeHp o)) (house_intCast_le2 h1)
    have hm := for_most_good_primes_lt_of_sum_le w hω err hErrProp hKPos fun T => (hErrAux T).trans hMb
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hm (le_of_eq ?_) ?_
    · rw [hKEq]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.lambda_pos2
      have h4 : (4 * ((E.degree2 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP hSp E' hRenamed
      have hPairNeZero : ((w.primePoint P hSp).1.ι (((pt o : ℤ) : 𝓞 L)), (w.primePoint P hSp).1.ι (((1 : ℤ) : 𝓞 L))) ≠ 0 := by
        intro h
        have h2 := congrArg Prod.snd h
        simp at h2
      have h2 := hdist (w.primePoint P hSp) E' hRenamed hPairNeZero
      have hc1 : (((pt o : ℤ) : 𝓞 L) : L) = ((pt o : ℤ) : L) := by push_cast; rfl
      have hOneCastL : (((1 : ℤ) : 𝓞 L) : L) = ((1 : ℤ) : L) := by push_cast; rfl
      have hi1 : (w.primePoint P hSp).1.ι (((pt o : ℤ) : 𝓞 L)) = ((pt o : ℤ) : algClosureZMod P) := map_intCast _ _
      have hMapOneEq : (w.primePoint P hSp).1.ι (((1 : ℤ) : 𝓞 L)) = ((1 : ℤ) : algClosureZMod P) := map_intCast _ _
      dsimp only at h2
      rw [hc1, hOneCastL, hi1, hMapOneEq] at h2
      have hEvalPtEq : w.reduce2 P ((E.h w.W.mass).eval2 (((pt o : ℤ) : L), ((1 : ℤ) : L))) =
          w.restrictValue (w.primePoint P hSp) (E.supportFiltration.eval2 (((pt o : ℤ) : L), ((1 : ℤ) : L))) := by
        simp only [Setup2.reduce2, dif_pos hSp]
        rfl
      rw [hEvalPtEq]
      have hlt : 4 * (E.degree2 : ℝ) * err (w.primePoint P hSp) < 1 := by
        have hP' := hP hSp
        have hErrMulLe : 4 * (E.degree2 : ℝ) * err (w.primePoint P hSp) ≤ 4 * (E.degree2 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP'.le (by positivity)
        have h3 : 4 * (E.degree2 : ℝ) * K < 1 := by
          rw [hKEq]
          have hpos : (0 : ℝ) < 4 * ((E.degree2 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hsq : dist (w.restrictValue (w.primePoint P hSp) (E.supportFiltration.eval2 (((pt o : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).eval2 (((pt o : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ^ 2 ≤ 1 :=
        (lt_of_le_of_lt h2 hlt).le
      exact (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1 hsq
  have hUnivCond := PrimeWeights2.forMostGoodPrimes_finset_conj ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => (Fintype.card w.D : ℝ) * (4 * ((E.degree2 : ℝ) + 1) * M) / ω.Λ) _ (fun o _ => key o)
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hUnivCond (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP hSp E' hRenamed
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) hSp E' hRenamed
    · simpa [pt] using hP (some v) (Finset.mem_univ _) hSp E' hRenamed

end ZeroEstimates.Field.Quantitative2
