/- Reading edition
Over a number field, shows distinct projective points give nonzero cross determinants and
sandwiches reduced support norms between generic fiber norms for most good primes via a
height budget.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.H.HeightBoundsForProjectiveJets
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def reductionHeightBudget (w : Setup2 L) {k : ℕ} (E : w.ExpansionData k) : ℝ :=
  2 * E.degree2 * (∑ v, w.negativeDegreeIntegral (E.z v) + w.supportedSet * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2))

private theorem point_to_model_ne_zero4 {K : Type} [Field K] (s : OnePoint K) : LocalModels.point2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [LocalModels.point2]
  | coe a => simp [LocalModels.point2]

private theorem point_to_model_det_ne_zero {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (LocalModels.point2 s).1 * (LocalModels.point2 t).2 - (LocalModels.point2 s).2 * (LocalModels.point2 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [LocalModels.point2]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [LocalModels.point2]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [LocalModels.point2, sub_eq_zero] using hab

private theorem pairwise_lift_det_ne_zero (w : Setup2 L) {k : ℕ} (E : w.ExpansionData k) (P : Nat.Primes) (hP : P ∈ w.SubFamily)
    (nd : Fin k → OnePoint (algClosureZMod P)) (hnd : Function.Injective nd)
    (hRowEq2 : ∀ v, firstRowForm (w.ι P hP) (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) :
    Pairwise fun v v' => w.ι P hP (E.mappedLift v 0 0 * E.mappedLift v' 0 1 - E.mappedLift v 0 1 * E.mappedLift v' 0 0) ≠ 0 := by
  intro v v' hvw hc
  rw [map_sub, map_mul, map_mul] at hc
  have hMappedDetOne : w.ι P hP (E.mappedLift v).det = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at hMappedDetOne
  have hx := hRowEq2 v
  have hy := hRowEq2 v'
  simp only [firstRowForm] at hx hy
  set a0 : algClosureZMod P := w.ι P hP (E.mappedLift v 0 0)
  set a1 : algClosureZMod P := w.ι P hP (E.mappedLift v 0 1)
  set topLeft : algClosureZMod P := w.ι P hP (E.mappedLift v' 0 0)
  set topRight : algClosureZMod P := w.ι P hP (E.mappedLift v' 0 1)
  set x := LocalModels.point2 (nd v)
  set y := LocalModels.point2 (nd v')
  have hb : topLeft ≠ 0 ∨ topRight ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hMappedDetOtherOne : w.ι P hP (E.mappedLift v').det = 1 := by rw [E.one v']; simp
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at hMappedDetOtherOne
    have e0 : w.ι P hP (E.mappedLift v' 0 0) = 0 := hcon.1
    have e1 : w.ι P hP (E.mappedLift v' 0 1) = 0 := hcon.2
    rw [e0, e1] at hMappedDetOtherOne
    simp at hMappedDetOtherOne
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : topLeft * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : topRight * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := point_to_model_det_ne_zero (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have hA1Zero : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, hA1Zero] at hMappedDetOne
  simp at hMappedDetOne

open Classical in
theorem reduction_norm_sandwich (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {k : ℕ} (E : w.ExpansionData k) :
    (∀ (P : Nat.Primes) (hP : P ∈ w.SubFamily) (nd : Fin k → OnePoint (algClosureZMod P)), Function.Injective nd →
      (∀ v, firstRowForm (w.ι P hP) (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reduce2 P (E.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : L × L), p ≠ 0 →
        norm2 ((E.h w.W.mass).eval2 p) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.ForMostGoodPrimes (2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ) fun P => ∀ hP : P ∈ w.SubFamily,
      ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, firstRowForm (w.ι P hP) (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reduce2 P (E.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : L × L), p ≠ 0 →
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm2 ((E.h w.W.mass).eval2 p) ^ 2 + 1 := by
  obtain ⟨reductionDefect, hActiveNonneg, hsum, hReductionBound⟩ := w.reduction8.goodReduction E
  have key : ∀ (P : Nat.Primes) (hP : P ∈ w.SubFamily) (nd : Fin k → OnePoint (algClosureZMod P)), Function.Injective nd →
      (∀ v, firstRowForm (w.ι P hP) (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.reduce2 P (E.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : L × L), p ≠ 0 →
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 =
          norm2 ((E.h w.W.mass).eval2 p) ^ 2 + 2 * reductionDefect (w.primePoint P hP) := by
    intro P hP nd hnd hRowEq2 z hz s p hp
    let pr := w.primePoint P hP
    let E' : LocalModels.Data2 (w.A.res P).M k :=
      { g := fun v => (E.mappedLift v).map (w.ι P hP)
        det := fun v => by rw [det_map_eq_one _ _ (E.one v)]; exact one_ne_zero
        pairwise_first_rows_independent := fun v v' hvv' => map_cross_mul_ne_of_det_ne_zero _ (pairwise_lift_det_ne_zero w E P hP nd hnd hRowEq2 hvv')
        z := fun v => w.restrictValue pr (E.z v)
        R := E.R
        int := fun v => by rw [← w.prime_reduction_eq_reduce_filtration hP]; exact w.isIntegerStep_reduceAt hP (E.int v) }
    have hProjection : E.IsReduction pr E' := ⟨fun v => rfl, fun v => rfl, rfl⟩
    have h1 : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s = E'.supportFiltration.eval2 (LocalModels.point2 s) := by
      refine supportFiberLimit_eq_filtration (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := hRowEq2 v
        simp only [firstRowForm] at this
        simp only [LocalModels.Data2.ratio_scalar_descends, E', Matrix.map_apply]
        exact this
      · intro v
        show w.restrictValue pr (E.z v) = z (nd v)
        rw [hz v, w.prime_reduction_eq_reduce_filtration hP]
    rw [h1]
    exact (hReductionBound pr E' hProjection).1 p (LocalModels.point2 s) hp (point_to_model_ne_zero4 s)
  refine ⟨fun P hP nd hnd hRowEq2 z hz s p hp => ?_, ?_⟩
  · rw [key P hP nd hnd hRowEq2 z hz s p hp]
    linarith [hActiveNonneg (w.primePoint P hP)]
  · let g : Nat.Primes → ℝ := fun P => if hP : P ∈ w.SubFamily then reductionDefect (w.primePoint P hP) else 0
    have hg0 : ∀ P, 0 ≤ g P := fun P => by
      simp only [g]
      split_ifs
      · exact hActiveNonneg _
      · exact le_rfl
    set domainCard : ℝ := (Fintype.card w.D : ℝ) with hScaleDef7
    have hWeightedLogSumLe : ∑ P ∈ ω.S, g P * Real.log P ≤ domainCard * reductionHeightBudget w E := by
      let pa : ω.S → Place2 L := fun P => w.primePoint P.1 (hω (Finset.mem_coe.2 P.2))
      have hpa : Function.Injective pa := by
        intro a b hab
        have : (pa a).1.P = (pa b).1.P := by rw [hab]
        exact Subtype.ext this
      have hLogTermEq : ∀ P ∈ ω.S.attach, g P.1 * Real.log P.1 = domainCard * (reductionDefect (pa P) * w.logPrimeWeight (pa P)) := by
        intro P _
        have hP : P.1 ∈ w.SubFamily := hω (Finset.mem_coe.2 P.2)
        have hScale37 : domainCard ≠ 0 := by
          haveI := w.ω.index_nonempty
          rw [hScaleDef7]; exact_mod_cast Fintype.card_ne_zero
        have e : ∀ a l : ℝ, a * l = domainCard * (a * (l / domainCard)) := fun a l => by field_simp
        simp only [g, dif_pos hP]
        exact e _ _
      calc ∑ P ∈ ω.S, g P * Real.log P = ∑ P ∈ ω.S.attach, g P.1 * Real.log P.1 :=
            (Finset.sum_attach ω.S (fun P => g P * Real.log P)).symm
        _ = ∑ P ∈ ω.S.attach, domainCard * (reductionDefect (pa P) * w.logPrimeWeight (pa P)) := Finset.sum_congr rfl hLogTermEq
        _ = domainCard * ∑ r ∈ ω.S.attach.image pa, reductionDefect r * w.logPrimeWeight r := by
            rw [← Finset.mul_sum, Finset.sum_image (fun a _ b _ h => hpa h)]
        _ ≤ domainCard * reductionHeightBudget w E := by
            have hScale37 : 0 ≤ domainCard := by rw [hScaleDef7]; positivity
            gcongr
            exact hsum _
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMost_lt_of_weighted_log_sum ω g hg0 (K := 1 / 2) (by norm_num) hWeightedLogSumLe)
      (le_of_eq (by ring)) ?_
    intro P _ hPrimeAux hP nd hnd hRowEq2 z hz s p hp
    have hlt : reductionDefect (w.primePoint P hP) < 1 / 2 := by
      have := hPrimeAux
      simp only [g, dif_pos hP] at this
      exact this
    rw [key P hP nd hnd hRowEq2 z hz s p hp]
    linarith

end ZeroEstimates.Field.Quantitative2
