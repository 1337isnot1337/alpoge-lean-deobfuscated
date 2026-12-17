/- Reading edition
Proves that the first moment of a finite box sum is the sum of the first moments.
Gathered elements then have vanishing first moment under admissibility, scale,
weight family, and uniformity hypotheses. Gathered copy sums have zero first
moment after a further reduced modulus admissibility argument.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.S.SliceRestrictionAndDigitInvariance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.AuxiliaryBounds12
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section ConeEstimates

private theorem finset_box_sum_first_moment (E : ZeroDensityData2 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (coneSum s u).mean2 = ∑ i ∈ s, (u i).mean2 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

private theorem gather_at_first_moment_eq_zero (E : ZeroDensityData2 L) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {X : SampleDomain → ResidueVector E.w.D q}
    (h1 : 1 ≤ m) (hn : m ≤ E.sc.n) (ha : GaloisWeightFamily.On2 E.g m a) (hq : IsAdmissibleExtension E.w E.sc m q) (hX : Uniform2 X) :
    (E.ℛ.evalOrZero a q X).mean2 = 0 :=
  (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

private theorem scale_Y_nonneg (E : ZeroDensityData2 L) : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (Nat.cast_nonneg _).trans (E.sc.bounded2 P hP).2

private theorem frame_reduced_modulus_admissible (E : ZeroDensityData2 L) (F : E.CopyFrame) : IsAdmissibleExtension E.w E.sc F.m F.q₁ := by
  obtain ⟨hA1, hA2⟩ := F.adm
  obtain ⟨hS1, -, -⟩ := F.side
  have hOneLeQOne : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hQOneLeQ : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  refine ⟨?_, ?_⟩
  · have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    rcases Nat.lt_or_ge E.Υ 2 with hUpsilonCase | hUpsilonCase
    · have h1 : E.Υ = 1 := by omega
      rw [F.q₁_eq, h1, Nat.div_one]
      exact hA1
    · have hTwoLeUpsilonReal : (2 : ℝ) ≤ E.Υ := by exact_mod_cast hUpsilonCase
      have ht : 0 ≤ E.sc.Y ^ F.m := pow_nonneg (scale_Y_nonneg E) _
      have hlo : E.sc.lo ≤ (E.Υ : ℝ) :=   by
        rcases le_or_gt E.sc.lo 1 with    h | h
        · exact h.trans (by linarith)
        · have h2 : E.sc.lo ≤ E.sc.lo     ^ 2 := by nlinarith
          refine h2.trans (le_of_eq_of_le rfl ?_)
          have h3 := E.hLoLower
          have h4 : (E.Υ : ℝ) = ((E.p.1.P : ℕ) :     ℝ) ^ E.υ := by
            simp only [ZeroDensityData2.Υ, ZeroDensityData2.P,         Nat.cast_pow]
          rw [h4]
          exact h3
      have hQLtQOneSuccMulUpsilon : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
        have h1 := Nat.lt_div_mul_add     (a := F.q) (b := E.Υ) (by omega)
        rw [← F.q₁_eq] at h1
        have h2 : ((F.q : ℕ) : ℝ) < ((F.q₁ * E.Υ + E.Υ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have hYPowMulUpsilonLeQOne : E.sc.Y ^ F.m * (E.Υ  : ℝ) ≤ F.q₁ := by
        rcases le_or_gt (E.sc.Y ^ F.m     * (E.Υ : ℝ)) 1 with h | h
        · exact h.trans hOneLeQOne
        · have h4 : E.sc.Y ^ F.m * (E.Υ   : ℝ) ^ 4 =
              (E.sc.Y ^ F.m * (E.Υ : ℝ))  * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) := by ring
          have h5 : (E.sc.Y ^ F.m * (E.Υ  : ℝ)) * (E.Υ : ℝ) ^ 2 < (F.q₁ : ℝ) + 1 := by
            have hUpsilonProductLt : (E.sc.Y ^ F.m * (E.Υ : ℝ)) * (E.Υ : ℝ) ^ 2 * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by
              rw [← h4]
              exact lt_of_le_of_lt hS1    hQLtQOneSuccMulUpsilon
            exact lt_of_mul_lt_mul_right  hUpsilonProductLt (by linarith)
          nlinarith
      calc E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) := mul_le_mul_of_nonneg_left hlo ht
        _ ≤ F.q₁ := hYPowMulUpsilonLeQOne
  · refine le_trans ?_ hA2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast hQOneLeQ)) (Nat.cast_nonneg _)

end ConeEstimates

theorem copies_gather_first_moment_eq_zero : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, F.cutAtSix.mean2 = 0 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hon : GaloisWeightFamily.On2 E.g F.m F.y := by
    refine SliceDecomposition.hMapLevels E fun τ j => ?_
    unfold singleDepth
    split_ifs
    · exact F.stage_identity.trans F.r_le
    · exact Nat.zero_le _
  have hXs : ∀ k, Uniform2 (F.coords3 k) :=
    (nondegenerate_family_iff.1 (Locality.nondegenerate_snd_of_pair F.exists_uniform_multiplier_of_lifts)).1
  show (coneSum Finset.univ fun k => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k)).mean2 = 0
  rw [finset_box_sum_first_moment E]
  exact Finset.sum_eq_zero fun k _ => gather_at_first_moment_eq_zero E F.hOneLeM6 F.m_le_n hon (frame_reduced_modulus_admissible E F) (hXs k)

end ZetaTheory.ZeroDensityData2.CopyFrameShift.AuxiliaryBounds12

end
