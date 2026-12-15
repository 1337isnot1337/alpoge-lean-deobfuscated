/- Reading edition
Shows that truncating a decreasing profile by a constant stays a decreasing profile, and
that the lattice meet of a layered digit sum with level t equals the layered sum of the
truncated profile.
-/

module
public import P.AuxiliaryBounds.C.CutOutOfPairedLayeredSums
import P.AuxiliaryBounds.N.NondegenerateSequenceExistence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

namespace LocalLemmas

theorem isDecreasingProfile_min_const (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem admissible_cut_out (ha : IsDecreasingProfile n a) (i : ℕ) : isAdmissibleWeight p (ZeroEstimates.cut2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have hWindowMeasurable : MeasurableSet (admissibleInterval p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (supportedWeight_intervalIndicator (p := p)).1.1
  refine ⟨(hm i).indicator hWindowMeasurable, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem norm_meet_layeredDigitSum_le (ha : IsDecreasingProfile n a) (t : ℝ≥0) (hE : Uniform2 E) :
    norm2 (PrimeCoordinates.meet2 W t (layeredDigitSum S n a) E) ≤ norm2 (layeredDigitSum S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : SampleDomain → ZMod (p ^ 0)), layeredDigitSum S 0 c L = 0 := by
      intro c L
      simp [layeredDigitSum, coneSum]
    unfold PrimeCoordinates.meet2
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, partitionElement_const, MetricCone.smul_zero2, MetricCone.zero_box, EventMeasure.stabilizer_proj_eq_of_fixed2 (fun g _ => action_zero g), MetricCone.normOf_zero]
      exact MetricCone.normOf_nonneg _
    · rw [MetricCone.normOf_zero]
      exact MetricCone.normOf_nonneg _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨hEFirst, hEMid, hELast⟩ := exists_nondegenerate_sequence_from hE
    have hModelIntLePow := EvalBounds.model_integral_le_pow D t (fun i => admissible_cut_out ha i) (by have := S.hSevenLeP4; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (equivariant_polar_layered_digit_sum S ha).eqv (fun L hL => cone_construction_compatible S ha hL) hELast
    rw [hEMid] at hModelIntLePow
    have hcap : ((fun _ _ => t) ⊓ fun i => ZeroEstimates.cut2 p (a i)) = fun i => ZeroEstimates.cut2 p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ admissibleInterval p
      · simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ, min_comm]
      · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
    have hApproxProp := (cone_construction_compatible S (isDecreasingProfile_min_const ha t) hE).extendedGroupLaw.2.1
    have hsq : norm2 (PrimeCoordinates.meet2 W t (layeredDigitSum S (m + 1) a) E) ^ 2 ≤
        norm2 (layeredDigitSum S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [hApproxProp]
      have hd := asymptotic_dist_nonneg (prefixPartitionSum W (m + 1) E) (PrimeCoordinates.meet2 W t (layeredDigitSum S (m + 1) a) E)
        (digitWeightedSum D (m + 1) ((fun _ _ => t) ⊓ fun i => ZeroEstimates.cut2 p (a i)) E)
      rw [hcap] at hModelIntLePow hd
      nlinarith [sq_nonneg (asymptoticDist (prefixPartitionSum W (m + 1) E) (PrimeCoordinates.meet2 W t (layeredDigitSum S (m + 1) a) E)
        (digitWeightedSum D (m + 1) (fun i => ZeroEstimates.cut2 p fun μ => min (a i μ) t) E))]
    nlinarith [MetricCone.normOf_nonneg (PrimeCoordinates.meet2 W t (layeredDigitSum S (m + 1) a) E),
      MetricCone.normOf_nonneg (layeredDigitSum S (m + 1) (fun i μ => min (a i μ) t) E)]

end LocalLemmas

theorem meet_layeredDigitSum_eq_truncated (ha : IsDecreasingProfile n a) (t : ℝ≥0) (hE : Uniform2 E) :
    PrimeCoordinates.meet2 W t (layeredDigitSum S n a) E = layeredDigitSum S n (fun i μ => min (a i μ) t) E := by
  have hC := LocalLemmas.norm_meet_layeredDigitSum_le S ha t hE
  have hb : IsDecreasingProfile n fun i μ => min (a i μ) t := LocalLemmas.isDecreasingProfile_min_const ha t
  obtain ⟨E', hEPrimeNondeg, hind⟩ := PrimeCoordinates.exists_nondegenerate_indep (ZMod (p ^ n)) hE.1
  have hPairNondeg : Uniform2 (pair2 E E') := nondegenerate_pair_iff.2 ⟨hE, hEPrimeNondeg, hind.symm⟩
  set q := layeredDigitSum S n fun i μ => min (a i μ) t with hq
  set S' : SampleDomain → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := layeredDigitSum S n a E' ⊞₂ t • partitionValue W S' with hu
  have hm : PrimeCoordinates.meet2 W t (layeredDigitSum S n a) E = stabilizerProj E u := projected_shift_eq_of_pair (W := W) (equivariant_polar_layered_digit_sum S ha).eqv t hPairNondeg
  rw [hm] at hC ⊢
  have hQSpec : EquivariantPolarFamily q := equivariant_polar_layered_digit_sum S hb
  have hbt : ∀ μ ∈ admissibleInterval p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have hQLeScale : Le q fun E => t • partitionValue W E := layeredDigitSum_le_const_smul S hb hbt
  have hLocSPrime : Loc S' := by
    obtain ⟨I, hI⟩ := hPairNondeg.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [pair2, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have hDetSPrime : determinedBy S' (pair2 E E') := Locality.determined_comp (pair2 E E') fun z => z.1 + z.2
  have hFixedEPrime : Invariant2 (pair2 E E') (layeredDigitSum S n a E') := ((equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion hEPrimeNondeg).mono (Locality.snd_factors_through_pair E E')
  have hFixedPart : Invariant2 (pair2 E E') (t • partitionValue W S') := EventMeasure.fixed_smul ((partitionElement_fixedByStabilizer (W := W) hLocSPrime).mono hDetSPrime) t
  have hFixedU : Invariant2 (pair2 E E') u := EventMeasure.fixed_box hFixedEPrime hFixedPart
  have L1 : ApproxShiftInvariant 0 q (pair2 E E') (fun z => z.1 + z.2) (t • partitionValue W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (Locality.factors_through_self B) hDetSPrime
    exact (dist_eq_zero.2 (layeredDigitSum_shift_absorbed S (fun z => z) hb hbt hB hiS)).le
  have hShiftInvAdd : ApproxShiftInvariant 0 q (pair2 E E') (fun z => z.1 + z.2) u := by
    have h := ApproxShiftInvariant.box hQSpec hFixedPart hFixedEPrime L1
    rwa [MetricCone.box_comm (t • partitionValue W S')] at h
  have L2 : ApproxShiftInvariant 0 q (pair2 E E') (fun z => -z.2) (layeredDigitSum S n a E') := by
    intro B hB hi
    have hPairBENondeg : Uniform2 (pair2 B E') := nondegenerate_pair_iff.2 ⟨hB, hEPrimeNondeg, hi.mono (Locality.factors_through_self B) (Locality.snd_factors_through_pair E E')⟩
    have hPairBNegNondeg : Uniform2 (pair2 B fun ω => -E' ω) := Uniform2.of_same_fibres hPairBENondeg (by
      intro ω ω'
      simp [pair2, Prod.mk.injEq, neg_inj])
    have h1 := weighted_sum_mono S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) hPairBNegNondeg
    rw [layered_digit_sum_neg S ha hEPrimeNondeg] at h1
    exact (dist_eq_zero.2 h1).le
  have hShiftInvNeg : ApproxShiftInvariant 0 q (pair2 E E') (fun z => -z.2) u := ApproxShiftInvariant.box hQSpec hFixedEPrime hFixedPart L2
  have hshift : ApproxShiftInvariant 0 q (pair2 E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.shearMatrix hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : SampleDomain → ZMod (p ^ n) := fun ω => B ω + -E' ω with hBOneDef
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (hShiftInvAdd B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (hShiftInvNeg B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [hBOneDef]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : norm2 (q E) ^ 2 - 0 * norm2 (q E) ≤ pairing2 (q E) u :=
    gram_lower_of_approx_shift (f := Prod.fst) hQSpec hQLeScale hPairNondeg.1 hE hFixedU hshift
  have hQEMemFixed : q E ∈ {y : W.M.F | Invariant2 E y} := hQSpec.eqv.perm_apply_eq_of_fixes_torsion hE
  have hB : pairing2 u (q E) ≤ pairing2 (stabilizerProj E u) (q E) :=
    (subcone_projection_estimates (stabilizer_fixed_closed_subcone E).1 (stabilizer_fixed_closed_subcone E).2 u).2.2.1 (q E) hQEMemFixed
  have hd := MetricCone.dist_sq_eq_norm_sq_sub_inner (stabilizerProj E u) (q E)
  rw [MetricCone.inner_comm (q E) u] at hA
  have hsq : dist (stabilizerProj E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [MetricCone.normOf_nonneg (stabilizerProj E u), MetricCone.normOf_nonneg (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := stabilizerProj E u) (y := q E)])

end ZeroEstimates.Cone
