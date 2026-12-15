/- Reading edition
Uses distance bounds for finite box sums to control changes in gathered points and their
sums when corresponding integer lifts agree with high probability.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.G.GoodCombinedPointAssemblyAndStability
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

namespace DepthScaling

theorem dist_foldr_box_add_le_sum2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (u v : ι → X) :
    ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    exact (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_finset_box_sum_le_sum2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_add_le_sum2 u v _

theorem nondegenerate_const_unit2 {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) : Uniform2 fun o (_ : Unit) => E o := by
  have h' := Locality.nondegenerate_comp_equiv h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem finset_box_sum_unit_one_smul {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x : X) :
    (coneSum Finset.univ fun _ : Unit => (1 : ℝ≥0) • x) = x := by
  rw [finset_box_sum_eq_single2 Finset.univ _ (Finset.mem_univ ()) fun i _ hi => absurd (Subsingleton.elim i ()) hi]
  exact one_smul _ _

theorem scale_bounds_of_shift_chain_condition (hc : 1 ≤ c) {m : ℕ} {a : GaloisWeightFamily L} (ha : ShiftChainCondition w sc c B m a) :
    w.Support2 sc.ω ∧ w.supportedSet ≤ sc.T ∧ 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo ∧ 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hInvBetaLeTau⟩, -⟩, ⟨⟨-, -, hTPowLeBeta, hlo, -, -, -, -⟩, hScaleCond, hcLarge⟩⟩, -, -⟩ := ha
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hCLeTenthPow : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have hCLogTNonneg : w.supportedSet ≤ sc.T := hCLeTenthPow.trans hcLarge
  have h4 : 4 * w.supportedSet ≤ sc.T := by
    rcases le_or_gt w.supportedSet 25 with h | h
    · linarith
    · have h2 : w.supportedSet ^ 2 ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
      nlinarith
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta (by linarith)
  have hBetaTLeLo : g.β * sc.T ≤ sc.lo :=
    (le_of_eq (pow_one _).symm).trans ((pow_le_pow_right₀ hOneLeBetaT hc).trans hlo)
  have hBetaPos : 0 < g.β := by linarith
  have hTLeTauMulLo : sc.T ≤ sc.τ * sc.lo := by
    calc sc.T = g.β⁻¹ * (g.β * sc.T) := by field_simp
      _ ≤ sc.τ * sc.lo := mul_le_mul hInvBetaLeTau hBetaTLeLo (by linarith) sc.tauPos.le
  exact ⟨hScaleCond.2.1, hCLogTNonneg, by linarith, by linarith⟩

end DepthScaling

theorem dist_gather_le_twenty_mul_error (hc : 1 ≤ c) {m q q' : ℕ} [NeZero q] [NeZero q'] {a : GaloisWeightFamily L}
    (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q') {X : SampleDomain → ResidueVector w.D q}
    {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X) (hX' : Uniform2 X')
    (h : prob (fun o => w.galoisIntegerLift 1 X o ≠ w.galoisIntegerLift 1 X' o) ≤ sc.τ / 2) :
    dist (R.evalOrZero a q X) (R.evalOrZero a q' X') ≤ 20 * sc.e := by
  classical
  obtain ⟨hIn, hCLogTNonneg, hScaleBound, hOneLeLo⟩ := DepthScaling.scale_bounds_of_shift_chain_condition hc ha
  have hn : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds ha.1 ha.2.1
  have hTν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith [sc.hundred_le_T]
  have t1 := R.hApproximation8 m (fun _ : Unit => a) (fun _ => q) (fun _ => X) (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have t2 := R.hApproximation8 m (fun _ : Unit => a) (fun _ => q') (fun _ => X') (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  rw [DepthScaling.finset_box_sum_unit_one_smul] at t1 t2
  have hτ := sc.tauPos
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hExistsEForPrime : ∀ P ∈ (InfiniteDepthScaling.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain →
      ZMod ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n),
      w.conjugatesNearResidues P (InfiniteDepthScaling.depth sc m).n ((InfiniteDepthScaling.depth sc m).τ / 4) E (fun _ => w.galoisIntegerLift 1 X) := by
    intro P hP
    have hPs : P ∈ w.SubFamily := hIn hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hYNonneg : (0 : ℝ) ≤ sc.Y := (Nat.cast_nonneg _).trans hPLeY
    have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hPPowLeYPow : (P : ℝ) ^ (InfiniteDepthScaling.depth sc m).n ≤ sc.Y ^ m := by
      rw [hn]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY m
    have hYPowNonneg : (0 : ℝ) ≤ sc.Y ^ m := pow_nonneg hYNonneg m
    have hYPowMulLoLeQ : sc.Y ^ m * sc.lo ≤ q := hq.1
    have hPPowLeQ : (P : ℝ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right hYPowNonneg hOneLeLo
      linarith
    have hPQ : (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q := by exact_mod_cast hPPowLeQ
    obtain ⟨E, hEProperty, hEBound⟩ := w.exists_conjugates_near_residues hPs (InfiniteDepthScaling.depth sc m).n q hPQ (fun _ => le_rfl)
      (fun _ : Unit => X) (DepthScaling.nondegenerate_const_unit2 hX)
    refine ⟨E, hEProperty, fun α τ' => (hEBound α τ').trans ?_⟩
    show (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4
    push_cast
    rw [div_le_iff₀ hQPos]
    have e1 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ (InfiniteDepthScaling.depth sc m).n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
      mul_le_mul_of_nonneg_left hPPowLeYPow hCardDNonneg
    have e2 : (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.Y ^ m * (sc.τ * sc.lo) / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hScaleBound hYPowNonneg]
    have hScaledYPowLeTauQ : sc.Y ^ m * (sc.τ * sc.lo) / 4 ≤ sc.τ / 4 * q := by
      have := mul_le_mul_of_nonneg_left hYPowMulLoLeQ (by linarith : (0 : ℝ) ≤ sc.τ / 4)
      nlinarith
    linarith
  have hMismatchProbBound : ∀ α : Unit, prob (fun o => w.galoisIntegerLift 1 X o ≠ w.galoisIntegerLift 1 X' o) ≤ (InfiniteDepthScaling.depth sc m).τ / 2 := by
    intro _
    show _ ≤ sc.τ / 2
    linarith
  exact ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint.dist_le2 (w := w) (sc := InfiniteDepthScaling.depth sc m) t1 t2 hIn hCLogTNonneg hMismatchProbBound hExistsEForPrime

theorem twenty_mul_error_le_error_mul_sq (sc : InfiniteDepthScaling) : 20 * sc.e ≤ sc.e * sc.T ^ 2 := by
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have h2 : (20 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem dist_gather_le_of_lifts_close {m q q' : ℕ} [NeZero q] [NeZero q'] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q') {X : SampleDomain → ResidueVector w.D q} {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X)
    (hX' : Uniform2 X') (h : prob (fun o => w.galoisIntegerLift 1 X o ≠ w.galoisIntegerLift 1 X' o) ≤ sc.τ / 2) :
    dist (R.evalOrZero a q X) (R.evalOrZero a q' X') ≤ sc.e * sc.T ^ 2 :=
  (R.dist_gather_le_twenty_mul_error hc ha hq hq' hX hX' h).trans (twenty_mul_error_le_error_mul_sq sc)

theorem dist_gather_box_sum_of_lifts_close {ν : Type} [Fintype ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → GaloisWeightFamily L} (hc : 1 ≤ c) (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ha : ∀ i, ShiftChainCondition w sc c B m (a i))
    (hq : ∀ i, IsAdmissibleExtension w sc m (q i)) (hq' : ∀ i, IsAdmissibleExtension w sc m (q' i)) {X : ∀ i, SampleDomain → ResidueVector w.D (q i)}
    {X' : ∀ i, SampleDomain → ResidueVector w.D (q' i)} (hX : ∀ i, Uniform2 (X i)) (hX' : ∀ i, Uniform2 (X' i))
    (h : ∀ i, prob (fun o => w.galoisIntegerLift 1 (X i) o ≠ w.galoisIntegerLift 1 (X' i) o) ≤ sc.τ / 2) :
    dist (coneSum Finset.univ fun i => R.evalOrZero (a i) (q i) (X i))
      (coneSum Finset.univ fun i => R.evalOrZero (a i) (q' i) (X' i)) ≤ sc.e * sc.T ^ 2 := by
  have he := sc.tPowInvPos
  have hT := sc.hundred_le_T
  calc _ ≤ ∑ i, dist (R.evalOrZero (a i) (q i) (X i)) (R.evalOrZero (a i) (q' i) (X' i)) := DepthScaling.dist_finset_box_sum_le_sum2 _ _ _
    _ ≤ ∑ _i : ν, 20 * sc.e :=
        Finset.sum_le_sum fun i _ => R.dist_gather_le_twenty_mul_error hc (ha i) (hq i) (hq' i) (hX i) (hX' i) (h i)
    _ = (Fintype.card ν : ℝ) * (20 * sc.e) := by simp
    _ ≤ sc.T * (20 * sc.e) := mul_le_mul_of_nonneg_right hν (by linarith)
    _ ≤ sc.e * sc.T ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ sc.T)) (by linarith : (0 : ℝ) ≤ sc.T - 20)]

end ZetaTheory.RealizationSystem
