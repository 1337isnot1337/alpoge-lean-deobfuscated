/- Reading edition
Bounds functional values of scheme tensors at labelled breakpoint geometries by entropy
and column count terms, and derives transport plans with prime-weighted valuation defect
estimates for standard schemes.
-/

module

public import P.Auxiliary.S.SchemeTypeModelsPart3
public import P.Auxiliary.P.PrimeLocalFunctionalBoundsPart2
import P.Auxiliary.P.PathLogCountIntegralsPart2
import P.Auxiliary.S.SliceAbsoluteSumBoundPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open MatrixConstruction2
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset BinaryIndex} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem typeWeights_eq_fst (s : PathScheme BinaryIndex ρ κ) (j : ℕ) : schemeWeights s I E j = fun v a => typeWeights s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem tensorModel_ne_zero [Nonempty ρ] {s : PathScheme BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsStandard Q) {j : ℕ}
    (hj : #I ≤ j) :
    schemeTensor s I E j ≠ 0 := by
  intro h0
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := CMFieldProperties2.nonempty_of_card_le2 hj
  have := congrFun h0 (schemeAssignment s I E j r i ω)
  rw [scheme_tensor_assignment, hi r] at this
  simp at this

theorem tensorModel_integral (s : PathScheme BinaryIndex ρ κ) (j : ℕ) : Integral (schemeTensor s I E j) :=
  scheme_tensor_integral

theorem typeClass_sums_eq {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ} (h : typeModel s I E j n τ ≠ 0) :
    ∑ i, colCount τ i = n ∧ ∑ r, trueRowMultiplicity τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exists_admissible_of_slice_ne_zero h
  exact ⟨by rw [← ho.mapVector, sum_counts_eq_length], by rw [← ho.row, sum_counts_eq_length]⟩

private def absSum (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem absSum_nonneg (E : Finset ℝ) : 0 ≤ absSum E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem le_absSum {e : ℝ} (he : e ∈ E) : e ≤ absSum E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

theorem exists_halfPerimeter_bounds (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.halfSupportIntegral (schemeLabels E j L) ∧ Flat.halfSupportIntegral (schemeLabels E j L) ≤ L + K * dyadicScale j := by
  refine ⟨Real.pi * absSum E, fun j L hL => ?_⟩
  have hw : 0 ≤ dyadicScale j := Real.sqrt_nonneg _
  have hδ := mul_nonneg (absSum_nonneg E) hw
  have hDistZeroEqL : dist (0 : EuclideanPlane) !₂[0, L] = L := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq hL]
  have hp := halfSupport_pair (0 : EuclideanPlane) !₂[0, L]
  rw [halfSupport_eq_halfPerimeter, hDistZeroEqL] at hp
  rw [halfSupport_eq_halfPerimeter]
  refine ⟨hDistZeroEqL.symm.le.trans (dist_le_halfPerimeter (Set.finite_range _).isBounded ⟨.inl false, rfl⟩
    ⟨.inl true, rfl⟩), ?_⟩
  have := halfPerimeter_le_of_near (K := Set.range (schemeLabels E j L))
    (Set.finite_range ![0, !₂[0, L]]).isBounded hδ ?_
  · linarith
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨_, ⟨0, rfl⟩, by simpa [schemeLabels] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [schemeLabels] using hδ⟩
  · refine ⟨_, ⟨0, rfl⟩, ?_⟩
    simpa [schemeLabels, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_sq (mul_nonneg (hE e e.2).le hw)] using
      mul_le_mul_of_nonneg_right (le_absSum e.2) hw

section bounds2
variable {s : PathScheme BinaryIndex ρ κ} {j n : ℕ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

private theorem typeModel_chainedConfig (hs : s.IsStandard (Local2 I E)) (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    ChainedSymmetricConfig (typeModel s I E j n τ) (fun e : E => e * dyadicScale j) (absSum E * dyadicScale j)
      (tensorStabilizer (typeModel s I E j n τ)) (stabilizerProjection _) := by
  obtain ⟨-, i, -, -⟩ := exists_admissible_of_slice_ne_zero h
  exact chainedSymmetricConfig (fun c => (hs.1 c).2.1.mono) (absSum_nonneg E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, le_absSum he⟩) h

private theorem logFiber_bottom_le (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    logFiberCard (typeModel s I E j n τ) (.inl false) ≤
    logFiberCard (typeModel s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) := by
  linarith [column_log_support_card_le hn h, balanced_log_count_le_row_support h]

private def fiberConst (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset BinaryIndex) (E : Finset ℝ) : ℝ :=
  absSum E ^ 2 * (2 * (Real.log (Fintype.card (BinaryAssignment I)) + Real.log (Fintype.card ρ) +
    Real.log (Fintype.card κ)))

private theorem logFiber_mul_sq_le (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) (b : Bool) :
    logFiberCard (typeModel s I E j n τ) (.inl b) * (absSum E * dyadicScale j) ^ 2 ≤ fiberConst ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : logFiberCard (typeModel s I E j n τ) (.inl b) ≤
      n * (logBalancedWordCount I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    cases b
    · linarith [column_log_support_card_le hn h, mul_nonneg hn' h1]
    · linarith [row_log_support_le_log_card hn h, mul_nonneg hn' h2]
  have hc : 0 ≤ (n : ℝ) * absSum E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (log_balanced_count_mul_variance_sq_le I j) hc
  have h4 := mul_le_mul_of_nonneg_left (variance_sq_le_two j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (absSum E * dyadicScale j))
  unfold fiberConst
  linarith

private theorem layerIntegral_le (hs : s.IsStandard (Local2 I E)) (hn : 0 < n)
    (h : typeModel s I E j n τ ≠ 0) :
    layerIntegral (typeModel s I E j n τ) (fun e : E => e * dyadicScale j) ≤
      ∑ c, colCount τ c * scaledPathLogCount (s.x c) I j + absSum E * Real.log (Fintype.card κ) * n :=
  support_integral_le_path_cost_sum (fun c => (hs.1 c).2.1) (absSum_nonneg E) (fun _ he => le_absSum he) hn h

private theorem exists_spreadGain (hs : s.IsStandard (Local2 I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → typeModel s I E j n τ ≠ 0 →
    n * L * (logBalancedWordCount I j + Real.log (Fintype.card ρ)) + ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j - D ≤ f →
    HasUniformSpreadGain (typeModel s I E j n τ) (schemeLabels E j L) (f - 1)
      (logFiberCard (typeModel s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := absSum_nonneg E
  have hQ : 0 ≤ fiberConst ρ κ I E := by unfold fiberConst; positivity
  have hMMulCNonneg := mul_nonneg hM hc
  refine ⟨4 * (1 + absSum E * Real.log (Fintype.card κ) + Real.log (Fintype.card κ) +
    fiberConst ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hLowerBound18 := (typeModel_chainedConfig hs hn h).shifted_config_bound (D := D + absSum E * Real.log (Fintype.card κ) * n + 1)
    (δ := n * Real.log (Fintype.card κ)) (Q := fiberConst ρ κ I E * n) hL
    (by nlinarith [mul_nonneg hMMulCNonneg (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) (logFiber_bottom_le hn h)
    (logFiber_mul_sq_le hn h)
  rw [← scheme_labels_eq_scaled_labels E j L] at hLowerBound18
  have h2 := mul_le_mul_of_nonneg_left (row_log_support_le_log_card hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := layerIntegral_le hs hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (hLowerBound18 G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [halfSupport_nonneg k, mul_nonneg hMMulCNonneg hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end bounds2

theorem exists_val_upper_bound {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → typeModel s I E j n τ ≠ 0 →
    G.val (mkLabeled (typeModel s I E j n τ) (schemeLabels E j L)) ≤
      n * L * (logBalancedWordCount I j + ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n)) +
        ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + absSum E * Real.log (Fintype.card κ) +
    fiberConst ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (typeModel_chainedConfig hs hn h).flat_val_le_support_bound G hL
  rw [← scheme_labels_eq_scaled_labels E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (row_log_support_le_entropy hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [logFiber_bottom_le hn h, layerIntegral_le hs hn h, logFiber_mul_sq_le hn h false]

open Classical in
private theorem prime_sum_le_of_spreadGain (C : MinimalFlatLiouvilleData) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → EuclideanPlane} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.halfSupportIntegral y)
    (hLowerBound18 : HasUniformSpreadGain T y (C.F.val (mkLabeled T y) - 1) (logFiberCard T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled T y) - diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral y) T y) ≤ h + j :=
  prime_sum_defect_le C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy hLowerBound18
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

theorem exists_coupling_prime_sum_bound (C : MinimalFlatLiouvilleData) {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → typeModel s I E j n τ ≠ 0 →
      n * L * (logBalancedWordCount I j + Real.log (Fintype.card ρ)) + ∑ i, colCount τ i * scaledPathLogCount (s.x i) I j - D ≤
        C.F.val (mkLabeled (typeModel s I E j n τ) (schemeLabels E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = trueRowMultiplicity τ r) ∧
        (∀ i, ∑ r, π r i = colCount τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mkLabeled (typeModel s I E j n τ) (schemeLabels E j L)) -
          diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (schemeLabels E j L)) (typeModel s I E j n τ) (schemeLabels E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (trueRowMultiplicity τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK0, hK⟩ := exists_spreadGain hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := exists_joint_type_row_fiber_bound hn h
  have hPresentationRowSum (r : ρ) : ∑ i, jointMultiplicity r₀ i₀ r i = trueRowMultiplicity τ r :=
    (sum_joint_count_row r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨jointMultiplicity r₀ i₀, fun r i hEntryNeZero => joint_count_eq_zero_iff.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ hEntryNeZero),
    hPresentationRowSum, fun i => (sum_joint_count_col r₀ i₀ i).trans (congrFun ho.mapVector i), fun S hS => ?_⟩
  obtain ⟨_, hV⟩ := exists_halfPerimeter_bounds fun e he => (hs.1 (i₀ ⟨0, hn⟩)).2.2.1 e he
  have hLPos : (0 : ℝ) < L := by linarith
  have hDAddNNonneg := add_nonneg hD n.cast_nonneg
  have h1 := prime_sum_le_of_spreadGain C scheme_slice_integral h (div_nonneg (mul_nonneg hK0 hDAddNNonneg) hLPos.le)
    (by linarith [(hV j L hLPos.le).1]) (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [weightedConditionalEntropy, entryAbs, hPresentationRowSum] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) hDAddNNonneg) hLPos.le]

end AuxiliaryTheory.PlanarValuation
