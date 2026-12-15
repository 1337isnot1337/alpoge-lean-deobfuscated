/- Reading edition
Shows the locally adjusted height is unchanged by centering, is Lipschitz in the weighted
support, vanishes at zero, and controls finite box sums of quantized approximating points.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.C.ConeHeightCenteringLemmas
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem adjustedD_eq_height_sub_support_sum (ν : h.LocalPointData) (y : h.W.M.F) : h.adjustedD ν y = h.negativeDegreeIntegral y - weightedSum8 ν y := rfl

theorem height_centered (y : h.W.M.F) : h.negativeDegreeIntegral y.center2 = h.negativeDegreeIntegral y := by
  have e := h.height_smul_translate 1 (-y.mean2) y
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [Filtration2.center2]
  exact e

private theorem submodule_mass_eq_one : mass2 (h.W.M.Sub Unit) = 1 := by
  rw [FiniteRankModel.lattice_unitDim_eq]
  exact h.W.mass

private theorem logPrimeWeight_nonneg (p : Place2 L) : 0 ≤ h.logPrimeWeight p := by
  unfold Ext.logPrimeWeight
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

variable {h}

theorem weightedSupportSum_centered (ν : h.LocalPointData) (y : h.W.M.F) : weightedSum8 ν y.center2 = weightedSum8 ν y := by
  unfold weightedSum8
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := (h.stageFactor p).busemann_smul_shift 1 (-y.mean2) y (ν.n p)
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [Filtration2.center2, e]

variable (h) in
theorem adjustedD_centered (ν : h.LocalPointData) (y : h.W.M.F) : h.adjustedD ν y.center2 = h.adjustedD ν y := by
  rw [adjustedD_eq_height_sub_support_sum, adjustedD_eq_height_sub_support_sum, height_centered, weightedSupportSum_centered]

theorem supportWeight_nonneg (ν : h.LocalPointData) : 0 ≤ h.supportWeight ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (logPrimeWeight_nonneg h p) dist_nonneg

theorem weightedSupportSum_lipschitz (ν : h.LocalPointData) (y y' : h.W.M.F) :
    |weightedSum8 ν y - weightedSum8 ν y'| ≤ dist y y' * h.supportWeight ν := by
  unfold weightedSum8 LocalExpansionData.supportWeight
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ h.logPrimeWeight p := logPrimeWeight_nonneg h p
  have key := ((h.stageFactor p).center_properties y y').2.2.2.2 (ν.n p) ImportedChain.o (ν.volume3 p) (h.stageFactor p).height_origin
  simp only [(h.stageFactor p).busemann_origin, sub_zero] at key
  have hc : dist y.center2 y'.center2 ≤ dist y y' := Filtration2.dist_truncation_le (submodule_mass_eq_one h) y y'
  calc |h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p) - h.logPrimeWeight p * (h.stageFactor p).b y' (ν.n p)|
      = h.logPrimeWeight p * |(h.stageFactor p).b y (ν.n p) - (h.stageFactor p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.logPrimeWeight p * (dist y y' * dist (ν.n p) ImportedChain.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hw
    _ = dist y y' * (h.logPrimeWeight p * dist (ν.n p) ImportedChain.o) := by ring

theorem dist_centered_self (y : h.W.M.F) : dist y.center2 y = |y.mean2| := by
  rw [dist_comm]
  exact EffectiveMixedShimuraModelForm.FiltrationApproximation.dist_centered_eq_abs_first_moment (submodule_mass_eq_one h) y

theorem firstMoment_finsetBoxSum {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (coneSum s p).mean2 = ∑ i ∈ s, (p i).mean2 := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem busemann_zero_left (p : Place2 L) (n : (h.stageFactor p).T.toMeasuredLattice.X) : (h.stageFactor p).b 0 n = 0 := by
  have e := (h.stageFactor p).busemann_smul_shift 0 0 (0 : h.W.M.F) n
  rw [MetricCone.smul_zero2, Filtration2.translate_zero, NNReal.coe_zero, zero_mul] at e
  exact e

variable (h) in
theorem adjustedD_zero (ν : h.LocalPointData) : h.adjustedD ν 0 = 0 := by
  rw [adjustedD_eq_height_sub_support_sum, h.height_zero2]
  simp [weightedSum8, busemann_zero_left]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem exists_grid_approx_of_path_approx {x : w.W.M.F} {R B e δ : ℝ} (hx : w.PathApproximation x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.isFiniteBasic q ∧ GridBounded q δ (R + 2) ∧ w.negativeDegreeIntegral q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.mean2| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, hqBound⟩ := hy.discretize hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], hqBound⟩

theorem adjustedD_list_box_sum_bound {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.isFiniteBasic q ∧ GridBounded q δ (R + 2)) →
      w.isFiniteBasic (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → GridBounded (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.LocalPointData, w.adjustedD ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.adjustedD ν)).sum + l.length * (w.supportedSet * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.topPath.fin, fun h => absurd rfl h, fun ν => ?_⟩
    simp [adjustedD_zero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hRLeS : R + 2 ≤ S := by rw [hS]; nlinarith
    have hc : (0 : ℝ) ≤ w.supportedSet := by linarith [w.reduction8.hundred]
    have hK : 0 ≤ w.supportedSet * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, box_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have hLenMulLe : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨w.is_finite_basic_box hx.1 hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := GridBounded.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.reduction8.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (GridBounded.mono' hx.2 hRLeS)
          (GridBounded.mono' hm hLenMulLe) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at h
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end ZeroEstimates.Field.Quantitative2
