/- Reading edition
Proves centering preserves heights and local corrections, centered points have zero first
moment, and box sums of quantized rational approximations keep controlled adjusted heights
with an explicit logarithmic loss.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

section Arith
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem adjustedD_eq_height_sub_support_sum (ν : ArithmeticModel.LocalPointData A) (y : A.M.F) : d.adjustedD ν y = d.D y - weightedSum8 ν y := rfl

theorem height_centered (y : A.M.F) : d.D y.center2 = d.D y := by
  have h := d.D_smul_translate 1 (-y.mean2) y
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [Filtration2.center2]
  exact h

theorem weightedSupportSum_centered (ν : ArithmeticModel.LocalPointData A) (y : A.M.F) : weightedSum8 ν y.center2 = weightedSum8 ν y := by
  unfold weightedSum8
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := (A.pl ℓ).busemann_smul_shift 1 (-y.mean2) y (ν.n ℓ)
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [Filtration2.center2, h]

theorem adjustedD_centered (ν : ArithmeticModel.LocalPointData A) (y : A.M.F) : d.adjustedD ν y.center2 = d.adjustedD ν y := by
  rw [adjustedD_eq_height_sub_support_sum, adjustedD_eq_height_sub_support_sum, height_centered, weightedSupportSum_centered]

theorem supportWeight_nonneg (ν : ArithmeticModel.LocalPointData A) : 0 ≤ supportWeight ν :=
  Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) dist_nonneg

theorem weightedSupportSum_lipschitz (ν : ArithmeticModel.LocalPointData A) (y y' : A.M.F) :
    |weightedSum8 ν y - weightedSum8 ν y'| ≤ dist y y' * supportWeight ν := by
  unfold weightedSum8 supportWeight
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have hLogEllNonneg : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have key := ((A.pl ℓ).center_properties y y').2.2.2.2 (ν.n ℓ) ImportedChain.o (ν.volume3 ℓ) (A.pl ℓ).height_origin
  simp only [(A.pl ℓ).busemann_origin, sub_zero] at key
  have hc : dist y.center2 y'.center2 ≤ dist y y' := Filtration2.dist_truncation_le (mass_sub_eq_one A) y y'
  calc |Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) - Real.log ℓ * (A.pl ℓ).b y' (ν.n ℓ)|
      = Real.log ℓ * |(A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b y' (ν.n ℓ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hLogEllNonneg]
    _ ≤ Real.log ℓ * (dist y y' * dist (ν.n ℓ) ImportedChain.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hLogEllNonneg
    _ = dist y y' * (Real.log ℓ * dist (ν.n ℓ) ImportedChain.o) := by ring

theorem dist_centered_self (y : A.M.F) : dist y.center2 y = |y.mean2| := by
  rw [dist_comm]
  exact EffectiveMixedShimuraModelForm.FiltrationApproximation.dist_centered_eq_abs_first_moment (mass_sub_eq_one A) y

theorem firstMoment_centered_eq_zero (y : A.M.F) : y.center2.mean2 = 0 := Filtration2.degree_truncation (mass_sub_eq_one A) y

theorem firstMoment_finsetBoxSum {σ : Type} (s : Finset σ) (p : σ → A.M.F) : (coneSum s p).mean2 = ∑ i ∈ s, (p i).mean2 := by
  have key : ∀ l : List A.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem busemann_zero_left (ℓ : Nat.Primes) (n : A.X ℓ) : (A.pl ℓ).b 0 n = 0 := by
  have h := (A.pl ℓ).busemann_smul_shift 0 0 (0 : A.M.F) n
  rw [MetricCone.smul_zero2, Filtration2.translate_zero, NNReal.coe_zero, zero_mul] at h
  exact h

theorem adjustedD_zero (ν : ArithmeticModel.LocalPointData A) : d.adjustedD ν 0 = 0 := by
  rw [adjustedD_eq_height_sub_support_sum, d.D_zero]
  simp [weightedSum8, busemann_zero_left]

end Arith

theorem GridBounded.mono' {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {δ R R' : ℝ} (h : GridBounded y δ R) (hR : R ≤ R') :
    GridBounded y δ R' := by
  have h' : IsBoundedBy y R' := IsBoundedBy.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : Setup2)

theorem exists_grid_approx_of_path_approx {x : w.A.M.F} {R B e δ : ℝ} (hx : w.PathApproximation x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.A.M.F, w.A.isFiniteBasic q ∧ GridBounded q δ (R + 2) ∧ w.d.D q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.mean2| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, hApproxBound⟩ := hy.discretize w.additionLawsExistIff hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], hApproxBound⟩

theorem adjustedD_list_box_sum_bound {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.A.M.F, l.length ≤ N → (∀ q ∈ l, w.A.isFiniteBasic q ∧ GridBounded q δ (R + 2)) →
      w.A.isFiniteBasic (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → GridBounded (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : ArithmeticModel.LocalPointData w.A, w.d.adjustedD ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.d.adjustedD ν)).sum + l.length * (2000 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨ArithmeticModel.isFiniteBasic.topPath, fun h => absurd rfl h, fun ν => ?_⟩
    simp [adjustedD_zero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hRAddTwoLeS : R + 2 ≤ S := by rw [hS]; nlinarith
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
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
      refine ⟨hx.1.box hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := GridBounded.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.d.adjustedD_boxplus_le ν w.additionLawsExistIff.box hδ (by linarith) hx.1 hl.1 (GridBounded.mono' hx.2 hRAddTwoLeS) (GridBounded.mono' hm hLenMulLe)
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end ZeroEstimates
