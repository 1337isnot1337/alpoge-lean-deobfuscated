/- Reading edition
Proves a Farkas-type alternative for finitely supported rational vectors, either a
multiple of one vector dominates another modulo a subgroup or a nonnegative real weighting
separates them, via a real pointed cone.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
set_option autoImplicit false

noncomputable section
open Submodule
namespace ProjectiveVarieties2.K

namespace LatticeTools
variable {P : Type} {Γ : AddSubgroup (P →₀ ℚ)} {H K : P →₀ ℚ}

def ratCast : (P →₀ ℚ) →+ (P →₀ ℝ) := Finsupp.mapRange.addMonoidHom (Rat.castHom ℝ).toAddMonoidHom
theorem castReal_apply (y : P →₀ ℚ) (p : P) : ratCast y p = (y p : ℝ) := rfl

theorem den {g : P →₀ ℚ} (h : g ∈ span ℚ (Γ : Set (P →₀ ℚ))) : ∃ N : ℕ, 0 < N ∧ (N : ℚ) • g ∈ Γ := by
  induction h using Submodule.closure_induction with
  | zero => exact ⟨1, one_pos, by simp⟩
  | add a b _ _ p q =>
    obtain ⟨N, hNPos27, p⟩ := p
    obtain ⟨M, M0, q⟩ := q
    refine ⟨N * M, Nat.mul_pos hNPos27 M0, ?_⟩
    convert Γ.add_mem (Γ.nsmul_mem p M) (Γ.nsmul_mem q N) using 1
    push_cast
    module
  | smul_mem r x m =>
    refine ⟨r.den, r.den_pos, ?_⟩
    rw [smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact Γ.zsmul_mem m _

variable (H0 : 0 ≤ H) (u : ∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H)
include u

theorem exists_dominating_lattice (x : P →₀ ℚ) : ∃ g ∈ span ℚ (Γ : Set (P →₀ ℚ)), ∃ c : ℚ, 0 ≤ c ∧ x ≤ g + c • H ∧ 0 ≤ g + c • H := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, zero_mem _, 0, le_rfl, by simp, by simp⟩
  | add a b p q =>
    obtain ⟨g, m, c, c0, p, p'⟩ := p
    obtain ⟨g', m', c', hCNonneg, q, q'⟩ := q
    exact ⟨g + g', add_mem m m', c + c', add_nonneg c0 hCNonneg, (add_le_add p q).trans_eq (by module), (add_nonneg p' q').trans_eq (by module)⟩
  | single p a =>
    obtain ⟨γ, m, c, h⟩ := u p
    have o : (0 : P →₀ ℚ) ≤ Finsupp.single p 1 := Finsupp.single_nonneg.2 zero_le_one
    have l : |a| • Finsupp.single p (1 : ℚ) ≤ |a| • γ + (|a| * c) • H := (smul_le_smul_of_nonneg_left h (abs_nonneg a)).trans_eq (by module)
    refine ⟨|a| • γ, smul_mem _ _ (subset_span m), |a| * c, by positivity, le_trans ?_ l, (smul_nonneg (abs_nonneg a) o).trans l⟩
    rw [Finsupp.smul_single_one]
    exact Finsupp.single_le_single.2 (le_abs_self a)

include H0
theorem filteredWindow {g : P →₀ ℚ} (m : g ∈ span ℚ (Γ : Set (P →₀ ℚ))) {t : ℚ} (t0 : 0 ≤ t) (h : H ≤ g + t • K) : ∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K := by
  obtain ⟨g', m', c, c0, l, -⟩ := exists_dominating_lattice u (-K)
  obtain ⟨N, hNPos27, e⟩ := den (add_mem m (add_mem m' (smul_mem _ c m)))
  have s0 : 0 < t + c * t + 1 := by positivity
  have l' : H ≤ g + (g' + c • g) + (t + c * t + 1) • K := by
    have := add_le_add h (neg_le_iff_add_nonneg.1 (l.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_left h c0))))
    rw [add_zero] at this
    exact this.trans_eq (by module)
  generalize t + c * t + 1 = s at s0 l'
  have n0 := Rat.num_pos.2 s0
  have e1 : (s.num.toNat : ℚ) = s.den * s := by rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg n0.le]
  have o : (1 : ℚ) ≤ N * s.den := by exact_mod_cast Nat.mul_pos hNPos27 s.den_pos
  refine ⟨N * s.num.toNat, Nat.mul_pos hNPos27 (by omega), _, Γ.nsmul_mem e s.den, ((one_smul ℚ H).ge.trans (smul_le_smul_of_nonneg_right o H0)).trans
    ((smul_le_smul_of_nonneg_left l' (zero_le_one.trans o)).trans_eq ?_)⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ (N * s.num.toNat), Nat.cast_mul, e1]
  module

theorem one2 (r : ℝ) (y : P →₀ ℚ) {ε : ℚ} (e0 : 0 < ε) : ∃ q : ℚ, r ≤ q ∧ ∃ g ∈ span ℚ (Γ : Set (P →₀ ℚ)), r • ratCast y ≤ ratCast (q • y + g + ε • H) := by
  obtain ⟨g, m, c, c0, l, l'⟩ := exists_dominating_lattice u (-y)
  have d0 : 0 < ε / (c + 1) := by positivity
  obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_add_of_pos_right r (Rat.cast_pos.2 d0))
  have e : ε = ε / (c + 1) * (c + 1) := (div_mul_cancel₀ _ (by positivity)).symm
  generalize ε / (c + 1) = d at d0 b e
  subst e
  refine ⟨q, a.le, d • g, smul_mem _ _ m, fun p => ?_⟩
  have p1 : -(y p : ℝ) ≤ g p + c * H p := by exact_mod_cast l p
  have p2 : (0 : ℝ) ≤ g p + c * H p := by exact_mod_cast l' p
  have hDHNonneg : (0 : ℝ) ≤ d * H p := by exact_mod_cast mul_nonneg d0.le (H0 p)
  have hLeftMul := mul_le_mul_of_nonneg_left p1 (sub_pos.2 a).le
  have hRightMul := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 b.le) p2
  simp only [Finsupp.smul_apply, Finsupp.add_apply, castReal_apply, smul_eq_mul]
  push_cast
  linarith

theorem exists_rational_approximation {g : P →₀ ℝ} (h : g ∈ span ℝ (ratCast '' (Γ : Set (P →₀ ℚ)))) : ∀ ε : ℚ, 0 < ε → ∃ g' ∈ span ℚ (Γ : Set (P →₀ ℚ)), g ≤ ratCast (g' + ε • H) := by
  induction h using Submodule.closure_induction with
  | zero => exact fun ε e0 => ⟨0, zero_mem _, fun p => by simpa [castReal_apply] using mul_nonneg (Rat.cast_pos (K := ℝ).2 e0).le (Rat.cast_nonneg.2 (H0 p))⟩
  | add a b _ _ p q =>
    intro ε e0
    obtain ⟨g, m, p⟩ := p _ (half_pos e0)
    obtain ⟨g', m', q⟩ := q _ (half_pos e0)
    exact ⟨g + g', add_mem m m', (add_le_add p q).trans_eq (by rw [← map_add]; congr 1; module)⟩
  | smul_mem r x m =>
    obtain ⟨y, m, rfl⟩ := m
    intro ε e0
    obtain ⟨q, -, g, m', l⟩ := one2 H0 u r y e0
    exact ⟨q • y + g, add_mem (smul_mem _ _ (subset_span m)) m', l⟩

omit H0 u
theorem ratCast_smul2 (c : ℚ) (y : P →₀ ℚ) : ratCast (c • y) = (c : ℝ) • ratCast y := Finsupp.ext fun p => by simp [castReal_apply]
theorem castReal_mem_span_real {g : P →₀ ℚ} (h : g ∈ span ℚ (Γ : Set (P →₀ ℚ))) : ratCast g ∈ span ℝ (ratCast '' (Γ : Set (P →₀ ℚ))) := by
  induction h using Submodule.closure_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | smul_mem r x m => rw [ratCast_smul2]; exact smul_mem _ _ (subset_span ⟨x, m, rfl⟩)
theorem val (G : (P →₀ ℝ) →ₗ[ℝ] ℝ) (y : P →₀ ℚ) : (y.sum fun p a => G (Finsupp.single p 1) * a) = G (ratCast y) := by
  conv_rhs => rw [← Finsupp.sum_single y, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
  exact congrArg G (Finsupp.mapRange_single (hf := by simp)).symm

variable (Γ K) in
def dominationCone : PointedCone ℝ (P →₀ ℝ) where
  carrier := {x | ∃ g ∈ span ℝ (ratCast '' (Γ : Set (P →₀ ℚ))), ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ x + g + t • ratCast K}
  zero_mem' := ⟨0, zero_mem _, 0, le_rfl, by simp⟩
  add_mem' := fun ⟨g, m, t, t0, p⟩ ⟨g', m', t', hTNonneg, q⟩ => ⟨g + g', add_mem m m', t + t', add_nonneg t0 hTNonneg, (add_nonneg p q).trans_eq (by module)⟩
  smul_mem' := fun c x ⟨g, m, t, t0, p⟩ => ⟨c.1 • g, smul_mem _ _ m, c.1 * t, mul_nonneg c.2 t0,
    (smul_nonneg c.2 p).trans_eq (by rw [smul_add, smul_add, smul_smul]; rfl)⟩
end LatticeTools

open LatticeTools in
theorem rational_cone_alternative : ImportedAssumptions → RationalConeAlternative := by
  intro _ P Γ H K H0 u
  refine or_iff_not_imp_left.2 fun n => ?_
  have out : -ratCast H ∉ dominationCone Γ K := fun ⟨g, m, t, t0, h⟩ => by
    obtain ⟨g', m', l⟩ := exists_rational_approximation H0 u m (1 / 3) (by norm_num)
    obtain ⟨q, a, g'', m'', l'⟩ := one2 H0 u t K (ε := 1 / 3) (by norm_num)
    refine n (filteredWindow H0 u (smul_mem _ (3 : ℚ) (add_mem m' m'')) (t := 3 * q) (mul_nonneg (by norm_num) (Rat.cast_nonneg.1 (t0.trans a))) fun p => ?_)
    have := (h.trans (add_le_add (add_le_add le_rfl l) l')) p
    simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.zero_apply, castReal_apply, smul_eq_mul] at this ⊢
    have r : (0 : ℚ) ≤ -H p + (g' p + 1 / 3 * H p) + (q * K p + g'' p + 1 / 3 * H p) := by exact_mod_cast this
    linarith
  have h0 : ratCast H ≠ 0 := fun z => out (by rw [z, neg_zero]; exact zero_mem _)
  obtain ⟨G, e, pos⟩ := riesz_extension (dominationCone Γ K) (LinearPMap.mkSpanSingleton (K := ℝ) (ratCast H) (1 : ℝ) h0) (fun ⟨x, m⟩ s => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
    refine le_of_le_of_eq ?_ (LinearPMap.mkSpanSingleton'_apply _ _ _ c m).symm
    refine smul_nonneg (not_lt.1 fun l : c < 0 => out ?_) zero_le_one
    have : (-c)⁻¹ • c • ratCast H ∈ dominationCone Γ K := (dominationCone Γ K).smul_mem (inv_nonneg.2 (neg_pos.2 l).le) s
    rwa [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ l.ne, neg_one_smul] at this) fun y => by
      obtain ⟨g, m, c, -, l, -⟩ := exists_dominating_lattice u (y.mapRange (fun a => ((⌈-a⌉ : ℤ) : ℚ)) (by simp))
      refine ⟨⟨(c : ℝ) • ratCast H, mem_span_singleton.2 ⟨c, rfl⟩⟩, ratCast g, castReal_mem_span_real m, 0, le_rfl, fun p => ?_⟩
      have p1 : ((⌈-y p⌉ : ℤ) : ℚ) ≤ g p + c * H p := l p
      have p2 : ((⌈-y p⌉ : ℤ) : ℝ) ≤ g p + c * H p := by exact_mod_cast p1
      have := Int.le_ceil (-y p)
      simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.zero_apply, castReal_apply, smul_eq_mul]
      linarith
  have z : ∀ γ ∈ Γ, G (ratCast γ) ≤ 0 := fun γ m => by
    have := pos (-ratCast γ) ⟨ratCast γ, subset_span ⟨γ, m, rfl⟩, 0, le_rfl, by simp⟩
    rwa [map_neg, neg_nonneg] at this
  refine ⟨fun p => G (Finsupp.single p 1), fun p => pos _ ⟨0, zero_mem _, 0, le_rfl, by simp⟩, fun γ m => ?_, ?_, ?_⟩ <;> rw [val]
  · have := z _ (Γ.neg_mem m)
    rw [map_neg, map_neg, neg_nonpos] at this
    exact le_antisymm (z γ m) this
  · exact (e ⟨ratCast H, mem_span_singleton_self _⟩).trans (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)
  · have := pos (-ratCast K) ⟨0, zero_mem _, 1, zero_le_one, by simp⟩
    rwa [map_neg, neg_nonneg] at this

end ProjectiveVarieties2.K
