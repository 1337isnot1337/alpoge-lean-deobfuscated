/- Reading edition
Let φ > 0 and n ∈ T.L ι. For antitone A in T.C ι below T.o.pow ι with scale2 (−b)
(A b) ≤ n, set f(b) = shiftOverlap (A b) φ / φ minus |ι| for b < 0 and use the
quotient alone otherwise. If f is integrable then ∫ f ≤ relativeVolume n + |ι|φ.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
import P.Auxiliary.V.VolumeOfShiftedFiltrationSuprema

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.GrowthRateBounds
open Closed2 LatticeGrowth

theorem antitone_neg_indicator {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_le_of_increment_bound {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hShiftIntegrable : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub hShiftIntegrable) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) hShiftIntegrable, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have hIntegralMono := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top hIntegralMono
  linarith

theorem integral_sub_le_of_tail {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_le_of_increment_bound mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_neg_indicator hm).intervalIntegrable,
    integral_ite_lt_zero hc' hc (antitone_neg_indicator hm), intervalIntegral.integral_div]
  linarith

variable {T : Closed2} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def truncVolume (n : T.Sub ι) (t : ℝ) : ℝ := T.toMeasuredLattice.relativeVolume (n ⊓ T.scale2 (-t) (T.o.pow ι))

private theorem inf_shift_mem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.scale2 t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (shift_mem_lattice t (T.base_pow_mem ι))

private theorem truncVolume_mono (hn : n ∈ T.L ι) : Monotone (truncVolume n) := fun _ _ h =>
  volume_mono (inf_shift_mem hn _) (inf_shift_mem hn _) (inf_le_inf_left n (shift_antitone (neg_le_neg h) base_pow_mem_closed))

private theorem shiftOverlap_le_truncVolume_sub (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.scale2 (-t) S ≤ n) (hφ : 0 ≤ φ) : T.shiftOverlap S φ ≤ truncVolume n t - truncVolume n (t - φ) := by
  have low : T.scale2 (-(t - φ)) (T.o.pow ι) ≤ T.scale2 (-t) (T.o.pow ι) := shift_antitone (by linarith) base_pow_mem_closed
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (truncVolume_mono hn (sub_le_self t hφ))) ?_
  rw [truncVolume, truncVolume, ← rel_eq_ofReal_volume_sub (inf_shift_mem hn _) (inf_shift_mem hn _) (inf_le_inf_left n low),
    ← rel_scale_scale (-t) hS (shift_unit_mem φ), shift_shift_unit, show -t + φ = -(t - φ) by ring]
  refine (T.rel_mono_left (le_inf le ((scale_le_scale_iff _ hS base_pow_mem_closed).2 ho)) _).trans_eq (T.rel_eq_of_inf_eq ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendsto_truncVolume_add (hn : n ∈ T.L ι) :
    Tendsto (fun t => truncVolume n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := shift_mem_lattice t (T.base_pow_mem ι)
    rw [Function.comp_apply, ← T.rel_inf_right, inf_comm, rel_eq_ofReal_volume_sub ht (inf_shift_mem hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (volume_mono ht (inf_shift_mem hn t) inf_le_right)), volume_shift t (T.base_pow_mem ι),
      MeasuredLattice.height_origin, truncVolume, neg_neg]
    ring

theorem integral_shiftOverlap_le_volume (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.scale2 (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.shiftOverlap (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.shiftOverlap (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toMeasuredLattice.relativeVolume n :=
  integral_sub_le_of_tail (truncVolume_mono hn) (fun _ => volume_mono hn (inf_shift_mem hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendsto_truncVolume_add hn) (fun x _ h => shiftOverlap_mono (ho x) (anti h) hφ.le)
    (fun b => shiftOverlap_le_truncVolume_sub hn (hA b) (ho b) (le b) hφ.le) int

end AuxiliaryTheory.GrowthRateBounds
