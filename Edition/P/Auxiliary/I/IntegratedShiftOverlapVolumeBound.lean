/- Reading edition
Bounds the integral of normalized shift overlaps of an antitone family below a lattice
element by its volume, using a general real inequality for antitone functions dominated by
increments of a bounded monotone function.
-/

module
public import P.Analytic.S.SingleModuleReexportI
import P.Auxiliary.L.LatticeVolumeViaLeastUpperBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.GaussianTail
open Closed2 RelShift

theorem antitone_neg_indicator {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 :=
  fun _ _ _ => by dsimp only; split_ifs <;> linarith

theorem integral_le_of_increment_bound {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have hV : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hV' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    (mono.comp fun _ _ h => sub_le_sub_right h φ).intervalIntegrable
  have h₁ := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((hV a c).sub hV') fun t _ => inc t
  rw [intervalIntegral.integral_sub (hV a c) hV', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
  have up := intervalIntegral.integral_mono_on (by linarith : c - φ ≤ c) (hV _ _) intervalIntegrable_const
    fun t _ => le t
  have low := intervalIntegral.integral_mono_on (by linarith : a - φ ≤ a) intervalIntegrable_const (hV _ _)
    fun _ ht => mono ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
  nlinarith

theorem integral_sub_le_of_tail {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key : ∀ s, 0 ≤ s → ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := fun s hs => by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_neg_indicator hm).intervalIntegrable,
      intervalIntegral.integral_div, integral_eq_sum (by linarith) hs (antitone_neg_indicator hm)]
    have h := integral_le_of_increment_bound mono le hφ.le anti inc (by linarith : -s ≤ s)
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : Closed2} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def truncVolume (n : T.Sub ι) (t : ℝ) : ℝ := T.toMeasuredLattice.volume3 (n ⊓ T.scale2 (-t) (T.o.pow ι))

private theorem inf_shift_mem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.scale2 t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (shift_mem_lattice t (T.base_mem_closed ι))

private theorem truncVolume_mono (hn : n ∈ T.L ι) : Monotone (truncVolume n) := fun _ _ h =>
  volume_mono (inf_shift_mem hn _) (inf_shift_mem hn _) (inf_le_inf_left n (shift_antitone (neg_le_neg h) base_pow_mem_closed))

private theorem shiftOverlap_le_truncVolume_sub (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.scale2 (-t) S ≤ n) (hφ : 0 ≤ φ) : T.shiftOverlap S φ ≤ truncVolume n t - truncVolume n (t - φ) := by
  have sub : T.scale2 (-(t - φ)) (T.o.pow ι) ≤ T.scale2 (-t) (T.o.pow ι) := shift_antitone (by linarith) base_pow_mem_closed
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (truncVolume_mono hn (by linarith))) ?_
  rw [truncVolume, truncVolume, ← rel_eq_ofReal_volume_sub (inf_shift_mem hn _) (inf_shift_mem hn _) (inf_le_inf_left n sub)]
  calc T.rel S (T.scale2 φ (T.o.pow ι)) = T.rel (T.scale2 (-t) S) (T.scale2 (-(t - φ)) (T.o.pow ι)) := by
        rw [← rel_tensor_self (-t) hS (shift_unit_mem φ), shift_shift_unit, show -t + φ = -(t - φ) by ring]
    _ ≤ T.rel (n ⊓ T.scale2 (-t) (T.o.pow ι)) (T.scale2 (-(t - φ)) (T.o.pow ι)) :=
        T.toMeasuredSystem.rel_mono_left (le_inf le ((shift_le_shift_iff (-t) hS base_pow_mem_closed).2 ho)) _
    _ = _ := T.toMeasuredSystem.rel_eq_of_inf_eq (by rw [inf_eq_right.2 (inf_le_inf_left n sub), inf_assoc, inf_eq_right.2 sub])

private theorem tendsto_truncVolume_add (hn : n ∈ T.L ι) :
    Tendsto (fun t => truncVolume n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, truncVolume n (-t) + t * Fintype.card ι = -(T.rel (T.scale2 t (T.o.pow ι)) n).toReal := fun t => by
    have hW := shift_mem_lattice t (T.base_mem_closed ι)
    have e' : T.rel (T.scale2 t (T.o.pow ι)) n = T.rel (T.scale2 t (T.o.pow ι)) (n ⊓ T.scale2 t (T.o.pow ι)) := by
      rw [← T.toMeasuredSystem.rel_refl _ n, inf_comm]
    rw [truncVolume, neg_neg, e', rel_eq_ofReal_volume_sub hW (inf_shift_mem hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (volume_mono hW (inf_shift_mem hn t) inf_le_right)),
      volume_shift t (T.base_mem_closed ι), T.toMeasuredLattice.height_origin ι]
    ring
  simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nhds_bot_mono' (T.tails n hn) fun _ => le_add_self)).neg

theorem integral_shiftOverlap_le_volume (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.scale2 (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.shiftOverlap (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.shiftOverlap (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toMeasuredLattice.volume3 n :=
  integral_sub_le_of_tail (V := truncVolume n) (truncVolume_mono hn)
    (fun _ => volume_mono hn (inf_shift_mem hn _) inf_le_left) hφ (Nat.cast_nonneg _) (tendsto_truncVolume_add hn)
    (fun _ _ h => shiftOverlap_mono (ho _) (anti h) hφ.le) (fun t => shiftOverlap_le_truncVolume_sub hn (hA t) (ho t) (le t) hφ.le) int

end AuxiliaryTheory.GaussianTail
