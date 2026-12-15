/- Reading edition
Bounds valuation increments of joins and meets to prove left continuity of lattice
expression valuations when all filtration thresholds decrease together.
-/

import P.NumberFields.S.StageFrameInvarianceCriteriaPart2

open Filter Topology
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels

private theorem eval_mono2 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : LatticeExpression α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem val_sup_sub_le_of_le {L : Type*} [Lattice L] [ValuedLattice L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := ValuedLattice.val_mono (inf_le_inf h h')
  linarith [ValuedLattice.val_sup_add_val_inf2 a a', ValuedLattice.val_sup_add_val_inf2 b b']

private theorem val_inf_sub_le_add {L : Type*} [Lattice L] [ValuedLattice L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := ValuedLattice.val_mono (sup_le_sup h h')
  linarith [ValuedLattice.val_sup_add_val_inf2 a a', ValuedLattice.val_sup_add_val_inf2 b b']

private theorem tendsto_val_of_monotone_op {L : Type*} [Lattice L] [ValuedLattice L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (hUPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (hWitness : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have hTendsto := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (hWitness.sub_const (val v₀)))
  simp only [sub_self, add_zero] at hTendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendsto ?_ ?_
  · filter_upwards [hUPos, hv₀] with ε h h' using ValuedLattice.val_mono (mono h h')
  · filter_upwards [hUPos, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendsto_val_step_sub {L : Type*} [CompleteValuedLattice L] (y : Filtration2 L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have hGLB : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := CompleteValuedLattice.isGLB_val_iInf (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (ValuedLattice.val_mono (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := hGLB.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (ValuedLattice.val_mono (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem filtration_eval_left_continuous : FiltrationEvalLeftContinuity := by
  intro α L _ x f b
  have low : ∀ z : LatticeExpression α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact eval_mono2 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendsto_val_step_sub (f a) (b a)
  | sup x y hx hy => exact tendsto_val_of_monotone_op (· ⊔ ·) sup_le_sup val_sup_sub_le_of_le (low x) (low y) hx hy
  | inf x y hx hy => exact tendsto_val_of_monotone_op (· ⊓ ·) inf_le_inf val_inf_sub_le_add (low x) (low y) hx hy

end ArithmeticCore.NumberFields.CMFieldProperties2
