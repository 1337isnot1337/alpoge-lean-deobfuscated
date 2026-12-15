/- Reading edition
Combines finiteness of relative sizes, strictness, and shift bounds to prove comparison
lemmas and Riemann-sum approximations of heights along pure lifts of filtrations.
-/

module

public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.B.BoundedTensorSublatticeClosure
public import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace Closed2
variable {T : Closed2} {A B n : T.Sub Unit}

theorem rel_ne_top2 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  MeasuredLattice.rel_ne_top (N := T.toMeasuredLattice) ⟨A, hA⟩ ⟨B, hB⟩

theorem eq_of_le_of_volume_le (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hWitness : T.toMeasuredLattice.volume3 B ≤ T.toMeasuredLattice.volume3 A) : A = B := by
  refine le_antisymm h (T.strict ?_)
  have e := rel_toReal_eq_volume_sub hB hA h
  have z : (T.rel B A).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right (rel_ne_top2 hB hA)

theorem le_of_rel_small (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem rel_shift_eq (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    (T.rel (T.scale2 (-ε) n) n).toReal = ε := by
  have hC := T.closure3 _ hn
  have le : n ≤ T.scale2 (-ε) n := (shift_zero hC).ge.trans (shift_antitone (by linarith) hC)
  rw [rel_toReal_eq_volume_sub (shift_mem_lattice _ hn) hn le, volume_shift _ hn]
  simp

theorem le_of_forall_shift (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale2 (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.scale2 (-ε) n) n ≠ ∞ := fun ε =>
    rel_ne_top2 (shift_mem_lattice _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale2 (-ε) n) n := fun ε hε => by
    simpa only [T.rel_eq_zero_of_le (h ε hε), zero_add] using T.rel_triangle A (T.scale2 (-ε) n) n
  refine le_of_rel_small (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε => ?_
  rw [← rel_shift_eq hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)

theorem Bounded2.scale2 {φ : ℝ} (h : T.Bounded2 n φ) (hn : n ∈ T.C Unit) (t : ℝ) :
    T.Bounded2 (T.scale2 t n) (φ + |t|) := by
  have ho : T.o ∈ T.C Unit := origin_mem_C
  exact ⟨(shift_antitone (by linarith [le_abs_self t]) ho).trans
      ((shift_add5 t φ ho).trans_le ((shift_le_shift_iff t (T.tensorPow_mem _ _ ho) hn).2 h.1)),
    ((shift_le_shift_iff t hn (T.tensorPow_mem _ _ ho)).2 h.2).trans
      ((shift_add5 t (-φ) ho).symm.trans_le (shift_antitone (by linarith [neg_abs_le t]) ho))⟩

end Closed2

namespace IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {y : Filtration2 𝔏} {R φ δ : ℝ}

theorem lift_point_le (hy : y.SupportedIn R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale2 (-β) (v.placeImage (y.step β)) ≤ n) : (v.lubMap y).pt.1 ≤ n := by
  refine Closed2.le_of_rel_small (Closed2.rel_ne_top2 (v.lubMap y).pt.2 hn) fun δ hδ => ?_
  set z := y.discretize δ 0 hδ
  have hz : (v.lubMap z).pt.1 ≤ n := (v.lubMapSpec z (hy.finite_range_discretize hδ)).2 <|
    Set.forall_mem_range.2 fun β =>
      ((Closed2.shift_le_shift_iff _ (v.pure _).1 (v.pure _).1).2 (v.placeImage.mono (Filtration2.discretize_step_le y hδ β))).trans
        (h β)
  have hRelLeLubZ : v.T.rel (v.lubMap y).pt.1 n ≤ v.T.rel (v.lubMap y).pt.1 (v.lubMap z).pt.1 := by
    simpa only [v.T.rel_eq_zero_of_le hz, add_zero] using v.T.rel_triangle _ (v.lubMap z).pt.1 n
  refine (ENNReal.toReal_mono (Closed2.rel_ne_top2 (v.lubMap y).pt.2 (v.lubMap z).pt.2) hRelLeLubZ).trans
    <| (Closed2.rel_le_dist _ _).trans <| (v.lipschitz_map2.dist_le_mul y z).trans ?_
  simpa [v.mass_eq_one] using Filtration2.dist_discretize_le (θ := 0) hδ y

theorem abs_pairing_sub_le_dist (y y' : Filtration2 𝔏) {n} (h0 : v.volume3 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n ImportedChain.o := by
  have key := (v.center_properties y y').2.2.2.2 n ImportedChain.o h0 v.height_origin
  simp only [v.busemann_origin, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact Filtration2.dist_truncation_le2 v.mass_eq_one y y'

theorem abs_pairing_sub_le_norm (y : Filtration2 𝔏) {n n'} (h0 : v.volume3 n = 0) (hZero10 : v.volume3 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * norm2 y * dist n n' := by
  have busemann_zero_left : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.busemann_smul_shift 0 0 0 m
  have key := (v.center_properties y 0).2.2.2.2 n n' h0 hZero10
  simp only [busemann_zero_left, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact Filtration2.dist_truncation_le2 v.mass_eq_one y 0

theorem heightAt_lift_bot (n : v.T.toMeasuredLattice.X) : v.T.heightAt (v.placeImage ⊥) n.pt.1 = 0 := by
  rw [v.lift_bot]
  exact Closed2.heightAt_bot n.pt.2

theorem heightAt_lift_top {n : v.T.toMeasuredLattice.X} (h0 : v.volume3 n = 0) :
    v.T.heightAt (v.placeImage ⊤) n.pt.1 = 0 := by
  have e := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at e
  rw [v.lift_top2, e, show v.T.toMeasuredLattice.volume3 n.pt.1 = 0 from h0, mul_zero]

theorem abs_heightAt_lift_sub {n : v.T.toMeasuredLattice.X} (hb : v.T.Bounded2 n.pt.1 φ) {S S' : 𝔏}
    (h : S ≤ S') :
    |v.T.heightAt (v.placeImage S') n.pt.1 - v.T.heightAt (v.placeImage S) n.pt.1| ≤ φ * (val S' - val S) := by
  simpa only [v.valFrobenius] using
    Closed2.abs_heightAt_sub_le (v.pure S) (v.pure S') (v.placeImage.mono h) n.pt.2 hb

theorem pairing_riemann_sum (hy : y.SupportedIn R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toMeasuredLattice.X}
    (h0 : v.volume3 n = 0) (hb : v.T.Bounded2 n.pt.1 φ) {C : ℤ → 𝔏}
    (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i) (high : ∀ i : ℤ, C i ≤ y.step (i * δ))
    {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.heightAt (v.placeImage (C i)) n.pt.1| ≤
      δ * (2 * dist n ImportedChain.o + φ) := by
  set z := y.discretize δ 0 hδ
  have hz : v.b z n =
      δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.heightAt (v.placeImage (y.step (i * δ))) n.pt.1 := by
    rw [v.busemann_eq_integral z (hy.finite_range_discretize hδ) n h0]
    exact hy.integral_discretize_eq_sum hδ (fun S => v.T.heightAt (v.placeImage S) n.pt.1) (v.heightAt_lift_bot n)
      (v.heightAt_lift_top h0) hK
  have move : |v.b y n - v.b z n| ≤ 2 * δ * dist n ImportedChain.o :=
    (v.abs_pairing_sub_le_dist y z h0).trans (by
    gcongr; simpa [v.mass_eq_one] using Filtration2.dist_discretize_le (θ := 0) hδ y)
  have hValStep := sum_Ioc_sub_succ (fun i : ℤ => val (y.step (i * δ))) (-K) (2 * K)
  rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring] at hValStep
  have vb : ∀ a b : 𝔏, val a - val b ≤ 1 := fun a b => by
    linarith [CompleteValuedLattice.val_le_total a, CompleteValuedLattice.val_nonneg b, v.mass_eq_one]
  have steps : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K,
      (v.T.heightAt (v.placeImage (y.step (i * δ))) n.pt.1 - v.T.heightAt (v.placeImage (C i)) n.pt.1)| ≤ φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
      (v.abs_heightAt_lift_sub hb (high i)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (ValuedLattice.val_mono (low i)) _) hφ)).trans ?_
    rw [← Finset.mul_sum, hValStep]
    exact mul_le_of_le_one_right hφ (vb _ _)
  rw [Finset.sum_sub_distrib, abs_le] at steps
  rw [abs_le] at move ⊢
  have u := mul_le_mul_of_nonneg_left steps.2 hδ.le
  have w := mul_le_mul_of_nonneg_left steps.1 hδ.le
  constructor <;> linarith

end IndexSet

end AuxiliaryTheory
