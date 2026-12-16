/- Reading edition
At points n with relativeVolume zero, bound changes in the Busemann slope v.b.
Under the support and point bounds, approximate v.b y n by a heightAt sum over a
mesh of size δ. The error is at most δ times (2 dist n o + φ).
-/

module

public import P.Auxiliary.P.PlacesAndBusemannFunctions
public import P.Auxiliary.C.ConvexClosureOfBoundedSublattices
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace Closed2
variable {T : Closed2} {A B n : T.Sub Unit}

theorem rel_ne_top2 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.rel_triangle A _ B)

theorem eq_of_le_of_volume_le (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hVolLe : T.toMeasuredLattice.relativeVolume B ≤ T.toMeasuredLattice.relativeVolume A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.strictMono_volume Unit lt).not_ge hVolLe)

theorem le_of_rel_small (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem rel_shift_eq (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.scale2 (-ε) n) n).toReal = ε := by
  have hC := T.lattice_le_closed _ hn
  have le : n ≤ T.scale2 (-ε) n := (shift_zero hC).ge.trans (shift_antitone (by linarith) hC)
  have := stepIndex_eq_volume_sub (shift_mem_lattice (-ε) hn) hn
  rw [stepIndex, T.rel_eq_zero_of_le le, volume_shift _ hn] at this
  simpa using this

theorem le_of_forall_shift (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale2 (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale2 (-ε) n) n := fun ε hε =>
    (T.rel_triangle A _ n).trans (by rw [T.rel_eq_zero_of_le (h ε hε), zero_add])
  have fin := fun ε => rel_ne_top2 (shift_mem_lattice (-ε) hn) hn
  exact le_of_rel_small (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (rel_shift_eq hn hε.le).le

theorem Bounded2.scale2 {φ : ℝ} (h : T.Bounded2 n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.Bounded2 (T.scale2 t n) (φ + |t|) := by
  have ho := fun s => T.scale_mem s _ (origin_mem_C (T := T))
  constructor
  · refine (shift_antitone (show t + φ ≤ _ by linarith [le_abs_self t]) origin_mem_C).trans ?_
    rw [shift_add5 _ _ origin_mem_C]
    exact (scale_le_scale_iff t (ho _) hn).2 h.1
  · refine le_trans ?_ (shift_antitone (show _ ≤ t + -φ by linarith [neg_abs_le t]) origin_mem_C)
    rw [shift_add5 _ _ origin_mem_C]
    exact (scale_le_scale_iff t hn (ho _)).2 h.2
end Closed2

namespace FiltrationPlace
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏) {y : Filtration2 𝔏} {R φ δ : ℝ}

theorem lift_point_le (hy : y.SupportedIn R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale2 (-β) (v.placeImage (y.step β)) ≤ n) : (v.filtrationLift y).pt.1 ≤ n := by
  refine Closed2.le_of_rel_small (Closed2.rel_ne_top2 (v.filtrationLift y).pt.2 hn) fun δ hδ => ?_
  have le : (v.filtrationLift (y.discretize δ 0 hδ)).pt.1 ≤ n := by
    refine (v.filtrationLift_isLUB _ (hy.finite_range_discretize hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((Closed2.scale_le_scale_iff _ (v.pure _).1 (v.pure _).1).2 (v.placeImage.mono (Filtration2.discretize_step_le y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.filtrationLift y).pt.1 n ≤ v.T.rel (v.filtrationLift y).pt.1 (v.filtrationLift (y.discretize δ 0 hδ)).pt.1 :=
    (v.T.rel_triangle _ _ n).trans (by rw [v.T.rel_eq_zero_of_le le, add_zero])
  have h₂ := v.lipschitz_filtrationLift.dist_le_mul y (y.discretize δ 0 hδ)
  have h₃ := Filtration2.dist_discretize_le (θ := 0) hδ y
  rw [v.mass_eq_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (Closed2.rel_ne_top2 (v.filtrationLift y).pt.2 (v.filtrationLift _).pt.2) h₁).trans
    ((Closed2.rel_le_dist _ _).trans (h₂.trans h₃))

theorem abs_pairing_sub_le_dist (y y' : Filtration2 𝔏) {n} (h0 : v.relativeVolume n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n IntegrableChain.o := by
  have h := (v.centeredLift_bounds y y').2.2.2.2 n IntegrableChain.o h0 v.height_origin
  rw [v.busemann_origin, v.busemann_origin, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_centerByFirstMoment_le_twice v.mass_eq_one y y') dist_nonneg)

theorem abs_pairing_sub_le_norm (y : Filtration2 𝔏) {n n'} (h0 : v.relativeVolume n = 0) (hZero10 : v.relativeVolume n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * norm2 y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.busemann_smul_shift 0 0 0 n
  have h := (v.centeredLift_bounds y 0).2.2.2.2 n n' h0 hZero10
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_centerByFirstMoment_le_twice v.mass_eq_one y 0) dist_nonneg)

theorem heightAt_lift_bot (n : v.T.toMeasuredLattice.X) : v.T.heightAt (v.placeImage ⊥) n.pt.1 = 0 := by
  rw [v.lift_bot, Closed2.heightAt_bot n.pt.2]

theorem heightAt_lift_top {n : v.T.toMeasuredLattice.X} (h0 : v.relativeVolume n = 0) : v.T.heightAt (v.placeImage ⊤) n.pt.1 = 0 := by
  have := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at this
  rw [v.lift_top2, this]
  exact mul_eq_zero_of_right _ h0

theorem abs_heightAt_lift_sub {n : v.T.toMeasuredLattice.X} (hb : v.T.Bounded2 n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.heightAt (v.placeImage S') n.pt.1 - v.T.heightAt (v.placeImage S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.growthRate_placeImage, ← v.growthRate_placeImage]
  exact Closed2.abs_heightAt_sub_le (v.pure S) (v.pure S') (v.placeImage.mono h) n.pt.2 hb

theorem pairing_riemann_sum (hy : y.SupportedIn R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toMeasuredLattice.X} (h0 : v.relativeVolume n = 0)
    (hb : v.T.Bounded2 n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.heightAt (v.placeImage (C i)) n.pt.1| ≤
      δ * (2 * dist n IntegrableChain.o + φ) := by
  have h₁ := v.abs_pairing_sub_le_dist y (y.discretize δ 0 hδ) h0
  have h₂ := Filtration2.dist_discretize_le (θ := 0) hδ y
  rw [v.mass_eq_one, Real.sqrt_one, mul_one] at h₂
  rw [v.busemann_eq_integral _ (hy.finite_range_discretize hδ) n h0, hy.integral_discretize_eq_sum hδ (fun S => v.T.heightAt (v.placeImage S) n.pt.1)
    (v.heightAt_lift_bot n) (v.heightAt_lift_top h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.heightAt (v.placeImage (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.heightAt (v.placeImage (C i)) n.pt.1| ≤ φ := by
    have hStepInterval := sum_Ioc_sub_succ (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at hStepInterval
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.abs_heightAt_lift_sub hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (ValuedLattice.val_mono (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, hStepInterval]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CompleteValuedLattice.val_le_total (y.step ((-K + 1 : ℤ) * δ)), CompleteValuedLattice.val_nonneg (y.step ((K + 1 : ℤ) * δ)),
            v.mass_eq_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := IntegrableChain.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end FiltrationPlace

end AuxiliaryTheory
