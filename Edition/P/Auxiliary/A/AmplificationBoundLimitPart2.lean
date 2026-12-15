/- Reading edition
Defines an explicit exponential bound for amplified tensor values, proves it dominates
powers of the column count, passes to the limit along a filter, and deduces ϱ ≤ B +
ϱ^(1−h/s)·p^(h/s).
-/

module

public import P.Auxiliary.P.PointInsertionAmplificationPart2
public import P.Auxiliary.A.AugmentedMatrixGadgetPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus

def bound (h s L p : ℝ) (n : ℕ) (R G bs normValue : ℝ) : ℝ :=
  (Condition.spreadPenalty R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (normValue ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem exp_le_bound_of_family (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    [Nonempty A] [Nonempty ρ] (a : ι → Compatibility A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hR : 0 ≤ R) (ha : ∀ i, (a i).radius2 ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p)
    (hc : c = 0) (hc' : c' = 0) {a' : ι ⊕ ρ → Compatibility A} (ha' : ∀ j, (appendConstant ρ a j).Reaches (a' j))
    (hY : (matrixPair h (constantFamily ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤
      (matrixPair h (constantFamily ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((matrixPair s (constantFamily ρ A c') a v).ex F s)
        ((matrixPair h (constantFamily ρ A c) a v).ex F h) := by
  subst hc hc'
  have hs0 : 0 < s := hh.trans_le hs
  have hGPos : 0 < G := by nlinarith [Real.pi_pos]
  have hGadgetExEq : ∀ t, 0 < t → (matrixGadget a v).ex F h t G = Real.exp (t * Real.log (Fintype.card A) / G) *
      (matrixPair t (constantFamily ρ A 0) a v).ex F t ^ (t / G) := fun t ht => by
    rw [ex_eq_exp_mul_ex_matrixGadget t a v F rfl ht, le_antisymm (Condition.ex_le_of_subsingleton_Z F _ h t t hGPos)
      (Condition.ex_le_of_subsingleton_Z F _ t h t hGPos)]
    simp only [Condition.ex]
    rw [WeightedTensor.ex_change_scale F ht hGPos, Real.mul_rpow (Real.exp_pos _).le (WeightedTensor.ex_nonneg _ _ _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    have : t * Real.log (Fintype.card A) / G + -(t * Real.log (Fintype.card A)) / t * (t / G) = 0 :=
      by field_simp; ring
    rw [this, Real.exp_zero, one_mul]
  have hg : (augmentedGadget a v).ex F h h h ≤ ((augmentedGadget a v).sub2 .inl).ex F h h h +
      Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) := by
    have hRhoEstimate := (matrix_pair_mono (s := h) (b := constantFamily ρ A 0) (fun k => Compatibility.Reaches.refl2 _) ha'
      (Matrix.fromCols v 1)).ex_le F hh
    rw [ex_eq_exp_mul_ex_matrixGadget h _ _ F rfl hh, ex_eq_exp_mul_ex_matrixGadget h _ _ F rfl hh] at hRhoEstimate hY
    have e1 : Real.exp (-(h * Real.log (Fintype.card A)) / h) *
        Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) = p := by
      rw [← Real.exp_add, neg_div, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne',
        add_comm (Real.log p), neg_add_cancel_left, Real.exp_log hp]
    refine ((augmented_degenerates_fromCols h a v h).ex_le F hh).trans (le_of_mul_le_mul_left ?_
      (Real.exp_pos (-(h * Real.log (Fintype.card A)) / h)))
    rw [mul_add, e1]
    exact hRhoEstimate.trans hY
  have st := Condition.scaledGermValuation (intervalModel_restricts_augmented a v) hg hh hs hR
    (fun l => ((a l.1).norm_le_radius l.2).trans (ha l.1)) hG n
  rw [augmented_sub_inl, Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    hGadgetExEq s hs0, hGadgetExEq h hh] at st
  unfold bound
  generalize Real.log (Fintype.card ρ : ℝ) = L at st ⊢
  generalize Real.log (Fintype.card A : ℝ) = Λ at st
  have e : ∀ x y, Real.exp ((x + y) / G) = Real.exp (x / G) * Real.exp (y / G) := fun x y => by
    rw [add_div, Real.exp_add]
  have h4 : Real.exp (s * Λ / G) = Real.exp (h * Λ / G) * Real.exp ((s - h) * Λ / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add s, mul_add h, mul_add (s - h), e, e, e, h4] at st
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.exp (h * Λ / G) *
    Real.exp ((s - h) * Λ / G))
  convert st using 1 <;> ring

theorem tendsto_bound {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ)
    (n : ℕ) {R G bs normValue : S → ℝ} {baseError limitValue : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s))
    (hbs : Tendsto bs 𝒰 (𝓝 baseError)) (hBpTendsto : Tendsto normValue 𝒰 (𝓝 limitValue)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (normValue σ)) 𝒰
      (𝓝 (bound h s L p n 0 s baseError limitValue)) := by
  have e : ∀ x : ℝ, Tendsto (fun σ => x / G σ) 𝒰 (𝓝 (x / s)) := fun x =>
    tendsto_const_nhds.div hG hs.ne'
  exact ((((hR.const_mul Real.pi).mul_const (Real.log 2)).div hG hs.ne').rexp.pow 2 |>.pow _).mul
    (((e _).rexp.mul ((hbs.rpow (e s) (.inr (div_pos hs hs))).add ((e _).rexp.mul (e _).rexp))).add
      (((hBpTendsto.rpow (e h) (.inr (div_pos hh hs))).mul (e _).rexp).const_mul 2))

theorem le_of_bound_limit {h s ϱ p baseError limitValue : ℝ} (hh : 0 < h) (hs : 0 < s) (hRhoLower3 : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s baseError limitValue) : ϱ ≤ baseError + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ x, Real.exp (x * Real.log y / s) = y ^ (x / s) := fun hy x => by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have q : (s - h) / s = 1 - h / s := by field_simp
  by_contra hlt
  have X : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <| ((Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hh
      |>.atTop_div_const hs)
  obtain ⟨n, hn⟩ := ((X.atTop_mul_const (sub_pos.2 (not_le.1 hlt))).eventually_gt_atTop
    (2 * (limitValue ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  have := H n
  simp only [bound, Condition.spreadPenalty, mul_zero, zero_mul, zero_div, Real.exp_zero, one_pow, one_mul, k hRhoLower3,
    k hp, div_self hs.ne', Real.rpow_one, q] at this
  linarith

theorem le_of_forall_gt2 {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) :
    x ≤ y + c * D ^ e :=
  ge_of_tendsto ((((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add
    y).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] D) _)
    (eventually_nhdsWithin_of_forall fun p hp => H p hp)

end AuxiliaryTheory.PlanarValuation.BlockCalculus
