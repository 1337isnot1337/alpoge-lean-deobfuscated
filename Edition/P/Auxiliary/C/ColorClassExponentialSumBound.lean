/- Reading edition
Shows ∑ exp(γ i / g) ≤ exp(Γ / g) persists for 0 < G ≤ g. For v₀ ∈ S with 0 < G ≤
halfSupportIntegral on S and colors agreeing across S where a.T ≠ 0, bounds ∑
exp(eval3 / G) over nonzero restrictions to distinct colors by exp(a.eval3 F / G).
-/

module

public import P.Auxiliary.S.StackedConfigurationValueAdditivity
import P.Auxiliary.W.WeightedValueOfIndexedTensorSums

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor MultiplicitySlices
open Flat (halfSupportIntegral)

theorem exp_sum_le_of_scale_le {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G) (h : G ≤ g)
    (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) : ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hsplit (x : ℝ) : Real.exp (x / G) = Real.exp (x / g) * Real.exp (x * (1 / G - 1 / g)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hle (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) ≤ ∑ i, Real.exp (γ i / g) * Real.exp (Γ * (1 / G - 1 / g)) :=
        sum_le_sum fun i _ => by
          rw [hsplit]
          gcongr
          exact hle i
    _ ≤ Real.exp (Γ / G) := by
        rw [← sum_mul, hsplit Γ]
        gcongr

theorem sum_exp_restricted_value_le (F : Flat) (a : WeightedTensor) {M ι : Type} [DecidableEq M] [Fintype ι] (S : Finset a.V)
    (c : ∀ v, a.X v → M) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ halfSupportIntegral fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0) (he : Function.Injective e) :
    ∑ i, Real.exp ((a.withTensor2 fun x => if c v₀ (x v₀) = e i then a.T x else 0).eval3 F / G) ≤
      Real.exp (a.eval3 F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simpa using (Real.exp_pos _).le
  set T : ι → (∀ v, a.X v) → ℚ := fun i x => if c v₀ (x v₀) = e i then a.T x else 0
  rw [← g_eq_half_support_integral F] at h
  have hg := hG.trans_le h
  have h1 := log_sum_exp_le_weighted_val_tagged F.toTensorValuation T a.y S hT hg i₀ fun v x => a.wt v x.1
  have hp (z : ∀ v, a.X v × ι) (hz : subsetTaggedSum S i₀ T z ≠ 0) (v : a.V) :
      if v ∈ S then c v (z v).1 = e (z v).2 else (z v).2 = i₀ := by
    rw [indexed_sum_apply_of_mem h₀] at hz
    obtain ⟨⟨h2, h3⟩, h4⟩ := ite_ne_right_iff.1 hz
    obtain ⟨h5, hNe⟩ := ite_ne_right_iff.1 h4
    split_ifs with hvS
    · rw [h2 v hvS, ← h5]
      exact hc _ hNe v hvS v₀ h₀
    · exact h3 v hvS
  have h2 := (ofFlat F.toTensorValuation a.y).weighted_val_masked_comap_le (indexed_sum_ne_zero ⟨v₀, h₀⟩ (hT i₀))
    (fun v x => if v ∈ S then c v x.1 = e x.2 else x.2 = i₀) (fun _ x => x.1) (T := a.T) (fun z hz => ?_) hp a.wt
  · have h3 := h1.trans h2
    rw [← le_div_iff₀' hg, Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)] at h3
    have h4 := mul_le_mul_of_nonneg_right (exp_sum_le_of_scale_le hG h h3) (Real.exp_pos (a.w0 / G)).le
    rw [sum_mul] at h4
    simp only [eval3, add_div, Real.exp_add]
    exact h4
  · have hS (v) (hvS : v ∈ S) : c v (z v).1 = e (z v).2 := (ite_eq_left hvS).mp (hz v)
    rw [indexed_sum_apply_of_mem h₀]
    by_cases h0 : a.T (fun v => (z v).1) = 0
    · simp only [T, h0, ite_self]
    · rw [ite_eq_left ⟨fun u hu => he ((hS u hu).symm.trans ((hc _ h0 u hu v₀ h₀).trans (hS v₀ h₀))),
        fun u hu => (ite_eq_right hu).mp (hz u)⟩]
      exact ite_eq_left (hS v₀ h₀)

end AuxiliaryTheory.PlanarValuation.StackedPowers
