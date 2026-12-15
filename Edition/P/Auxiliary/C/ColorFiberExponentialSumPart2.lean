/- Reading edition
Shows exponential sums controlled at a larger scale remain controlled at a smaller one,
and deduces that color-restricted fibers of a tensor have exponential evaluations summing
below the whole tensor.
-/

module

public import P.Auxiliary.S.StackAndPowerEvaluationPart2
import P.Auxiliary.I.IndexedSumMultiplicitySlicesPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor MultiplicitySlices
open Flat (halfSupportIntegral)

theorem exp_sum_le_of_scale_le {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G)
    (h : G ≤ g) (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) :
    ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg : 0 < g := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hγ (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) = ∑ i, Real.exp (γ i / g) * Real.exp (γ i * (1 / G - 1 / g)) :=
        sum_congr rfl fun i _ => by rw [← Real.exp_add]; ring_nf
    _ ≤ (∑ i, Real.exp (γ i / g)) * Real.exp (Γ * (1 / G - 1 / g)) := by
        rw [sum_mul]; gcongr with i; exact hγ i
    _ ≤ Real.exp (Γ / G) := by
        grw [hs]; rw [← Real.exp_add]; ring_nf; rfl

theorem sum_exp_restricted_value_le (F : Flat) (a : WeightedTensor) {M ι : Type} [DecidableEq M] [Fintype ι]
    (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ halfSupportIntegral fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0)
    (he : Function.Injective e) :
    ∑ i, Real.exp ((a.withTensor2 fun x => if c v₀ (x v₀) = e i then a.T x else 0).eval3 F / G) ≤
      Real.exp (a.eval3 F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  have hg : 0 < F.g fun v : S => a.y v := by rw [g_eq_half_support_integral]; exact hG.trans_le h
  have key := MultiplicitySlices.log_sum_exp_le_weighted_val_tagged (S := S) (m₀ := i₀) F.toTensorValuation a.y hT hg
    (fun v z => a.wt v z.1)
  have hp := (ofFlat F.toTensorValuation a.y).weighted_val_masked_comap_le (T := a.T) (indexed_sum_ne_zero (m₀ := i₀) ⟨v₀, h₀⟩
      (T := fun i x => if c v₀ (x v₀) = e i then a.T x else 0) (hT i₀))
    (fun v z => if v ∈ S then c v z.1 = e z.2 else z.2 = i₀) (fun _ => Prod.fst) ?_ ?_ a.wt
  · have hs := (Real.log_le_iff_le_exp (sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)).1
      ((le_div_iff₀ hg).2 (by linarith [key.trans hp]))
    have := exp_sum_le_of_scale_le hG (by rwa [g_eq_half_support_integral]) hs
    simp only [eval3, withTensor2, add_div, Real.exp_add, ← sum_mul]
    gcongr; exact this
  · intro z hz
    rw [indexed_sum_apply_of_mem h₀]
    by_cases hx : a.T (fun v => (z v).1) = 0
    · simp [hx]
    have hCEqEOnS (u) (hu : u ∈ S) : c u (z u).1 = e (z u).2 := by simpa [hu] using hz u
    rw [ite_eq_left ⟨fun u hu => he ((hCEqEOnS u hu).symm.trans ((hc _ hx u hu v₀ h₀).trans (hCEqEOnS v₀ h₀))),
      fun u hu => by simpa [hu] using hz u⟩]
    simp [hCEqEOnS v₀ h₀]
  · intro z hz v
    rw [indexed_sum_apply_of_mem h₀] at hz
    split_ifs at hz with hFirstCase hLowerLe3 <;> try exact absurd rfl hz
    split_ifs with hMem
    · rw [hFirstCase.1 v hMem, ← hLowerLe3]; exact hc _ hz v hMem v₀ h₀
    · exact hFirstCase.2 v hMem

end AuxiliaryTheory.PlanarValuation.StackedPowers
