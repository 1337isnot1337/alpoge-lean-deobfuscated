/- Reading edition
If a map G(w,·) is τ-equidistributed for every w, constructs a nondegenerate variable
independent of Z that equals G(W,X) except with probability at most τ.
-/

module
public import P.AuxiliaryBounds.I.IdealCosetBranchCertificates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.EnergyEquidistribution
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem exists_independent_coupling_of_equidistributed {Γ Δ Θ ρ : Type} [Fintype Γ] [Fintype Δ] [Fintype ρ] [Nonempty ρ] [DecidableEq ρ]
    {W : SampleDomain → Γ} {X : SampleDomain → Δ} {Z : SampleDomain → Θ} (hW : Loc W) (hX : Uniform2 X) (hi : Indep X W) (hDataZ : determinedBy Z W)
    (G : Γ → Δ → ρ) {τ : ℝ}
    (hG : ∀ (w : Γ) (S : Finset ρ), ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ ≤
      (S.card : ℝ) / Fintype.card ρ + τ) :
    ∃ E : SampleDomain → ρ, Uniform2 E ∧ Indep E Z ∧ prob (fun o => E o ≠ G (W o) (X o)) ≤ τ := by
  classical
  have hLocZ : Loc Z := by
    obtain ⟨I, hI⟩ := hW
    exact ⟨I, fun x y h => hDataZ x y (hI h)⟩
  have hV : Loc fun o => G (W o) (X o) := FiniteProbability.loc_comp_binary hW hX.1 G
  refine FiniteProbability.exists_fresh_conditional_samples hLocZ hV fun A => ?_
  have key : ∀ w : Γ, prob (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) ≤
      (𝔼 c : ρ, prob fun o => (Z o, c) ∈ A ∧ W o = w) + τ * prob (fun o => W o = w) := by
    intro w
    by_cases hw : ∃ o, W o = w
    · obtain ⟨point, hPoint⟩ := hw
      set S : Finset ρ := Finset.univ.filter fun r => (Z point, r) ∈ A with hS
      have hz : ∀ o, W o = w → Z o = Z point := fun o ho => hDataZ o point (ho.trans hPoint.symm)
      have h1 : prob (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) =
          prob (fun o => G w (X o) ∈ S ∧ W o = w) := by
        apply FiniteProbability.prob_congr
        intro o
        constructor
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h', ← h']
          exact h
        · rintro ⟨h, h'⟩
          refine ⟨?_, h'⟩
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rw [hz o h', h']
          exact h
      have h2 : prob (fun o => G w (X o) ∈ S ∧ W o = w) =
          prob (fun o => G w (X o) ∈ S) * prob (fun o => W o = w) :=
        FiniteProbability.prob_and_eq_of_indep hi (fun x => G w x ∈ S) w
      have h3 : prob (fun o => G w (X o) ∈ S) =
          ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ := by
        rw [FiniteProbability.prob_eq_average_indicator hX (fun x => G w x ∈ S), Fintype.expect_eq_sum_div_card]
        congr 1
        convert Finset.sum_boole (R := ℝ) (fun i => G w i ∈ S) Finset.univ using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : G w i ∈ S <;> simp [h]
      have h4 : ∀ c : ρ, prob (fun o => (Z o, c) ∈ A ∧ W o = w) =
          if c ∈ S then prob (fun o => W o = w) else 0 := by
        intro c
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceIte]
          apply FiniteProbability.prob_congr
          intro o
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨by rw [hz o h]; exact hc, h⟩
        · simp only [hc, ↓reduceIte]
          apply FiniteProbability.prob_eq_zero_of_impossible
          rintro o ⟨h, h'⟩
          apply hc
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hz o h']
          exact h
      have h5 : (𝔼 c : ρ, prob fun o => (Z o, c) ∈ A ∧ W o = w) =
          (S.card : ℝ) / Fintype.card ρ * prob (fun o => W o = w) := by
        simp_rw [h4]
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h1, h2, h3, h5]
      have hp := FiniteProbability.prob_nonneg (fun o => W o = w)
      calc ((Finset.univ.filter fun x => G w x ∈ S).card : ℝ) / Fintype.card Δ * prob (fun o => W o = w)
          ≤ ((S.card : ℝ) / Fintype.card ρ + τ) * prob (fun o => W o = w) :=
            mul_le_mul_of_nonneg_right (hG w S) hp
        _ = (S.card : ℝ) / Fintype.card ρ * prob (fun o => W o = w) + τ * prob (fun o => W o = w) := by ring
    · push Not at hw
      have e1 : prob (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w) = 0 :=
        FiniteProbability.prob_eq_zero_of_impossible fun o h => hw o h.2
      have e2 : ∀ c : ρ, prob (fun o => (Z o, c) ∈ A ∧ W o = w) = 0 := fun c =>
        FiniteProbability.prob_eq_zero_of_impossible fun o h => hw o h.2
      have hFiberProbZero : prob (fun o => W o = w) = 0 := FiniteProbability.prob_eq_zero_of_impossible hw
      simp [e1, e2, hFiberProbZero]
  have hLocPairMem : Loc fun o => (Z o, G (W o) (X o)) ∈ A := FiniteProbability.loc_comp_binary hLocZ hV fun a b => (a, b) ∈ A
  have hLocSectionMem : ∀ c : ρ, Loc fun o => (Z o, c) ∈ A := fun c =>
    FiniteProbability.loc_comp_binary hLocZ (FiniteProbability.loc_const c) fun a b => (a, b) ∈ A
  rw [FiniteProbability.prob_eq_sum_over_fibers hLocPairMem hW (s := Finset.univ) (fun _ => Finset.mem_univ _)]
  have hC : ∀ c : ρ, prob (fun o => (Z o, c) ∈ A) = ∑ w, prob (fun o => (Z o, c) ∈ A ∧ W o = w) := fun c =>
    FiniteProbability.prob_eq_sum_over_fibers (hLocSectionMem c) hW (fun _ => Finset.mem_univ _)
  have hSumFiberProbEqOne : ∑ w, prob (fun o => W o = w) = 1 := by
    have h := FiniteProbability.prob_eq_sum_over_fibers (A := fun _ => True) (FiniteProbability.loc_const True) hW (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
    rw [FiniteProbability.prob_true] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro w _
    apply FiniteProbability.prob_congr
    intro o
    simp
  calc ∑ w, prob (fun o => (Z o, G (W o) (X o)) ∈ A ∧ W o = w)
      ≤ ∑ w, ((𝔼 c : ρ, prob fun o => (Z o, c) ∈ A ∧ W o = w) + τ * prob (fun o => W o = w)) :=
        Finset.sum_le_sum fun w _ => key w
    _ = (𝔼 c : ρ, prob fun o => (Z o, c) ∈ A) + τ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumFiberProbEqOne, mul_one]
        congr 1
        simp_rw [hC]
        rw [Finset.expect_sum_comm]

end ZeroEstimates.Field.Quantitative2.EnergyEquidistribution
