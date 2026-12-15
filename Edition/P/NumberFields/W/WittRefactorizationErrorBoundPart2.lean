/- Reading edition
Uses Frobenius compatibility, character series membership in submodules, and branch
evaluation to place the refactorization error in weighted degrees at least p.
-/

import P.NumberFields.W.WittCharacterDualityCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
  AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies MvPolynomial

namespace RefactorizationErrorBound

theorem map_witt_frobenius {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) :
    WittVector.map f (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map f ξ) := by
  ext k
  have hc : (WittVector.map f ξ).coeff = f ∘ ξ.coeff := funext fun j => WittVector.map_coeff _ _ _
  rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius, hc,
    aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem map_iterate_witt_frobenius {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) (i : ℕ) :
    WittVector.map f (iterateWittFrobenius p i ξ) = iterateWittFrobenius p i (WittVector.map f ξ) :=
  Function.Semiconj.iterate_right (fun ξ => map_witt_frobenius f ξ) i ξ

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

theorem witt_character_series_mem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (ξ : WittVector p K) : wittCharacterSeries c n (WittVector.map (algebraMap K S) ξ) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := exists_poly_wittCharacterSeries_eq h0 n ξ ν
  exact hg ▸ aeval_mem h g

theorem witt_character_series_sub_one_mem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ)
    (ξ : WittVector p K) : wittCharacterSeries c n (WittVector.map (algebraMap K S) ξ) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := exists_poly_wittCharacterSeries_eq h0 n ξ ν
  exact hg ▸ aeval_sub_one_mem h hg0

end RefactorizationErrorBound

open RefactorizationErrorBound in
theorem witt_character_reduction (h : BranchSelectorEvaluation) : RefactorizationErrorBound := by
  intro p _ ι _ _ dep c K _ _ A _ _ F D n M ν g hb hc y
  have hp0 : (p : A) = 0 := natCast_eq_zero_of_charP K
  have hWeightedSumImp : ∀ w w' : CoordIndex dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i =>
    wittCharacterSeries c (dep l) (WittVector.map (algebraMap K A) (iterateWittFrobenius p i (y l))) (ν l i) with he
  have h1 : ∏ β : CoordIndex dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [GradedFamilies.prod_index_eq_prod_range fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (CoordinateFamily.map (algebraMap K A) y) (tailWittPolynomial p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p dep c A hp0 _ l i, he]
    exact congrArg (fun ξ => wittCharacterSeries c (dep l) ξ (ν l i)) (map_iterate_witt_frobenius _ (y l) i).symm
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_true _ fun l _ => F.prod_mem_true _ fun i _ =>
      witt_character_series_mem hc.zero (F.pow_mem_true (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_sub_one_mem hWeightedSumImp _ fun l _ => F.prod_sub_one_mem hWeightedSumImp _ fun i hi => ?_
    refine witt_character_series_sub_one_mem hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.pow_mem_true (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact hWeightedSumImp _ _ (hs.prime_le_sum_shift_of_large (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => hWeightedSumImp w w' hw) h4 h3

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
