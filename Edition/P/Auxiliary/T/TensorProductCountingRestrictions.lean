/- Reading edition
Establishes integer and height restrictions among big tensor products and tensor powers,
using fiber counts of index maps to combine sum-height restrictions over sequences of
components.
-/

module

public import P.Auxiliary.S.SumHeightRestrictionCalculus

@[expose] public section

open Finset

namespace AuxiliaryTheory.AsympRestriction

open AuxiliaryResults10

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem intRestricts_bigTensor_const {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    IntRestricts (bigTensor (X := fun _ : κ => X) fun _ => T) (scale2 (Fintype.card κ) T) :=
  IntRestricts.sub' (fun _ f => f ∘ (Fintype.equivFin κ).symm) fun _ =>
    ((Fintype.equivFin κ).symm.prod_comp _).symm

theorem intRestricts_bigTensor_pow_pair (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    IntRestricts (bigTensor fun i => scale2 (n i) (tensor2 (scale2 (a i) S) (scale2 (c i) T)))
      (tensor2 (scale2 (∑ i, n i * a i) S) (scale2 (∑ i, n i * c i) T)) := by
  have e (b : ι → ℕ) : (Σ i, Fin (n i) × Fin (b i)) ≃ Fin (∑ i, n i * b i) :=
    Fintype.equivFinOfCardEq (by simp)
  refine IntRestricts.sub' (fun _ z => (fun p => let s := (e a).symm p; (z s.1 s.2.1).1 s.2.2,
    fun q => let s := (e c).symm q; (z s.1 s.2.1).2 s.2.2)) fun x => ?_
  simp only [bigTensor, scale2, tensor2, prod_mul_distrib, ← Fintype.prod_prod_type']
  simp only [← Fintype.prod_sigma']
  rw [← (e a).symm.prod_comp, ← (e c).symm.prod_comp]

def count2 {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_count_mul {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) :
    ∑ i, count2 ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp only [sum_const, card_univ, smul_eq_mul, count2]

theorem exists_fiber_reindex_bigTensor {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (count2 ω i) → X v, ∀ x,
      bigTensor (X := fun _ => X) (fun l => B (ω l)) x =
        bigTensor (fun i => scale2 (count2 ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ f i k => f ((Fintype.equivFin _).symm k).1, fun x => ?_⟩
  simp only [bigTensor, scale2]
  rw [← Fintype.prod_fiberwise ω]
  exact prod_congr rfl fun i _ => Fintype.prod_equiv (Fintype.equivFin _) _ _ fun l => by
    rw [Equiv.symm_apply_apply, l.2]

variable [Nonempty V]

theorem heightRestricts_tensorPow_of_le {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    HeightRestricts (Real.exp (coeffAbsSum2 T * n)) (scale2 m T) (scale2 n T) :=
  (HeightRestricts.power_le_power hT.1 hT.2 (abs_coeff_le_coeffAbsSum T) h).mono ((pow_le_exp_mul (coeffAbsSum_nonneg T) _).trans
    (Real.exp_le_exp.2 (by gcongr; exacts [coeffAbsSum_nonneg T, Nat.sub_le n m])))

theorem SumHeightRestricts.fixedMultiplicityTensor {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), SumHeightRestricts (K i * Real.exp (η * n)) (H ^ n) (scale2 n (B i))
      (scale2 n (tensor2 (scale2 (a i) S) (scale2 (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    SumHeightRestricts ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (coeffAbsSum2 S * α) * Real.exp (coeffAbsSum2 T * β)))
      (bigTensor (X := fun _ => X) fun l => B (ω l)) (tensor2 (scale2 α S) (scale2 β T)) := by
  obtain ⟨g, hg⟩ := exists_fiber_reindex_bigTensor ω B
  have hj : ∑ i, count2 ω i = j := by simpa using sum_count_mul ω fun _ => 1
  refine ((((SumHeightRestricts.bigTensor fun i => h i (count2 ω i)).trans_intRestricts
    (intRestricts_bigTensor_pow_pair S T (count2 ω) a c)).trans_height_restriction ((heightRestricts_tensorPow_of_le hS ((sum_count_mul ω a).trans_le hα)).tensor2
    (heightRestricts_tensorPow_of_le hT ((sum_count_mul ω c).trans_le hβ)))).sub2 g hg).mono
    (by rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hj])
    (by rw [prod_pow_eq_pow_sum, hj])

end AuxiliaryTheory.AsympRestriction
