/- Reading edition
Shows batched box representations are stable under reindexing and composes two such
representations across consecutive levels into a representation with bounded branch totals
over products.
-/

module
public import P.Auxiliary.B.BatchedBoxRepresentationsPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma expansion_precomp {D i u m : ℕ} {p : GadgetParams} {X X' A : Type} [Fintype A] {f : X → LaurentPoly} {f' : X → A → LaurentPoly}
    {n : X → A → Bool → ℕ} (h : batchedBoxRep D i p u m f f' n) (r : X' → X) :
    batchedBoxRep D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) :=
  fun x => h (r x)

lemma admissible_scale_of_u_le {p : GadgetParams} {h u u' σ : ℕ} (H : p.AdmissibleScale h u σ) (e : u' ≤ u) : p.AdmissibleScale h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (by gcongr) H.2⟩

lemma card_function_eq_pow (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun

def boundedBranchTotals {PortIndex A : Type} [Fintype PortIndex] (n : A → Bool → ℕ) (σ : ℕ) (a : PortIndex → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma kernel_approx_two_stage_product {Frame2 : Frame} {h i c u m m' σ : ℕ} {p : GadgetParams} {Z BlockData3 PortIndex X A₁ A₂ : Type} [Fintype Z] [Fintype BlockData3]
    [Fintype PortIndex] [Fintype A₁] [Fintype A₂] {f : X → LaurentPoly} {F₁ : X → A₁ → LaurentPoly} {G : X × A₁ → A₂ → LaurentPoly}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : batchedBoxRep Frame2.D i p u m f F₁ fun _ => n₁)
    (E₂ : batchedBoxRep Frame2.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : Frame2.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card PortIndex * (m' + m + u * (p.m + 2)) + Frame2.s ≤ h)
    (hp : p.AdmissibleScale h (card PortIndex * u) σ) (ρ : Z × BlockData3 × BlockData3 → PortIndex → X) :
    kernelApprox Frame2 h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : PortIndex → A₁, ∑ y₂ : PortIndex → A₂,
      indicator2 (boundedBranchTotals n₁ σ y₁ ∧ boundedBranchTotals n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hF₁ := hF.sub2 le_rfl (by omega) (by omega : i + 1 ≤ i + 2)
  have hF₂ := hF.sub2 (by omega : i ≤ i + 1) (by omega) le_rfl
  have R₁ := (batchedBoxRep.abelianProd fun t => expansion_precomp E₁ fun q : Z × BlockData3 × BlockData3 => ρ q t).rw (h := h) (c := c) hF₁
    (by nlinarith [Nat.zero_le (card PortIndex * m')]) hp
  have hn : ∀ q : Z × BlockData3 × BlockData3, ∑ y₁ : PortIndex → A₁, norm2 Frame2.D (indicator2 (boundedBranchTotals n₁ σ y₁) : LaurentPoly) ≤ 2 ^ (card PortIndex * m') := by
    intro q
    calc ∑ y₁ : PortIndex → A₁, norm2 Frame2.D (indicator2 (boundedBranchTotals n₁ σ y₁) : LaurentPoly) ≤ ∑ assignment : PortIndex → A₁, (1 : ℝ) :=
          sum_le_sum fun y _ => norm_indicator_le_one _
      _ = card (PortIndex → A₁) := by simp
      _ ≤ 2 ^ (card PortIndex * m') := by
          rw [card_function_eq_pow, mul_comm, pow_mul]; exact_mod_cast Nat.pow_le_pow_left hA _
  have E₂' := (batchedBoxRep.abelianProd fun t => expansion_precomp E₂ fun x : (Z × BlockData3 × BlockData3) × (PortIndex → A₁) => (ρ x.1 t, x.2 t)).weighted_sum2
    (fun _ y₁ => indicator2 (boundedBranchTotals n₁ σ y₁)) (fun q y₁ => (q, y₁))
    (fun _ y₁ => by unfold indicator2; split_ifs; exacts [by exact_mod_cast VarsInRange.intCast2 (1 : ℤ), VarsInRange.topPath]) hn
  have R₂ := E₂'.rw (h := h) (c := c) hF₂ (by nlinarith) hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  simp only [boundedBranchTotals, ← mul_assoc, indicator_mul, and_comm]

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
