/- Reading edition
Defines block exponents and cut-outs, proves restriction lowers exponents, block sums are
subadditive or superadditive under scale conditions, and develops a relative comparison
order closed under transitivity and adding blocks.
-/

module

public import P.Auxiliary.B.BlockCalculusFoundationsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus
open Flat (halfSupportIntegral)

def coreSides (L : Type) [DecidableEq L] : Finset (CellSide L) := {.o, .z}

theorem o_mem_coreSides {L : Type} [DecidableEq L] : CellSide.o ∈ coreSides L := by
  simp [coreSides]

theorem LabelSpace.h_le_spread_core (H : LabelSpace) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    h ≤ halfSupportIntegral fun v : coreSides H.L => H.stageFactor h s v :=
  (dist_zero_vertical hh).symm.le.trans
    (dist_le_spread (fun v : coreSides H.L => H.stageFactor h s v) ⟨.o, o_mem_coreSides⟩ ⟨.z, by simp [coreSides]⟩)

theorem LabelSpace.spread_stageFactor_le (H : LabelSpace) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) :
    halfSupportIntegral (H.stageFactor h s) ≤ s + Real.pi * R :=
  spread_le_add_pi_mul _ (hh.trans hs) hR fun v => by
    cases v with
    | o => exact .inl (by simpa [LabelSpace.stageFactor] using hR)
    | z => exact .inr ⟨h, ⟨hh, hs⟩, rfl⟩
    | t => exact .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩
    | auxiliaryBlockCompatibility l => exact .inl (hd l)

namespace Condition
variable {H : LabelSpace} {K : Type} [Fintype K] {A B C : Condition H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : Condition H K) (F : Flat) (h s G : ℝ) : ℝ := (A.toTensor3 h s).ex F G

theorem RatRestricts.ex_le (hr : A.RatRestricts B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G :=
  WeightedTensor.Reaches.ex_le F (hr.commutant_bound_of_pow_sub h s) hG

open Classical in
@[reducible] def cut2 (A : Condition H K) (p : A.O → A.Z → Prop) : Condition H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem ex_cutOut_le (A : Condition H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ)
    (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.cut2 fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, CellSide.weightedColumnBlocks A.O A.Z K H.X v → ℕ :=
    @CellSide.rec _ (fun v => CellSide.weightedColumnBlocks A.O A.Z K H.X v → ℕ) α β (fun _ => 0) fun _ _ => 0
  have hg (x : ∀ v, CellSide.weightedColumnBlocks A.O A.Z K H.X v) : ∑ v, g v (x v) = α (x .o) + β (x .z) := by
    simp [g, CellSide.sum_eq]
  have hd := truncate_filtration (A.toTensor3 h s) g e fun x hx => hg x ▸ he _ _ _ _ hx
  have hT : (fun x => if ∑ v, g v (x v) = e then (A.toTensor3 h s).T x else 0) =
      ((A.cut2 fun a b => α a + β b = e).toTensor3 h s).T := by
    funext x
    simp only [hg]
    split_ifs <;> rfl
  rw [hT] at hd
  exact WeightedTensor.filtrationScore.ex_le F hd hG

def component2 (A B : Condition H K) (h s : ℝ) : ∀ v, ((A ⊞ B).toTensor3 h s).X v → Bool :=
  CellSide.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem toTensor_add_separates (A B : Condition H K) (h s : ℝ) : ((A ⊞ B).toTensor3 h s).LabelsAgreeOnSupport (coreSides H.L) (component2 A B h s) := by
  intro x hx u hu v hv
  obtain ⟨a, b, k, y, rfl⟩ := CellSide.exists_assemble_eq x
  simp only [coreSides, mem_insert, mem_singleton] at hu hv
  rcases a with a | a <;> rcases b with b | b <;>
    first | exact absurd rfl hx | rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rfl

omit [Fintype K] in
theorem restricts_cutOut_left (A B : Condition H K) : A.RatRestricts ((A ⊞ B).cut2 fun a _ => a.isLeft = true) :=
  RatRestricts.of_maps Sum.inl Sum.inl (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem restricts_cutOut_right (A B : Condition H K) : B.RatRestricts ((A ⊞ B).cut2 fun a _ => a.isLeft = false) :=
  RatRestricts.of_maps Sum.inr Sum.inr (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem cutOut_left_restricts (A B : Condition H K) : ((A ⊞ B).cut2 fun a _ => a.isLeft = true).RatRestricts A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a = a' then 1 else 0) 0,
    Sum.elim (fun b b' => if b = b' then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

omit [Fintype K] in
theorem cutOut_right_restricts (A B : Condition H K) : ((A ⊞ B).cut2 fun a _ => a.isLeft = false).RatRestricts B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a = a' then 1 else 0,
    Sum.elim 0 fun b b' => if b = b' then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

theorem ex_add_le (A B : Condition H K) (hG : 0 < G) (hV : halfSupportIntegral (H.stageFactor h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  have hs := WeightedTensor.ex_sum_le F ((A ⊞ B).toTensor3 h s)
    (fun i => (((A ⊞ B).cut2 fun a _ => a.isLeft = i).toTensor3 h s).T) hG hV
  have hT : ∑ i, (((A ⊞ B).cut2 fun a _ => a.isLeft = i).toTensor3 h s).T = ((A ⊞ B).toTensor3 h s).T := by
    rw [Fintype.sum_bool]
    funext x
    cases hx : Sum.isLeft (x .o) <;> simp [hx]
  rw [hT, Fintype.sum_bool] at hs
  exact hs.trans
    (add_le_add (RatRestricts.ex_le F (cutOut_left_restricts A B) hG) (RatRestricts.ex_le F (cutOut_right_restricts A B) hG))

theorem add_ex_le_ex_add (A B : Condition H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have hc := WeightedTensor.sum_ex_label_slices_le F ((A ⊞ B).toTensor3 h s) (coreSides H.L) (component2 A B h s) (toTensor_add_separates A B h s) o_mem_coreSides hG
    (hh.trans (H.h_le_spread_core (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at hc
  exact (add_le_add (RatRestricts.ex_le F (restricts_cutOut_left A B) hG)
    (RatRestricts.ex_le F (restricts_cutOut_right A B) hG)).trans hc

def Le (F : Flat) (h s G c : ℝ) (A B : Condition H K) : Prop :=
  ∀ Z : Condition H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem RatRestricts.le (hr : A.RatRestricts B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact RatRestricts.ex_le F (hr.add_right2 Z) hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) :
    Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.trans_restricts (h₁ : Le F h s G c A B) (h₂ : B.RatRestricts C) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c A C := fun Z =>
  (h₁ Z).trans (mul_le_mul_of_nonneg_left (RatRestricts.ex_le F (h₂.add_right2 Z) hG) hc)

theorem RatRestricts.trans_le2 (h₁ : A.RatRestricts B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C :=
  fun Z => (RatRestricts.ex_le F (h₁.add_right2 Z) hG).trans (h₂ Z)

theorem Le.add_right2 (h₁ : Le F h s G c A B) (C : Condition H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  (RatRestricts.ex_le F (add_assoc_restricts A C Z) hG).trans
    ((h₁ (C ⊞ Z)).trans (mul_le_mul_of_nonneg_left (RatRestricts.ex_le F (add_assoc_symm_restricts B C Z) hG) hc))

theorem Le.add_left2 (h₁ : Le F h s G c A B) (C : Condition H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (add_comm_restricts C A).trans_le2 ((h₁.add_right2 C hc hG).trans_restricts (add_comm_restricts B C) hc hG) hG

end Condition
end AuxiliaryTheory.PlanarValuation.BlockCalculus
