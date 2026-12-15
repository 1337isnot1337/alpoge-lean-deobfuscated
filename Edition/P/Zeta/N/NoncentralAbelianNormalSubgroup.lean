/- Reading edition
Shows a noncommutative quasi-elementary finite group contains a normal abelian subgroup
not contained in the center.
-/

module

public import P.Zeta.I.InducedCharacterPredicates
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


theorem exists_normal_abelian_not_central {H : Type} [Group H] [Fintype H]
    (hH : isQuasiElementary H) (hnc : ∃ a b : H, a * b ≠ b * a) :
    ∃ A : Subgroup H, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ¬ A ≤ Subgroup.center H := by
  obtain ⟨p, C, hp, hcyc, hCProp, -, k, hk⟩ := hH
  by_cases hCentral : C ≤ Subgroup.center H
  swap
  · refine ⟨C, hCProp, fun a ha b hb => ?_, hCentral⟩
    letI : CommGroup C := IsCyclic.commGroup
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : C) ⟨b, hb⟩)
  haveI : Fact p.Prime := ⟨hp⟩
  set Z := Subgroup.center H
  obtain ⟨a, b, hab⟩ := hnc
  have haNotMem : a ∉ Z := fun ha => hab (Subgroup.mem_center_iff.1 ha b).symm
  haveI : Nontrivial (H ⧸ Z) :=
    nontrivial_of_ne ((a : H) : H ⧸ Z) 1 (by rwa [Ne, QuotientGroup.eq_one_iff])
  have hdvd : Z.index ∣ p ^ k := hk ▸ Subgroup.index_dvd_of_le hCentral
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hpg : IsPGroup p (H ⧸ Z) := IsPGroup.of_card (n := m) hm
  haveI := hpg.center_nontrivial
  obtain ⟨q, hqc, hqNe⟩ := (Subgroup.nontrivial_iff_exists_ne_one _).1 this
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have hyNotMem : y ∉ Z := fun hy => hqNe ((QuotientGroup.eq_one_iff y).2 hy)
  let S : Set H := insert y (Z : Set H)
  have hS : ∀ x ∈ S, ∀ x' ∈ S, x * x' = x' * x := by
    intro x hx x' hx'
    rcases hx with rfl | hx
    · rcases hx' with rfl | hx'
      · rfl
      · exact Subgroup.mem_center_iff.1 hx' x
    · exact (Subgroup.mem_center_iff.1 hx x').symm
  refine ⟨Subgroup.closure S, ⟨fun n hn g => ?_⟩, fun u hu v hv => ?_, fun hle => ?_⟩
  · induction hn using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · have hconj : ((x * g⁻¹ : H) : H ⧸ Z) = ((g⁻¹ * x : H) : H ⧸ Z) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
            (Subgroup.mem_center_iff.1 hqc ((g⁻¹ : H) : H ⧸ Z))]
        have hq : ((g * x * g⁻¹ : H) : H ⧸ Z) = (x : H ⧸ Z) := by
          rw [mul_assoc, QuotientGroup.mk_mul, hconj, ← QuotientGroup.mk_mul, mul_inv_cancel_left]
        have hz : (g * x * g⁻¹)⁻¹ * x ∈ Z := QuotientGroup.eq.1 hq
        have hrw : g * x * g⁻¹ = x * ((g * x * g⁻¹)⁻¹ * x)⁻¹ := by group
        rw [hrw]
        exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (inv_mem hz)))
      · have hx' : g * x * g⁻¹ = x := by
          rw [Subgroup.mem_center_iff.1 hx g, mul_inv_cancel_right]
        rw [hx']
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
    | one => simp
    | mul x x' _ _ hx hx' =>
      have hrw : g * (x * x') * g⁻¹ = (g * x * g⁻¹) * (g * x' * g⁻¹) := by group
      rw [hrw]
      exact mul_mem hx hx'
    | inv x _ hx =>
      have hrw : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [hrw]
      exact inv_mem hx
  · letI : CommGroup (Subgroup.closure S) := Subgroup.closureCommGroupOfComm
      fun x hx x' hx' _ => hS x hx x' hx'
    exact congrArg Subtype.val (mul_comm (⟨u, hu⟩ : Subgroup.closure S) ⟨v, hv⟩)
  · exact hyNotMem (hle (Subgroup.subset_closure (Set.mem_insert _ _)))

end ZetaTheory
