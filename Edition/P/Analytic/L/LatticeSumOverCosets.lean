/- Reading edition
Builds a bijection between a group Λ and pairs of coset representative and sublattice
element, then splits a summable sum over Λ into a finite sum over cosets of sums over M.
-/

import Mathlib

namespace Deduction2.HeckeAnalysis.FourierTransform2

open Complex MeasureTheory

private lemma sub_out_mk_mem {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    ((a - Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) ∈ M := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ)) :
      Λ ⧸ M.addSubgroupOf Λ) = QuotientAddGroup.mk a := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h1
  rw [← AddSubgroup.mem_addSubgroupOf]
  convert h1 using 1
  abel

private lemma mk_out_add_eq {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (hMLeLambda : M ≤ Λ)
    (r : Λ ⧸ M.addSubgroupOf Λ) (m : M) :
    (QuotientAddGroup.mk (Quotient.out r + ⟨(m : G), hMLeLambda m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) = r := by
  rw [QuotientAddGroup.mk_add]
  have h0 : (QuotientAddGroup.mk (⟨(m : G), hMLeLambda m.2⟩ : Λ) : Λ ⧸ M.addSubgroupOf Λ) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact m.2
  rw [h0, add_zero]
  exact Quotient.out_eq r

private noncomputable def cosetDecomposition {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M :=
  (QuotientAddGroup.mk a, ⟨_, sub_out_mk_mem Λ M a⟩)

private noncomputable def quotientProdSubgroupEquiv {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (hMLeLambda : M ≤ Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M ≃ Λ where
  toFun p := Quotient.out p.1 + ⟨(p.2 : G), hMLeLambda p.2.2⟩
  invFun := cosetDecomposition Λ M
  left_inv := by
    rintro ⟨r, m⟩
    refine Prod.ext (mk_out_add_eq Λ M hMLeLambda r m) ?_
    apply Subtype.ext
    show ((Quotient.out r + ⟨(m : G), hMLeLambda m.2⟩ - Quotient.out (QuotientAddGroup.mk
      (Quotient.out r + ⟨(m : G), hMLeLambda m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) = (m : G)
    rw [mk_out_add_eq Λ M hMLeLambda r m, add_sub_cancel_left]
  right_inv a := add_sub_cancel _ _

theorem tsum_eq_finsum_quotient_tsum {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (hMLeLambda : M ≤ Λ)
    (hfin : (M.addSubgroupOf Λ).FiniteIndex) (h : G → ℂ) (hs : Summable fun a : Λ ↦ h a) :
    ∑' a : Λ, h a = ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, ∑' m : M, h ((Quotient.out r : Λ) + m) := by
  have : Finite (Λ ⧸ M.addSubgroupOf Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  have hs' : Summable ((fun a : Λ ↦ h a) ∘ quotientProdSubgroupEquiv Λ M hMLeLambda) :=
    (Equiv.summable_iff (quotientProdSubgroupEquiv Λ M hMLeLambda) (f := fun a : Λ ↦ h a)).mpr hs
  rw [← (quotientProdSubgroupEquiv Λ M hMLeLambda).tsum_eq (fun a : Λ ↦ h a)]
  rw [Summable.tsum_prod (f := fun c ↦ h ((quotientProdSubgroupEquiv Λ M hMLeLambda c : Λ) : G)) hs', tsum_fintype,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ rfl

end Deduction2.HeckeAnalysis.FourierTransform2
