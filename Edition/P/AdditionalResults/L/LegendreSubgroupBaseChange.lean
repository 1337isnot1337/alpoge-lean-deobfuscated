/- Reading edition
Shows that compatible injective point maps transport nonzero subgroup points, coordinate
sums, and isogeny parameters, and proves uniqueness of equal-sized subgroups in a finite
cyclic group.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.TaylorSeriesOrderBound

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Nat

set_option linter.unusedSectionVars false

variable {SampleDomain TargetField : Type} [Field SampleDomain] [Field TargetField] [DecidableEq SampleDomain] [DecidableEq TargetField]
  (φ : SampleDomain →+* TargetField) (l : SampleDomain)
  (m : (CellSide l).toAffine.Point →+ (CellSide (φ l)).toAffine.Point)

def MapsAffineCoordinates : Prop :=
  ∀ (x y : SampleDomain) (h : (CellSide l).toAffine.Nonsingular x y),
    ∃ h' : (CellSide (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h'

theorem pointX_map (hm : MapsAffineCoordinates φ l m) (P : (CellSide l).toAffine.Point) : xc (m P) = φ (xc P) := by
  cases P with
  | zero =>
    show xc (m 0) = φ (xc (0 : (CellSide l).toAffine.Point))
    rw [map_zero]
    exact (map_zero φ).symm
  | some x y h =>
    obtain ⟨h', e⟩ := hm x y h
    rw [e]
    rfl

theorem nonzeroSubgroupPoints_map (hinj : Function.Injective m) (C : AddSubgroup (CellSide l).toAffine.Point) :
    nonzeroSubgroupPoints (φ l) (C.map m) = m '' nonzeroSubgroupPoints l C := by
  simp only [nonzeroSubgroupPoints, AddSubgroup.coe_map]
  rw [Set.image_sdiff hinj, Set.image_singleton, map_zero]

theorem finite_nonzeroSubgroupPoints (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] : (nonzeroSubgroupPoints l C).Finite :=
  Set.Finite.subset (@Set.toFinite _ (C : Set (CellSide l).toAffine.Point) (inferInstanceAs (Finite C)))
    Set.sdiff_subset

theorem legendre_cubic_eval_embedding (x : SampleDomain) : (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, eval_map, eval₂_at_apply]

theorem legendre_derivative_eval_map (x : SampleDomain) :
    (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
  have hf : f (φ l) = (f l).map φ := by simp [f]
  rw [hf, derivative_map, eval_map, eval₂_at_apply]

theorem map_finsum_points (hm : MapsAffineCoordinates φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (g : SampleDomain → SampleDomain) (g' : TargetField → TargetField)
    (hg : ∀ x, g' (φ x) = φ (g x)) :
    ∑ᶠ T ∈ nonzeroSubgroupPoints (φ l) (C.map m), g' (xc T) = φ (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (xc T)) := by
  rw [nonzeroSubgroupPoints_map φ l m hinj C, finsum_mem_image hinj.injOn]
  rw [show φ (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (xc T)) = (φ : SampleDomain →+ TargetField) (∑ᶠ T ∈ nonzeroSubgroupPoints l C, g (xc T)) from rfl,
    AddMonoidHom.map_finsum_mem _ _ (finite_nonzeroSubgroupPoints l C)]
  refine finsum_mem_congr rfl fun T _ => ?_
  rw [pointX_map φ l m hm, hg]
  rfl

theorem order_map (hinj : Function.Injective m) (C : AddSubgroup (CellSide l).toAffine.Point) :
    ord2 (φ l) (C.map m) = ord2 l C :=
  AddSubgroup.card_map_of_injective hinj

theorem isogenyParameters_map (hm : MapsAffineCoordinates φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] (i : Fin 5) :
    isVector_sum_elim (φ l) (C.map m) i = φ (isVector_sum_elim l C i) := by
  have hsx : hStab2 (φ l) (C.map m) = φ (hStab2 l C) :=
    map_finsum_points φ l m hm hinj C id id (fun _ => rfl)
  have htLower : zilber_pink_main (φ l) (C.map m) = φ (zilber_pink_main l C) := by
    unfold zilber_pink_main
    exact map_finsum_points φ l m hm hinj C (fun x => (derivative (f l)).eval x)
      (fun x => (derivative (f (φ l))).eval x) (legendre_derivative_eval_map φ l)
  have hSq : special_closure_of_analytic_curve (φ l) (C.map m) = φ (special_closure_of_analytic_curve l C) := by
    unfold special_closure_of_analytic_curve
    exact map_finsum_points φ l m hm hinj C (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x) (fun x => by
        simp only [map_add, map_mul, map_ofNat, legendre_cubic_eval_embedding φ l, legendre_derivative_eval_map φ l])
  have ho : ((ord2 (φ l) (C.map m) : ℕ) : TargetField) = φ (ord2 l C : SampleDomain) := by
    rw [order_map φ l m hinj C, map_natCast]
  have haAux6 : alpha_vanishes_on_grade_two (φ l) = φ (alpha_vanishes_on_grade_two l) := by simp [alpha_vanishes_on_grade_two]
  fin_cases i
  · rfl
  · simp [isVector_sum_elim, a, map_div₀, map_ofNat]
  · simp only [isVector_sum_elim, P, p]
    rw [hsx, ho, haAux6]; simp [map_div₀, map_ofNat]
  · simp only [isVector_sum_elim, Q]
    rw [htLower, ho, haAux6]; simp [map_div₀, map_ofNat]
  · simp only [isVector_sum_elim, R]
    rw [htLower, hSq, ho, haAux6]; simp [map_div₀, map_ofNat]

theorem subgroupPolynomial_map (hm : MapsAffineCoordinates φ l m) (hinj : Function.Injective m)
    (C : AddSubgroup (CellSide l).toAffine.Point) [Finite C] :
    Lower2 (φ l) (C.map m) = (Lower2 l C).map φ := by
  unfold Lower2
  rw [nonzeroSubgroupPoints_map φ l m hinj C, finprod_mem_image hinj.injOn]
  have e := MonoidHom.map_finprod_mem (fun T => (X - Polynomial.C (xc T)))
    (Polynomial.mapRingHom φ).toMonoidHom (finite_nonzeroSubgroupPoints l C)
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Polynomial.coe_mapRingHom] at e
  rw [e]
  refine finprod_mem_congr rfl fun T _ => ?_
  rw [pointX_map φ l m hm]
  simp

end Nat

theorem eq_of_card_eq_in_finite_cyclic {G : Type} [AddCommGroup G] (g : G) [Finite (AddSubgroup.zmultiples g)]
    (H1 H2 : AddSubgroup G) (h1 : H1 ≤ AddSubgroup.zmultiples g) (h2 : H2 ≤ AddSubgroup.zmultiples g)
    (hc : Nat.card H1 = Nat.card H2) : H1 = H2 := by
  classical
  set Z := AddSubgroup.zmultiples g
  set α := Nat.card H1
  have : Finite H1 := Finite.Set.subset (Z : Set G) h1
  have hα : 0 < α := Nat.card_pos
  let Kα : AddSubgroup G := Z ⊓ (nsmulAddMonoidHom (α := G) α).ker
  have : Finite Kα := Finite.Set.subset (Z : Set G) inf_le_left
  have hK : Nat.card Kα ≤ α := by
    have : Fintype Z := Fintype.ofFinite Z
    have hcyc : IsAddCyclic Z := ⟨⟨⟨g, AddSubgroup.mem_zmultiples g⟩, fun ⟨x, hx⟩ => by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨k, Subtype.ext (by simp)⟩⟩⟩
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := Z) hα
    refine le_trans ?_ this
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.1 x.2).1⟩, ?_⟩) ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (by simpa using (AddSubgroup.mem_inf.1 x.2).2)
    · intro a b hab
      exact Subtype.ext (by simpa using congrArg (fun y => (y.1 : G)) hab)
  have key : ∀ H : AddSubgroup G, H ≤ Z → Nat.card H = α → H = Kα := by
    intro H hH hcard
    refine AddSubgroup.eq_of_le_of_card_ge ?_ (hcard ▸ hK)
    intro x hx
    refine AddSubgroup.mem_inf.2 ⟨hH hx, ?_⟩
    show α • x = 0
    have := card_nsmul_eq_zero' (G := H) (x := ⟨x, hx⟩)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  rw [key H1 h1 rfl, key H2 h2 hc.symm]

end

end CyclicIsogenyBounds.L.TaylorSeriesOrderBound
