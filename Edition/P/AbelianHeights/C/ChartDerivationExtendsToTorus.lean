/- Reading edition
Extends detection of chart derivation identities to the whole torus algebra by clearing
denominators with chart units and a cubic rescaling identity for derivations.
-/

module
public import P.AbelianHeights.D.DerivationAndTensorAuxiliaries
import Mathlib.Tactic.Module

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private theorem cube_smul_deriv_identity {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s u v : A) :
    (s ^ 3 * u) • D v = (s * (s * u)) • D (s * v) - (s * u * (s * v)) • D s := by
  rw [D.leibniz]
  module

private def isChartUnit (y : ι → K) (c : ι) (s : K) : Prop :=
  s ∈ chart2 B y c ∧ s ≠ 0 ∧ s⁻¹ ∈ ratioAlgebra B y

private theorem isChartUnit.mul {y : ι → K} {c : ι} {s t : K} (hs : isChartUnit (B := B) y c s)
    (ht : isChartUnit (B := B) y c t) : isChartUnit (B := B) y c (s * t) :=
  ⟨mul_mem hs.1 ht.1, mul_ne_zero hs.2.1 ht.2.1, mul_inv s t ▸ mul_mem hs.2.2 ht.2.2⟩

private theorem isChartUnit_one (y : ι → K) (c : ι) : isChartUnit (B := B) y c 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

private theorem exists_chartUnit_mul_mem {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {t : K}
    (ht : t ∈ ratioAlgebra B y) : ∃ s, isChartUnit (B := B) y c s ∧ s * t ∈ chart2 B y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨y b / y c, ⟨coord_div_coord_mem_chart y b c, div_ne_zero (hy b) (hy c), ?_⟩, ?_⟩
    · rw [inv_div]
      exact coord_ratio_mem_torus B y c b
    · rw [mul_comm, div_mul_div_cancel₀ (hy b)]
      exact coord_div_coord_mem_chart y a c
  | algebraMap r =>
    exact ⟨1, isChartUnit_one y c, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [show s * s' * (t + t') = s' * (s * t) + s * (s' * t') by ring]
    exact add_mem (mul_mem hs'.1 hst) (mul_mem hs.1 hst')
  | mul t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hst hst'

private theorem exists_chartUnit_mul_mem_finset {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι)
    (F : Finset K) (hF : ∀ t ∈ F, t ∈ ratioAlgebra B y) :
    ∃ s, isChartUnit (B := B) y c s ∧ ∀ t ∈ F, s * t ∈ chart2 B y c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, isChartUnit_one y c, by simp⟩
  | insert t F _ ih =>
    obtain ⟨s, hs, hst⟩ := exists_chartUnit_mul_mem hy c (hF t (Finset.mem_insert_self t F))
    obtain ⟨s', hs', hSSpec⟩ := ih fun t' ht' => hF t' (Finset.mem_insert_of_mem ht')
    refine ⟨s * s', hs.mul hs', fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · rw [mul_right_comm]
      exact mul_mem hst hs'.1
    · rw [mul_assoc]
      exact mul_mem hs.1 (hSSpec t' ht')

private theorem cube_smul_sum_deriv_identity {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s : A) {m : ℕ} (u v : Fin m → A) :
    s ^ 3 • ∑ i, u i • D (v i) =
      ∑ i, (s * (s * u i)) • D (s * v i) - (∑ i, s * u i * (s * v i)) • D s := by
  simp_rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, smul_smul,
    cube_smul_deriv_identity]

theorem chartDetectionExtendsToTorus_holds : chartDetectionExtendsToTorus := by
  intro B K ι ν _ _ _ g y P c hy hP m u v h
  classical
  obtain ⟨s, ⟨hsC, hs0, hsSpec⟩, hsF⟩ := exists_chartUnit_mul_mem_finset (B := B) hy c
    (Finset.univ.image (fun i => (u i : K)) ∪ Finset.univ.image fun i => (v i : K)) (by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(u i).2, (v i).2])
  let sElem : chart2 B y c := ⟨s, hsC⟩
  let r i : chart2 B y c := ⟨s * u i, hsF _ (by simp)⟩
  let x i : chart2 B y c := ⟨s * v i, hsF _ (by simp)⟩
  have hC := hP (m + 1) (Fin.cons (-∑ i, r i * x i) fun i => sElem * r i) (Fin.cons sElem x) fun j => by
    have hK := cube_smul_sum_deriv_identity (P.deriv j) s (fun i => (u i : K)) fun i => (v i : K)
    simp only [smul_eq_mul] at hK
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, r, x, sElem, Subalgebra.coe_mul,
      Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum]
    linear_combination s ^ 3 * h j - hK
  let _ : Algebra (chart2 B y c) (ratioAlgebra B y) := (chartToRatioAlgebra B y c).toAlgebra
  have : IsScalarTower B (chart2 B y c) (ratioAlgebra B y) := .of_algebraMap_eq fun _ => rfl
  let sTorus : ratioAlgebra B y := ⟨s, chart_le_torus B y c hsC⟩
  have hunit : IsUnit sTorus := isUnit_iff_exists_inv.2 ⟨⟨s⁻¹, hsSpec⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
  have hSmulEq (a : chart2 B y c) (ω : Ω[ratioAlgebra B y⁄B]) :
      a • ω = algebraMap (chart2 B y c) (ratioAlgebra B y) a • ω :=
    (algebraMap_smul _ a ω).symm
  have hs : algebraMap (chart2 B y c) (ratioAlgebra B y) sElem = sTorus := rfl
  have hr i : algebraMap (chart2 B y c) (ratioAlgebra B y) (r i) = sTorus * u i := rfl
  have hx i : algebraMap (chart2 B y c) (ratioAlgebra B y) (x i) = sTorus * v i := rfl
  have hT := congrArg (KaehlerDifferential.map B B (chart2 B y c) (ratioAlgebra B y)) hC
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_zero,
    LinearMap.map_smul, KaehlerDifferential.map_D, hSmulEq, map_neg, map_mul, hs, hr, hx] at hT
  rw [← (hunit.pow 3).smul_eq_zero, cube_smul_sum_deriv_identity, ← hT, neg_smul]
  abel

end ArithmeticCore.AbelianHeights2.LogChartPatching
