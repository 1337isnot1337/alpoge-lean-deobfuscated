/- Reading edition
Constructs bounded integer directions differing by standard basis vectors and bounds the
complexity of the associated local matrix product expansion condition.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.S.StabilizerWitnessCondition
import P.SpecialPoints.Q.QuantitativeLocalMatrixProducts
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.LocalMatrixProducts
open PureShimura2 Filter Topology K Matrix
open scoped Polynomial
open Polynomial (aeval)

section
variable {s : Sc} {i j n : ℕ} {α : Type} [FiniteCoords ℝ α] {f : α → ℝ}
class BoundedIntPolynomial2 (s : Sc) (p : ℤ[X]) (j : outParam ℕ) : Prop where h : p.natDegree ≤ s.affineLineGrading j ∧ ∀ i, |p.coeff i| ≤ s.affineLineGrading j
instance instRankDistanceAeval {p : ℤ[X]} [u : BoundedIntPolynomial2 s p i] [h : Place2 ℝ s f j] : Place2 ℝ s (fun a => aeval (f a) p) (max i j + 5) :=
  have : levelPowerOperator s (lexKey ℝ α) j := ⟨h.c⟩
  have : levelPowerOperator s p.natDegree i := ⟨u.h.1⟩
  have : ∀ k, levelPowerOperator s (p.coeff k).natAbs i := fun k => .abs2 (u.h.2 k)
  (inferInstance : Place2 ℝ s (fun a => ∑ k : Fin (p.natDegree + 1), (p.coeff k : ℝ) * f a ^ k.1) _).up'.isFormula_congr fun a => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [zsmul_eq_mul]
instance ack_monotone_arg {G : SquareMatrix n ℤ[X]} [∀ x y, BoundedIntPolynomial2 s (G x y) i] [h : Place2 ℝ s f j] : Place2 ℝ s (fun a => G.map (aeval (f a))) (max i j + 5) :=
  .matrixSubring h.up.c fun x y => instRankDistanceAeval (p := G x y)
end

variable {D : Datum2} {R b : ℕ} {F : ℕ → ℕ}
theorem exists_bounded_affine_directions (s : isBoundedDatum D R) : ∃ a : Fin (D.n + 1) → Vec2 D.n ℤ, (∀ l, (∃ x ∈ D.X, LinearGroup.IsKilledByAd D x (matrixCentralizer (a l))) ∧ ∀ i, |a l i| ≤ A 103 R) ∧
    ∀ i, a i.succ = a 0 + Pi.single i 1 := by
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  obtain ⟨p, q⟩ := real_eventual_of_bound (Setup6.hundred_le_lam s.1) (predicate_bound_of_prod_unit (hcLe3 s.1) 100) (cone2 D) (Setup6.A_comp_eq_add (j := 1) (k := 100)).le
  have t := Setup6.ad s.1 (Setup6.segmentProfile s.1 (j := 101) le_rfl le_rfl) (Setup6.constantLift s.1 (a := 1) (by omega))
  generalize A (1 + 100) R = u at p q t
  refine ⟨fun l i => ⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0, fun l => ?_, fun i => funext fun k => ?_⟩
  · have e : ∀ i, |((⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0 : ℤ) : ℝ) - u * D.y₀ i| ≤ 1 := fun i => by
      have := Int.floor_le (u * D.y₀ i)
      have := Int.lt_floor_add_one (u * D.y₀ i)
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> linarith
    refine ⟨q _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le_of_eq_of_le (congrArg (|· - u * D.y₀ i|) (Rat.cast_intCast _)) (e i)),
      fun i => le_trans ?_ (Nat.cast_le.2 t)⟩
    have k := (abs_sub_abs_le_abs_sub _ _).trans (e i)
    have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm D.y₀ i).trans p) u.cast_nonneg
    rw [abs_mul, Nat.abs_cast, ← Int.cast_abs, ← Real.norm_eq_abs] at k
    exact (Int.cast_le (R := ℝ)).1 (by rw [Int.cast_natCast, Nat.cast_succ, Nat.cast_mul]; linarith)
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm, eq_comm]

variable {a : Fin (D.n + 1) → Vec2 D.n ℤ} {G : Fin (D.n + 1) → SquareMatrix D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (c : ∀ l, GeometricPointStabilizers.PolynomialCertificate D (a l) R (G l) (q l) (μ l))
include c
theorem local_product_expansion_complexity (s : isBoundedDatum D R) : PointedDifferentialAlgebra (A 150 R) (HasLocalProductExpansion R G q) := by
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  have : ∀ l, BoundedIntPolynomial2 (hcLe3 s.1) (q l) 0 := fun l => ⟨(c l).sz.2.2 _ (Set.mem_insert _ _)⟩
  have : ∀ l i j, BoundedIntPolynomial2 (hcLe3 s.1) (G l i j) 0 := fun l i j => ⟨(c l).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  unfold HasLocalProductExpansion
  exact predicate_bound_of_prod_unit (hcLe3 s.1) 150
omit c
theorem supportFiltration (g : MonotoneWithAckermannLowerBound F) (e : uniformPointStabilizerBound F) : LocalModels (hxPolar F) := fun D R b s l => by
  obtain ⟨a, ha, sp⟩ := exists_bounded_affine_directions s
  choose x hx hd using fun l => (ha l).1
  choose G q μ c using fun l => forAllPeriodPoints.at e g s 12 13 (by omega) _ (hx l) (a l) (hd l) fun i =>
    ((ha l).2 i).trans (Nat.cast_le.2 (A_iterate_le_iterate g R (i := 0)))
  have t := bounded_datum_iterate g s 13
  have : DomainSizeBound (hcLe3 t.1) D 0 := ⟨t⟩
  exact (bound_of_local_product_expansion c (u := (hcLe3 t.1).affineLineGrading 151) (Setup6.constantLift t.1 (a := 1) (j := 151) (by omega))
    (real_eventual_of_bound (Setup6.hundred_le_lam t.1) (local_product_expansion_complexity c t) (eventually_local_product_expansion c sp) (Setup6.A_comp_eq_add (j := 1) (k := 150)).le)
    ((le_affineLineGrading_of_le (hcLe3 t.1) _ 170).trans ((A_iterate_le_iterate g R (j := 170) (k := 40)).trans (iterate_le_of_scale_le g l)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun x m => h.2.2 x (boundedSet_mono (J.ground_iterate_mono_count g (a := 0) (by omega) R) m)⟩

end PureShimuraBounds2.ValuationMatrixBounds.LocalMatrixProducts
