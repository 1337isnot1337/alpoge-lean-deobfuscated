/- Reading edition
Shows that a constant controlling factorial invertibility, automorphisms and descent of
group membership can be chosen uniformly in the dimension, lattice and weight data at
level two.
-/

import P.PureShimura.P.PAdicCloseHomomorphismTransport
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.B.BoundedConstantGroupStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits IsLocalRing
open Transfer4 (WeightedLieData)
section
variable {n l : ℕ} {H : WeightedLieData n l}
theorem exists_uniform_chartSizeBound (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (σ : FiniteGrowthAlgebra.Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun c => hgLe2 H c := by
  obtain ⟨c, -, h⟩ := σ.exists_good_ring_bound
  obtain ⟨c', -, h'⟩ := idealUnit n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have hFactorialUnit : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → FiniteGrowthAlgebra.withinBounds c' (⊤ : Subring R) := fun u =>
    (hFactorialUnit u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : SquareMatrix n R}, IsUnit ((c + c').factorial : R) → g ∈ FiniteGrowthAlgebra.G H Λ ⊤ →
      isLatticeAutomorphism H Λ g ∧ g⁻¹ ∈ FiniteGrowthAlgebra.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.mem_lieAut_of_mem_G m, fun i j z => by_contra fun k => z (FiniteGrowthAlgebra.SecondAuxIndex.mem_weightSpace_of_mem m i j k)⟩,
    ((h _ u).1.G_le_units m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (bounded_det2 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((nonsing_inv a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_ringHom2 a τ).1
  rw [FiniteGrowthAlgebra.K_eq_G_top (h _ u').1.two] at q'
  rw [FiniteGrowthAlgebra.K_eq_G_top t] at q
  obtain ⟨δ, ⟨d1, k, hDeltaIndexCond, hDeltaIndexBound⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', hFirstProp, hSecondProp⟩, -⟩ := (q 1).1 (isLatticeAutomorphism_one (Λ := ⊤)).1
  have mp : ∀ {δ : SquareMatrix n ℤ} {g k : SquareMatrix n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, FiniteGrowthAlgebra.map_mem_group τ t hDeltaIndexCond, mp hDeltaIndexBound⟩ ⟨d2, _, mul_mem (FiniteGrowthAlgebra.map_mem_group τ t hFirstProp) m, by
    rw [← mul_assoc, ← mp hSecondProp, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from smul_left_cancel_of_isRegular (hFactorialUnit u).isRegular (by
    rw [hDeltaIndexBound, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, hSecondProp, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (a1 u hFirstProp).1)])]
  exact mul_mem (a1 u hFirstProp).2 hDeltaIndexCond
end
variable {p m m' : ℕ} {e : Loc p} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : LocalAlgebraicChart e.s.N m R} {b : LocalAlgebraicChart e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : SquareMatrix e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : SquareMatrix e.s.N R}
variable (v : TorsionApproximation p e.w.V)
include v
variable (K : KeyAssumptions p e.H e.μ Λ)
include K
variable (o : a.withinBounds p e.H e.μ Λ)
include o
end PureShimura2.LatticeModel.Witness
