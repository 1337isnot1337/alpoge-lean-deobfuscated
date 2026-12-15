import RationalAbc.LocalEstimate.ValueCancellation
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Shears over the ring of functions regular at one point

Over a local ring the determinant guarantees a unit pivot below
the diagonal, possibly after adding the top row to the bottom.
GenericAction uses this factorization over K(X). ShearExtension uses
it over the local ring to control one prescribed point.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Matrix Polynomial TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K : Type} [Field K]

-- Project 11 · P.M07698 · lines 16–26, 45–69
def localRingAt (s : OnePoint K) : ValuationSubring (RatFunc K) where
  toSubring := (regularAlgebra s).toSubring
  mem_or_inv_mem' := by
    intro r
    change regularAt s r ∨ regularAt s r⁻¹
    induction s using OnePoint.rec with
    | infty =>
      rw [regularAt_infty, regularAt_infty, RatFunc.intDegree_inv]
      omega
    | coe c =>
      by_cases h : r.denom.eval c = 0
      · right
        have hn : r.num.eval c ≠ 0 := by
          intro hn
          obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
          have := congrArg (eval c) hab
          simp [h, hn] at this
        rw [← r.num_div_denom, inv_div]
        exact regular_quotient _ hn
      exact Or.inl h

-- Project 11 · P.M07698 · lines 88–95
def specializeAt (c : K) : localRingAt (c : OnePoint K) →+* K where
  toFun r := RatFunc.eval (RingHom.id K) c r.1
  map_one' := by simp
  map_mul' a b := RatFunc.eval_mul _ _ a.2 b.2
  map_zero' := by simp
  map_add' a b := RatFunc.eval_add _ _ a.2 b.2

-- Project 11 · P.M07698 · lines 97–111
theorem value_remainder {c : K} (r : localRingAt (c : OnePoint K)) :
    ∃ r' ∈ regularAlgebra (c : OnePoint K),
      r.1 = RatFunc.C (specializeAt c r) + parameter c * r' := by
  obtain ⟨r, hr⟩ := r
  have hd : r.denom.eval c ≠ 0 := hr
  let v := specializeAt c ⟨r, hr⟩
  have root : (r.num - C v * r.denom).IsRoot c := by
    have : v = r.num.eval c / r.denom.eval c := rfl
    simp [IsRoot, this, hd]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 root
  refine ⟨_, regular_quotient q hd, ?_⟩
  have h0 : embedPolynomial r.denom ≠ 0 := embed_ne_zero r.denom_ne_zero
  have h1 := congrArg (algebraMap K[X] (RatFunc K)) hq
  simp only [map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at h1
  unfold parameter
  rw [← mul_div_assoc, ← h1, sub_div, mul_div_assoc, div_self h0, r.num_div_denom]
  change r = RatFunc.C v + (r - RatFunc.C v * 1)
  ring

section Factor
variable {A B : Type} [CommRing A] [CommRing B]

-- The pivot calculation in P.M01480 lines 45–53 over a commutative ring.
private theorem pivot_factor (g : SpecialLinearGroup (Fin 2) A) (c : A) (hc : g 1 0 * c = 1) :
    g = upper ((g 0 0 - 1) * c) * lower (g 1 0) * upper ((g 1 1 - 1) * c) := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have eq := g.det_coe
    rwa [det_fin_two] at eq
  ext i j
  change g.1 i j = ((upper ((g 0 0 - 1) * c)).1 * (lower (g 1 0)).1 *
    (upper ((g 1 1 - 1) * c)).1) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, upper, lower]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c) * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c) * hc
  · linear_combination (1 - g 1 1) * hc

-- Project 11 · P.M28492 · lines 99–115, using the explicit pivot.
theorem shear_induction [IsLocalRing A] {p : SpecialLinearGroup (Fin 2) A → Prop}
    (hl : ∀ a, p (lower a)) (hu : ∀ a, p (upper a))
    (hm : ∀ g h, p g → p h → p (g * h)) (g : SpecialLinearGroup (Fin 2) A) : p g := by
  have good (k : SpecialLinearGroup (Fin 2) A) (h : IsUnit (k 1 0)) : p k := by
    obtain ⟨c, hc⟩ := h.exists_right_inv
    rw [pivot_factor k c hc]
    exact hm _ _ (hm _ _ (hu _) (hl _)) (hu _)
  have hd : g 1 0 * (-g 0 1 - g 1 1) + (g 0 0 + g 1 0) * g 1 1 = 1 := by
    have eq := g.det_coe
    rw [det_fin_two] at eq
    linear_combination eq
  have unit : IsUnit (g 1 0 * (-g 0 1 - g 1 1) + (g 0 0 + g 1 0) * g 1 1) :=
    hd.symm ▸ isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add unit with h | h
  · exact good _ (isUnit_of_mul_isUnit_left h)
  have eq : lower (-1 : A) * (lower 1 * g) = g := by
    rw [← mul_assoc, show lower (-1 : A) * lower 1 = 1 by
      ext i j
      change ((lower (-1 : A)).1 * (lower (1 : A)).1) i j = (1 : Matrix (Fin 2) (Fin 2) A) i j
      fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two], one_mul]
  rw [← eq]
  refine hm _ _ (hl _) (good _ ?_)
  change IsUnit (((lower (1 : A)).1 * g.1) 1 0)
  simpa [Matrix.mul_apply, Fin.sum_univ_two, lower] using isUnit_of_mul_isUnit_left h

theorem map_lower (φ : A →+* B) (a : A) :
    SpecialLinearGroup.map φ (lower a) = lower (φ a) := by
  ext i j
  change φ ((lower a).1 i j) = (lower (φ a)).1 i j
  fin_cases i <;> fin_cases j <;> simp [lower]

theorem map_upper (φ : A →+* B) (a : A) :
    SpecialLinearGroup.map φ (upper a) = upper (φ a) := by
  ext i j
  change φ ((upper a).1 i j) = (upper (φ a)).1 i j
  fin_cases i <;> fin_cases j <;> simp [upper]

end Factor

-- Project 11 · P.M28492 · lines 116–122
theorem lift_regular {s : OnePoint K} (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (hg : regularMatrix s g) :
    ∃ g' : SpecialLinearGroup (Fin 2) (localRingAt s),
      SpecialLinearGroup.map (localRingAt s).subtype g' = g := by
  refine ⟨⟨Matrix.of fun i j => ⟨g i j, hg i j⟩, ?_⟩, rfl⟩
  apply (localRingAt s).subtype_injective
  rw [RingHom.map_det, map_one]
  exact g.det_coe

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
