/- Reading edition
Develops product identities for ranged ideal products and cancellation of invertible
powers, then bounds the blowup pullback of weighted derivative ideals and proves their
compatibility with smooth pullback.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem isEffectiveCartierIdeal.le_of_pow_mul_le {Y : Scheme.{u}}
    {F B B' : Y.IdealSheafData} (hF : isEffectiveCartierIdeal F) (n : ℕ)
    (h : F ^ n * B ≤ F ^ n * B') : B ≤ B' :=
  (hF.pow n).le_of_mul_le_mul_left4 h

theorem comap_range_prod {X Y : Scheme.{u}} (π : Y ⟶ X) (f : ℕ → X.IdealSheafData) (m : ℕ) :
    (((List.range m).map f).prod).comap π =
      ((List.range m).map (fun j => (f j).comap π)).prod := by
  induction m with
  | zero =>
    simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ih]
    simp

private theorem range_prod_mono {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j ≤ g j) →
      ((List.range m).map f).prod ≤ ((List.range m).map g).prod := fun _ h =>
  List.prod_le_prod' fun j hj => h j (List.mem_range.mp hj)

private theorem range_prod_congr {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j = g j) →
      ((List.range m).map f).prod = ((List.range m).map g).prod := fun _ h =>
  congrArg List.prod (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

private theorem range_prod_pow_factor {X : Scheme.{u}} (F : X.IdealSheafData)
    (G : ℕ → X.IdealSheafData) (w c : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map (fun j => (F ^ (w j) * G j) ^ (c j))).prod =
      F ^ (∑ j ∈ Finset.range n, w j * c j) *
        ((List.range n).map (fun j => G j ^ (c j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ih, Finset.sum_range_succ, pow_add]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow,
      ← pow_mul]
    rw [mul_mul_mul_comm]

theorem weighted_deriv_ideal_comap_le_blowup (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] [IsLocallyNoetherian P₁]
    (π : P₁ ⟶ P) [LocallyOfFiniteType (π ≫ p)] (p₁ : P₁ ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E)
    (hπ : isBlowup π Z) (A : P.IdealSheafData) (m : ℕ) (hA : A ≤ Z ^ m) (u : ℕ) :
    (weightedDerivativeIdeal k p A m u).comap π ≤
      exceptionalIdeal π Z ^ u *
        weightedDerivativeIdeal k p₁ (exceptionalPowerQuotient π Z A m hπ hA) m u := by
  subst hp₁
  refine le_trans (Scheme.IdealSheafData.comap_iSup π
    (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j A ^ (c.1 j))).prod)).le
    (iSup_le ?_)
  rintro ⟨c, hc⟩
  refine le_trans (le_of_eq (comap_range_prod π
    (fun j => iteratedDerivIdealSheaf k p j A ^ c j) m)) ?_
  refine le_trans (range_prod_mono _
    (fun j => (exceptionalIdeal π Z ^ (m - j) *
      iteratedDerivIdealSheaf k (π ≫ p) j (exceptionalPowerQuotient π Z A m hπ hA)) ^ c j) m ?_) ?_
  · intro j hj
    refine le_trans (le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.comap_pow
      (iteratedDerivIdealSheaf k p j A) π (c j))) ?_
    exact pow_le_pow_left'
      (iterated_deriv_blowup_bound k p π Z E hDataZ hπ A m hA j
        (Nat.le_of_lt hj)) (c j)
  · refine le_trans (le_of_eq (range_prod_pow_factor (exceptionalIdeal π Z)
      (fun j => iteratedDerivIdealSheaf k (π ≫ p) j (exceptionalPowerQuotient π Z A m hπ hA))
      (fun j => m - j) c m)) ?_
    refine mul_le_mul' (pow_le_pow_right_of_le_one' le_top hc) ?_
    exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iteratedDerivIdealSheaf k (π ≫ p) j
        (exceptionalPowerQuotient π Z A m hπ hA) ^ (d.1 j))).prod) ⟨c, hc⟩

theorem weighted_deriv_ideal_comap_smooth (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (h : Y ⟶ P) [AlgebraicGeometry.Smooth h]
    (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q] (hq : q = h ≫ p)
    (A : P.IdealSheafData) (m u : ℕ) :
    (weightedDerivativeIdeal k p A m u).comap h = weightedDerivativeIdeal k q (A.comap h) m u := by
  subst hq
  refine le_antisymm ?_ ?_
  · refine le_trans (Scheme.IdealSheafData.comap_iSup h
      (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j A ^ (c.1 j))).prod)).le
      (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq (comap_range_prod h
      (fun j => iteratedDerivIdealSheaf k p j A ^ c j) m)) ?_
    refine le_trans (range_prod_mono _
      (fun j => iteratedDerivIdealSheaf k (h ≫ p) j (A.comap h) ^ c j) m ?_) ?_
    · intro j _
      refine le_of_eq ?_
      show (iteratedDerivIdealSheaf k p j A ^ c j).comap h
          = iteratedDerivIdealSheaf k (h ≫ p) j (A.comap h) ^ c j
      rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
        iterated_deriv_ideal_sheaf_smooth_comap k p h j A]
    · exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j =>
          iteratedDerivIdealSheaf k (h ≫ p) j (A.comap h) ^ (d.1 j))).prod) ⟨c, hc⟩
  · refine le_trans (le_of_eq (weighted_derivative_ideal_def k (h ≫ p) (A.comap h) m u)) (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq ?_) (AlgebraicGeometry.Scheme.IdealSheafData.comap_mono h
      (le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j A ^ (d.1 j))).prod) ⟨c, hc⟩))
    refine Eq.trans (range_prod_congr _
      (fun j => (iteratedDerivIdealSheaf k p j A ^ c j).comap h) m ?_)
      (comap_range_prod h (fun j => iteratedDerivIdealSheaf k p j A ^ c j) m).symm
    intro j _
    show iteratedDerivIdealSheaf k (h ≫ p) j (A.comap h) ^ c j
        = (iteratedDerivIdealSheaf k p j A ^ c j).comap h
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, iterated_deriv_ideal_sheaf_smooth_comap k p h j A]

end SchemeGeometry
