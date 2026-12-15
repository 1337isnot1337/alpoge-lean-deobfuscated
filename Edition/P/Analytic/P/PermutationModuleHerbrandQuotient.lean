/- Reading edition
Computes the Herbrand quotient of a permutation module ℤ^X as the product of n divided by
orbit sizes, using cyclic shift modules and transfer along equivariant isomorphisms.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.H.HerbrandQuotientOfFiniteProducts
import P.Analytic.T.TateCohomologyProductsAndIsomorphisms
import P.Analytic.I.InducedShiftCohomologyIsomorphism
import P.Analytic.H.HerbrandQuotientOfTrivialIntegers

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

private lemma permComposeEnd_pow_apply {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (permComposeEnd π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (permComposeEnd π ^ k) (permComposeEnd π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma orbit_invariant_pow {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

private lemma tate_cohomology_transfer_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (sigmaMap2 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = sigmaMap2 (e a)) :
    (hasFiniteTateCohomology sigmaMap2 n → hasFiniteTateCohomology σA n) ∧ herbrandQuotient σA n = herbrandQuotient sigmaMap2 n := by
  obtain ⟨⟨hFirstIso⟩, ⟨hSecondIso⟩⟩ := Deduction2.RayNormReciprocity.CyclicCohomology.tateCohomology_equiv_of_addEquiv σA sigmaMap2 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ hFirstIso.toEquiv.symm, Finite.of_equiv _ hSecondIso.toEquiv.symm⟩
  · unfold herbrandQuotient
    rw [Nat.card_congr hFirstIso.toEquiv, Nat.card_congr hSecondIso.toEquiv]

private lemma herbrandQuotient_cyclicShift (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    hasFiniteTateCohomology (cyclicShiftEnd (1 : AddMonoid.End ℤ) d) n ∧
      herbrandQuotient (cyclicShiftEnd (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨hFirstIso⟩, ⟨hSecondIso⟩⟩ :=
    Deduction2.RayNormReciprocity.CyclicCohomology.shift_cohomology_equiv (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨fiberMap, f1⟩, hq⟩ := Deduction2.RayNormReciprocity.CyclicCohomology.herbrandQuotient_trivial_int e he
  refine ⟨⟨Finite.of_equiv _ hFirstIso.toEquiv.symm, Finite.of_equiv _ hSecondIso.toEquiv.symm⟩, ?_⟩
  unfold herbrandQuotient
  rw [Nat.card_congr hFirstIso.toEquiv, Nat.card_congr hSecondIso.toEquiv]
  rw [show ((Nat.card (FixedPointsModNorm (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (oddTateCohomology (1 : AddMonoid.End ℤ) e))
    = herbrandQuotient (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem herbrandQuotient_permutation_module {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (hExistsPow : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    permComposeEnd π ^ n = 1 ∧ hasFiniteTateCohomology (permComposeEnd π) n ∧
      herbrandQuotient (permComposeEnd π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have hPermPowEqOne : permComposeEnd π ^ n = 1 := by
    ext f x
    rw [permComposeEnd_pow_apply, hπ]
    rfl
  refine ⟨hPermPowEqOne, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with hxZeroEq2
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with hpDef
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have hPeriodDvd : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have hPeriodFixes : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have hPowModApplyEq : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have hCardFiberEq : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [orbit_invariant_pow π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := hExistsPow (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [hPowModApplyEq, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, orbit_invariant_pow π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := hExistsPow (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [hPowModApplyEq, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => cyclicShiftEnd (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (permComposeEnd π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      cyclicShiftEnd (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, hPeriodFixes]
      rfl
  obtain ⟨periodWitness, hτ⟩ := herbrandQuotient_pi (fun i => cyclicShiftEnd (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (herbrandQuotient_cyclicShift (p i) n (hp_pos i) hn (hPeriodDvd i)).1)
  obtain ⟨intertwiner, heq⟩ := tate_cohomology_transfer_equiv (permComposeEnd π) τ n E hE
  refine ⟨intertwiner periodWitness, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(herbrandQuotient_cyclicShift (p i) n (hp_pos i) hn (hPeriodDvd i)).2, hCardFiberEq]

theorem permComposeEnd_preserves_sumZero {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ sumZeroFunctions X, permComposeEnd π f ∈ sumZeroFunctions X := by
  intro f hf
  rw [sumZeroFunctions, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
