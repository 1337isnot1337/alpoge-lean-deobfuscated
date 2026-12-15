/- Reading edition
Bounds iterated partial derivatives of transformed ideals by sums of successive transforms
and derives a corresponding bound using logarithmic derivatives.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.C.CoordinateChartDerivIdealTransforms
import R.AdditionalResults.C.CoordinateAndLogarithmicDerivativeIdeals
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.L.LogarithmicDerivativeIdeals

namespace SchemeGeometry
namespace CoordinateDerivations2

section Lattice

variable (k : Type*) [CommRing k] (ι : Type*)
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]

theorem partialDerivIdeal_iSup_le {κ : Sort*} (h : ι) (F : κ → Ideal S) :
    partialDerivIdeal k ι S h (⨆ j, F j) ≤ ⨆ j, partialDerivIdeal k ι S h (F j) := by
  refine partial_deriv_ideal_le k ι S h (iSup_mono fun j => le_partial_deriv_ideal k ι S h (F j)) ?_
  intro g hg
  refine Submodule.iSup_induction (motive := fun x =>
      partialDerivation2 k ι S h x ∈ ⨆ j, partialDerivIdeal k ι S h (F j)) (fun j => F j) hg ?_ ?_ ?_
  · intro j x hx
    exact le_iSup (fun j => partialDerivIdeal k ι S h (F j)) j
      (partial_mem_partial_deriv_ideal k ι S h (F j) hx)
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy

theorem partialDerivIdeal_bounded_iSup_le (h : ι) (n : ℕ) (F : ℕ → Ideal S) :
    partialDerivIdeal k ι S h (⨆ i, ⨆ _ : i ≤ n, F i) ≤
      ⨆ i, ⨆ _ : i ≤ n, partialDerivIdeal k ι S h (F i) :=
  (partialDerivIdeal_iSup_le k ι S h (fun i => ⨆ _ : i ≤ n, F i)).trans
    (iSup_mono fun i => partialDerivIdeal_iSup_le k ι S h (fun _ : i ≤ n => F i))

end Lattice

section PrimeSplitting

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s h : ι)

theorem partial_transform_le_sup_succ
    (hsMem7 : s ∈ T)
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (hMemT12 : h ∈ T) (hNeS : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {coord2 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (iteratedDerivIdeal k i J))
    (i : ℕ) (hi : i < m) :
    partialDerivIdeal k ι S₁ h (L i) ≤ L i ⊔ L (i + 1) := by
  refine partial_deriv_ideal_le k ι S₁ h le_sup_left ?_
  intro g hg
  have hc : m - i = (m - i - 1) + 1 := by omega
  have hSpanMul : Ideal.span {coord2 k ι S₁ s ^ ((m - i - 1) + 1)} * L i
      = Ideal.map φ (iteratedDerivIdeal k i J) := by
    rw [← hc]
    exact hL i (le_of_lt hi)
  have hD : Ideal.map φ (derivIdeal k (iteratedDerivIdeal k i J)) ≤
      Ideal.span {coord2 k ι S₁ s ^ (m - i - 1)} * L (i + 1) := by
    have h2 := hL (i + 1) (by omega)
    have h3 : m - (i + 1) = m - i - 1 := by omega
    rw [h3] at h2
    rw [← iteratedDerivIdeal_succ]
    exact le_of_eq h2.symm
  exact chart_partial_mem_sup k ι S S₁ φ T s hSmoothEtale hs hout hnzd h hMemT12 hNeS
    (iteratedDerivIdeal k i J) (L i) (L (i + 1)) (m - i - 1) hSpanMul hD g hg

theorem iterated_partial_transform_le_iSup
    (hsMem19 : s ∈ T)
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (hMemT12 : h ∈ T) (hNeS : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {coord2 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (iteratedDerivIdeal k i J))
    (l : ℕ) (hl : l ≤ m) :
    iteratedPartialDerivIdeal k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i := by
  revert hl
  induction l with
  | zero =>
      intro _
      rw [iterated_partial_deriv_ideal_zero]
      exact le_iSup₂ (f := fun i (_ : i ≤ 0) => L i) 0 le_rfl
  | succ l ih =>
      intro hl
      rw [iterated_partial_deriv_ideal_succ]
      have hlm : l ≤ m := Nat.le_of_succ_le hl
      have h1 := ih hlm
      refine le_trans (monotone_partial_deriv_ideal k ι S₁ h h1) ?_
      refine le_trans (partialDerivIdeal_bounded_iSup_le k ι S₁ h l L) ?_
      refine iSup_le fun i => iSup_le fun hi => ?_
      have hiLtM : i < m := lt_of_le_of_lt hi (by omega)
      have hPartial := partial_transform_le_sup_succ k ι S S₁ φ T s h
        hsMem19 hSmoothEtale hs hout hnzd hMemT12 hNeS J L m hL i hiLtM
      refine hPartial.trans (sup_le ?_ ?_)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) i (by omega)
      · exact le_iSup₂ (f := fun j (_ : j ≤ l + 1) => L j) (i + 1) (by omega)

theorem iterated_deriv_le_log_transform_sum [Fintype ι]
    (hsMem19 : s ∈ T)
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (hMemT12 : h ∈ T) (hNeS : h ≠ s)
    (J : Ideal S) (L : ℕ → Ideal S₁) (m : ℕ)
    (hL : ∀ i ≤ m,
      Ideal.span {coord2 k ι S₁ s ^ (m - i)} * L i = Ideal.map φ (iteratedDerivIdeal k i J))
    (n : ℕ) (hn : n ≤ m) :
    iteratedDerivIdeal k n (L 0) ≤
      ⨆ i, ⨆ _ : i ≤ n,
        iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S₁ h} : Set S₁)) (n - i) (L i) := by
  refine (iterated_deriv_le_sup_log_partial k ι S₁ h n (L 0)).trans ?_
  refine iSup_le fun l => iSup_le fun hln => ?_
  have hlm : l ≤ m := hln.trans hn
  have h1 : iteratedPartialDerivIdeal k ι S₁ h l (L 0) ≤ ⨆ i, ⨆ _ : i ≤ l, L i :=
    iterated_partial_transform_le_iSup k ι S S₁ φ T s h
      hsMem19 hSmoothEtale hs hout hnzd hMemT12 hNeS J L m hL l hlm
  refine (iteratedLogDerivIdeal_monotone k (Ideal.span ({coord2 k ι S₁ h} : Set S₁)) (n - l) h1).trans ?_
  refine (iteratedLogDerivIdeal_iSup_le k (Ideal.span ({coord2 k ι S₁ h} : Set S₁)) (n - l)
    (fun i => ⨆ _ : i ≤ l, L i)).trans ?_
  refine iSup_le fun i => ?_
  refine (iteratedLogDerivIdeal_iSup_le k (Ideal.span ({coord2 k ι S₁ h} : Set S₁)) (n - l)
    (fun _ : i ≤ l => L i)).trans ?_
  refine iSup_le fun hi => ?_
  have h2 : iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S₁ h} : Set S₁)) (n - l) (L i) ≤
      iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S₁ h} : Set S₁)) (n - i) (L i) :=
    iteratedLogDerivIdeal_mono_index k (Ideal.span ({coord2 k ι S₁ h} : Set S₁))
      (by omega : n - l ≤ n - i) (L i)
  exact h2.trans (le_iSup₂
    (f := fun j (_ : j ≤ n) =>
      iteratedLogDerivIdeal k (Ideal.span ({coord2 k ι S₁ h} : Set S₁)) (n - j) (L j))
    i (hi.trans hln))

end PrimeSplitting

end CoordinateDerivations2
end SchemeGeometry
