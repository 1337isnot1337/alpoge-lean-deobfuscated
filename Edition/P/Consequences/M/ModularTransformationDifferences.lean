/- Reading edition
Defines transformation differences on the upper half-plane, proves congruence subgroup
inclusions under level divisibility and derives product, integer-power and finite-sum
rules for constant differences.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def transformationDifference (Φ : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := Φ (γ • τ) - Φ τ

theorem Gamma0_le_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  simpa using congrArg (ZMod.castHom h (ZMod M)) hγ

theorem Gamma1_le_of_dvd {M N : ℕ} (h : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro γ hγ
  rw [Gamma1_mem] at hγ ⊢
  obtain ⟨h1, h2, h3⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · have hFirst := congrArg (ZMod.castHom h (ZMod M)) h1
    rwa [map_intCast, map_one] at hFirst
  · have h2' := congrArg (ZMod.castHom h (ZMod M)) h2
    rwa [map_intCast, map_one] at h2'
  · simpa using congrArg (ZMod.castHom h (ZMod M)) h3

theorem transformationDifference_mul {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, transformationDifference Φ γ τ = transformationDifference Φ γ τ') {γ₁ : SL(2, ℤ)} (h₁ : γ₁ ∈ Γ)
    (γ₂ : SL(2, ℤ)) (τ : ℍ) : transformationDifference Φ (γ₁ * γ₂) τ = transformationDifference Φ γ₁ τ + transformationDifference Φ γ₂ τ := by
  have h := hΦ γ₁ h₁ (γ₂ • τ) τ
  simp only [transformationDifference, mul_smul] at h ⊢
  linear_combination h

theorem transformationDifference_zpow {Φ : ℍ → ℂ} {Γ : Subgroup SL(2, ℤ)}
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, transformationDifference Φ γ τ = transformationDifference Φ γ τ') {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (n : ℤ)
    (τ : ℍ) : transformationDifference Φ (γ ^ n) τ = n * transformationDifference Φ γ τ := by
  have hinv : transformationDifference Φ γ⁻¹ τ = -transformationDifference Φ γ τ := by
    have h := transformationDifference_mul hΦ hγ γ⁻¹ τ
    rw [mul_inv_cancel, show transformationDifference Φ 1 τ = 0 by simp [transformationDifference]] at h
    linear_combination -h
  induction n using Int.induction_on with
  | zero => simp [transformationDifference]
  | succ k ih =>
    rw [zpow_add_one, transformationDifference_mul hΦ (zpow_mem hγ _), ih]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, transformationDifference_mul hΦ (zpow_mem hγ _), ih, hinv]
    push_cast
    ring

theorem exists_transformationDifference_sum {Φ : ℍ → ℂ} {Γ H : Subgroup SL(2, ℤ)} (hH : H ≤ Γ)
    (hΦ : ∀ γ ∈ Γ, ∀ τ τ' : ℍ, transformationDifference Φ γ τ = transformationDifference Φ γ τ') {ι : Type*} (s : Finset ι)
    (g : ι → SL(2, ℤ)) (hg : ∀ i ∈ s, g i ∈ H) :
    ∃ g' ∈ H, ∀ τ : ℍ, transformationDifference Φ g' τ = ∑ i ∈ s, transformationDifference Φ (g i) τ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem H, fun τ => by simp [transformationDifference]⟩
  | @insert i s hi ih =>
    obtain ⟨g', hg', hτ⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hgi := hg i (Finset.mem_insert_self i s)
    refine ⟨g i * g', mul_mem hgi hg', fun τ => ?_⟩
    rw [transformationDifference_mul hΦ (hH hgi), hτ, Finset.sum_insert hi]

end ArithmeticResults
