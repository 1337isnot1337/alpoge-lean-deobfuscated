/- Reading edition
Shows that for γ in Γ0(N), the change in the sum of Φ over the h translates (τ+i)/h equals
h times the γ-cocycle of Φ plus a cocycle for some Γ1(M) element.
-/

module
public import P.Consequences.M.ModularTransformationDifferences
public import P.Consequences.H.HeckeTranslateEquivariance

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem sum_translates_cocycle_decomposition {Φ : ℍ → ℂ} {M N h : ℕ} (hh : 0 < h) (hMN : M ∣ N)
    (hΦ : ∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ, transformationDifference Φ γ τ = transformationDifference Φ γ τ') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) (ρ : Equiv.Perm (Fin h)) (δ : Fin h → SL(2, ℤ))
    (hδ : ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (h : ℤ)]) :
    ∃ g ∈ Gamma1 M, ∀ τ : ℍ,
      ∑ i ∈ Finset.range h, Φ (heckeTranslate h i (γ • τ)) - ∑ i ∈ Finset.range h, Φ (heckeTranslate h i τ) =
        h * transformationDifference Φ γ τ + transformationDifference Φ g τ := by
  have hShiftBound5 : Gamma1 N ≤ Gamma1 M := Gamma1_le_of_dvd hMN
  have hCardPos : Gamma0 N ≤ Gamma0 M := Gamma0_le_of_dvd hMN
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin h)), δ i * γ⁻¹ ∈ Gamma1 M := fun i _ => hShiftBound5 (hδ i).1
  obtain ⟨g, hMemSpan, hgTau⟩ :=
    exists_transformationDifference_sum (Gamma1_in_Gamma0 M) hΦ Finset.univ (fun i => δ i * γ⁻¹) hg
  refine ⟨g, hMemSpan, fun τ => ?_⟩
  have key : ∀ i : Fin h, Φ (heckeTranslate h i (γ • τ)) =
      Φ (heckeTranslate h (ρ i) τ) + transformationDifference Φ (δ i * γ⁻¹) τ + transformationDifference Φ γ τ := by
    intro i
    have hgi : δ i * γ⁻¹ ∈ Gamma0 M := Gamma1_in_Gamma0 M (hg i (Finset.mem_univ i))
    rw [heckeTranslate_smul hh (hδ i).2 τ]
    have h1 := transformationDifference_mul hΦ hgi γ (heckeTranslate h (ρ i) τ)
    rw [inv_mul_cancel_right, hΦ _ hgi (heckeTranslate h (ρ i) τ) τ,
      hΦ _ (hCardPos hγ) (heckeTranslate h (ρ i) τ) τ] at h1
    simp only [transformationDifference] at h1 ⊢
    linear_combination h1
  have hsum : ∑ i ∈ Finset.range h, Φ (heckeTranslate h i (γ • τ)) =
      ∑ i : Fin h, Φ (heckeTranslate h i (γ • τ)) :=
    (Fin.sum_univ_eq_sum_range (fun i => Φ (heckeTranslate h i (γ • τ))) h).symm
  have hsum' : ∑ i ∈ Finset.range h, Φ (heckeTranslate h i τ) = ∑ i : Fin h, Φ (heckeTranslate h (ρ i) τ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Φ (heckeTranslate h i τ)) h]
    exact (Equiv.sum_comp ρ (fun i : Fin h => Φ (heckeTranslate h i τ))).symm
  rw [hsum, hsum', hgTau τ]
  simp only [key, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end ArithmeticResults
