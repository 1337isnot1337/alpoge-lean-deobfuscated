/- Reading edition
Proves the imported bounded agreement count statement. Admissible agreement records, whose
weight component is bounded by the given bound, are finite in number and at most the stated
counting bound. The proof encodes each record injectively into a finite product. The integer
box factor and a factorial bound for the equivalence factor bound that product. Despite their
names, the chart code definitions encode agreement records, not geometric charts, and the
final theorem gives an upper bound, not an exact count. The bounded agreement count name is
both the local namespace and the imported statement.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements

namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ProjectiveEstimates.LevelBounds
open Fintype (card)

namespace BoundedAgreementCount

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def chartCode (κ : GaussianRayAgreement σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem chartCode_injective : Function.Injective (chartCode : GaussianRayAgreement σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [chartCode, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def chartCodeSpace (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem chartCode_mem_space {W : ℕ} {κ : GaussianRayAgreement σ s s' r} (h : κ.isAdmissibleKind W) :
    chartCode κ ∈ chartCodeSpace σ s s' r W := by
  simp only [chartCodeSpace, chartCode, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
    Finset.mem_Icc, true_and, and_true]
  intro l
  have := h.1 l
  omega

theorem card_equiv_le_factorial : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_chartCodeSpace_le (W : ℕ) : (chartCodeSpace σ s s' r W).card ≤ countingBound2 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hCardIcc : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hCardIcc, Finset.prod_const, Finset.card_univ, hN]
  simp only [chartCodeSpace, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_equiv_le_factorial (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold countingBound2
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end BoundedAgreementCount

open BoundedAgreementCount in
theorem bounded_charts_count : BoundedAgreementCount := by
  intro σ _ _ s s' r W
  have hsub : chartCode '' {κ : GaussianRayAgreement σ s s' r | κ.isAdmissibleKind W} ⊆ ↑(chartCodeSpace σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact chartCode_mem_space hκ
  have hinj : Set.InjOn chartCode {κ : GaussianRayAgreement σ s s' r | κ.isAdmissibleKind W} := chartCode_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (chartCode '' {κ : GaussianRayAgreement σ s s' r | κ.isAdmissibleKind W}).ncard ≤
        (↑(chartCodeSpace σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (chartCodeSpace σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ countingBound2 (card σ + r) s' W := card_chartCodeSpace_le W

end ArithBounds.ProjectiveEstimates.TransferCertificate
