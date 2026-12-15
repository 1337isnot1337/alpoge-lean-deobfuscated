/- Reading edition
Proves specialisation inverts a variable renaming, extracts a uniform exponent from
monotone finite families, and combines these into a saturation result whose statement
depends on undefined predicates.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem specialize_rename_cast_succ {n : ℕ} (lam : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) : substituteLastLinearForm lam (rename Fin.castSucc p) = p := by
  unfold substituteLastLinearForm
  rw [aeval_rename]
  have h : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext i
    simp
  rw [h, aeval_X_left_apply]

private theorem exists_uniform_index_of_mono {α : Type} (t : Finset α) (Q : ℕ → α → Prop)
    (hmono : ∀ a k k', k ≤ k' → Q k a → Q k' a) (h : ∀ a ∈ t, ∃ k, Q k a) :
    ∃ K, ∀ a ∈ t, Q K a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b t hb ih =>
    obtain ⟨K, hK⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    obtain ⟨k, hk⟩ := h b (Finset.mem_insert_self b t)
    refine ⟨max K k, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hmono _ _ _ (le_max_right _ _) hk
    · exact hmono _ _ _ (le_max_left _ _) (hK c hc)

private theorem pow_mul_mem_ideal_of_le {R : Type} [CommSemiring R] {J : Ideal R} {x g : R}
    {k k' : ℕ} (hle : k ≤ k') (hk : x ^ k * g ∈ J) : x ^ k' * g ∈ J := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact J.mul_mem_left _ hk

theorem saturation_exponent_assembly : ValidChartFromMinimalPrime := by
  intro hsep hchar hKey hPreserved n ρ fieldInputs hI
  classical
  obtain ⟨P, hPPrime, hPChar⟩ := hchar n (Ideal.ofList (ρ ++ fieldInputs)) hI
  have hPprime : P.IsPrime := hPPrime.1.1
  have hIP : Ideal.ofList (ρ ++ fieldInputs) ≤ P := hPPrime.1.2
  obtain ⟨s, hs⟩ := hKey n P hPprime hPChar
  obtain ⟨σ, hSigmaMem, hσ⟩ :=
    hsep (MvPolynomial (Fin n) ℤ) (Ideal.ofList (ρ ++ fieldInputs)) P hPPrime
  obtain ⟨hsFirst, hsSecond, hsThird, hsFourth, hsFifth, hsSixth, -⟩ := id hs
  have hRhoSub : ∀ f ∈ ρ, f ∈ P := fun f hf =>
    hIP (Ideal.subset_span (List.mem_append_left fieldInputs hf))
  obtain ⟨k, hk⟩ := exists_uniform_index_of_mono ρ.toFinset
    (fun k f => (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations)
    (fun _ _ _ hle h => pow_mul_mem_ideal_of_le hle h)
    (fun f hf => hPreserved n P s hs f (hRhoSub f (List.mem_toFinset.1 hf)))
  have hEqnMem2 : ∀ e ∈ s.equations, substituteLastLinearForm s.coefficients4 e ∈ P := by
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hsSecond
    · exact hsThird x hx
  obtain ⟨N, hN⟩ := exists_uniform_index_of_mono
    (insert s.mainEquation (s.others.image s.coordinateEquation))
    (fun N e => (σ * substituteLastLinearForm s.coefficients4 e) ^ N ∈ Ideal.ofList (ρ ++ fieldInputs))
    (fun _ _ _ hle h => Ideal.pow_mem_of_pow_mem _ h hle)
    (fun e he => hσ _ (hEqnMem2 e (by simpa [PrimitiveElementChart.equations] using he)))
  set M := pderiv (Fin.last n) s.mainEquation * s.denominator ^ s.others.card with hM
  set Δ := (s.leading * s.denominator) ^ (k + 1) *
    (rename Fin.castSucc σ * s.discriminant * M) with hDeltaDef2
  have hΔ : substituteLastLinearForm s.coefficients4 Δ =
      (substituteLastLinearForm s.coefficients4 (s.leading * s.denominator) ^ (k + 1) *
        (substituteLastLinearForm s.coefficients4 s.discriminant * substituteLastLinearForm s.coefficients4 M)) * σ := by
    simp only [hDeltaDef2, map_mul, map_pow, specialize_rename_cast_succ]
    ring
  have hderiv : substituteLastLinearForm s.coefficients4 (pderiv (Fin.last n) s.mainEquation) ∉ P := by
    intro h
    apply hsSixth
    rw [← hsFirst.2.2.2.2.2.2.2, map_add, map_mul, map_mul]
    exact P.add_mem (P.mul_mem_left _ hsSecond) (P.mul_mem_left _ h)
  have hLeadNotMem : substituteLastLinearForm s.coefficients4 (s.leading * s.denominator) ∉ P := by
    rw [map_mul]
    exact fun h => (hPprime.mem_or_mem h).elim hsFourth hsFifth
  have hMNotMem : substituteLastLinearForm s.coefficients4 M ∉ P := by
    rw [hM, map_mul, map_pow]
    intro h
    rcases hPprime.mem_or_mem h with h | h
    · exact hderiv h
    · exact hsFifth (hPprime.mem_of_pow_mem _ h)
  refine ⟨s, Δ, hsFirst, ?_, ?_, ?_, ?_, ?_, ⟨N, ?_⟩, ?_⟩
  · exact (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact (dvd_pow (dvd_mul_left _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro f hf
    have h := pow_mul_mem_ideal_of_le (Nat.le_succ k) (hk f (List.mem_toFinset.2 hf))
    have hrw : Δ * rename Fin.castSucc f = (rename Fin.castSucc σ * s.discriminant * M) *
        ((s.leading * s.denominator) ^ (k + 1) * rename Fin.castSucc f) := by
      rw [hDeltaDef2]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ h
  · intro e he
    have hNe := hN e (by simpa [PrimitiveElementChart.equations] using he)
    have hrw : substituteLastLinearForm s.coefficients4 Δ ^ N * substituteLastLinearForm s.coefficients4 e ^ N =
        (substituteLastLinearForm s.coefficients4 (s.leading * s.denominator) ^ (k + 1) *
          (substituteLastLinearForm s.coefficients4 s.discriminant * substituteLastLinearForm s.coefficients4 M)) ^ N *
        (σ * substituteLastLinearForm s.coefficients4 e) ^ N := by
      rw [hΔ]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hNe
  · intro hmem
    have h := hIP hmem
    rw [hΔ] at h
    rcases hPprime.mem_or_mem h with h | h
    · rcases hPprime.mem_or_mem h with h | h
      · exact hLeadNotMem (hPprime.mem_of_pow_mem _ h)
      · rcases hPprime.mem_or_mem h with h | h
        · exact hsSixth h
        · exact hMNotMem h
    · exact hSigmaMem h

end ArithmeticCore.AbelianHeights2
