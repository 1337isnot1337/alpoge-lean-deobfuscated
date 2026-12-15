/- Reading edition
Bounds the energy of degenerate sphere quadruples, where the sum vanishes or the pairs
coincide, by three times the squared ℓ² mass, using relations determined by either pair.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyCaseSplit

public section

namespace ArithmeticCore.IntegralPointCounting2.MainBound

namespace DegenerateEnergyBound

private theorem ncard_le_one_of_eq_const {α : Type*} {s : Set α} (c : α) (h : ∀ x ∈ s, x = c) :
    (s.ncard : ℝ) ≤ 1 := by
  have hle := Set.ncard_le_ncard (show s ⊆ {c} from fun x hx => h x hx) (Set.finite_singleton c)
  rw [Set.ncard_singleton] at hle
  exact_mod_cast hle

private theorem energy_le_of_bijective_relation (hS : QuadrupleSumBoundOfFiberBounds) (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ)
    (forward backward : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ))
    (hForward3 : ∀ p q r s, R p q r s → (r, s) = forward p q)
    (hBackward : ∀ p q r s, R p q r s → (p, q) = backward r s) :
    quadrupleSum d n R a ≤ sphereL2NormSq d n a ^ 2 := by
  have hbound := hS d n R 1 a
    (fun p _ q _ => ncard_le_one_of_eq_const (forward p q) fun targetPair h => hForward3 p q targetPair.1 targetPair.2 h.2.2)
    (fun r _ s _ => ncard_le_one_of_eq_const (backward r s) fun sourcePair h => hBackward sourcePair.1 sourcePair.2 r s h.2.2)
  simpa using hbound

end DegenerateEnergyBound

open DegenerateEnergyBound in
theorem degenerate_energy_bound_holds (hS : QuadrupleSumBoundOfFiberBounds) (hQ : quadrupleSumMonotoneFacts) : DegenerateEnergyBound := by
  intro d n a
  have hDiagonalBound : quadrupleSum d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄) a ≤ sphereL2NormSq d n a ^ 2 :=
    energy_le_of_bijective_relation hS d n _ a (fun p q => (p, q)) (fun r s => (r, s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hswap : quadrupleSum d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃) a ≤ sphereL2NormSq d n a ^ 2 :=
    energy_le_of_bijective_relation hS d n _ a (fun p q => (q, p)) (fun r s => (s, r))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hneg : quadrupleSum d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) a ≤ sphereL2NormSq d n a ^ 2 :=
    energy_le_of_bijective_relation hS d n _ a (fun p q => (-p, -q)) (fun r s => (-r, -s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hOppositePairsLe : quadrupleSum d n (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a ≤ sphereL2NormSq d n a ^ 2 :=
    (hQ d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) (fun _ _ _ _ => False) a).2.2.trans_le hneg
  have hcover := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).1
    (by
      rintro x₁ x₂ x₃ x₄ ⟨hsum, h | h | h⟩
      · exact Or.inr (Or.inr ⟨by linear_combination h, by linear_combination h - hsum⟩)
      · exact Or.inl ⟨h, by linear_combination hsum - h⟩
      · exact Or.inr (Or.inl ⟨h, by linear_combination hsum - h⟩))
  have hDirectPairing := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).2.1
  have hCrossPairing := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃)
    (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a).2.1
  linarith

end ArithmeticCore.IntegralPointCounting2.MainBound
