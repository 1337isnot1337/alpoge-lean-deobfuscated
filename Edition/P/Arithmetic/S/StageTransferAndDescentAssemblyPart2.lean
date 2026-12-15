/- Reading edition
Shows the vanishing index is monotone in the level, produces modular rescalings of integer
vectors when p does not divide q, and assembles the stage transfer and homogenized descent
into the kernel statement.
-/

import P.Arithmetic.W.WittStageHomogenizationTransferPart2

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem null_mono {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

theorem exists_residue_of_prime_not_dvd {α : Type} (q p n : ℕ) (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q) (y : α → ℤ) (e : α → ℕ) :
    ∃ y' : α → ℤ, scaledCongruence q ((p : ℤ) ^ n) y e y' := by
  have hpq' : ¬ p ∣ q := fun h => hpq (by exact_mod_cast h)
  have hc : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq')
  choose a b hab using fun l => (hc.symm.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

theorem derive_from_stage_transfer_and_descent : deriveFromStageTransferAndDescent := by
  intro hKc hDescent ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs hSegmentImpl J z ρ u g τ γ q hJLowerBound hH p _ hpq hVanish
  obtain ⟨z', hz'⟩ := exists_residue_of_prime_not_dvd q p n (Fact.out) hpq (y' n k q J z u) (e' n k q J τ z u)
  have key : ∀ j ≤ s, ∀ F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k
      (fun i => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) τ γ
      (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) j,
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, hKcSpec⟩ :=
        hKc ι κ φ n s k hn hι hκ hφ hnk hs hSegmentImpl J z ρ u g τ γ hJLowerBound hH p j (by omega) b hb
      exact hDescent ι φ n s k hn J z u τ q p hpq (levelExponent n k γ j) b hle z' hz'
        (hVanish z' hz' _ (null_mono p _ n (hSecondCoord k) _ _ _ _ (by omega : j + 1 ≤ s) hKcSpec))
  exact key s le_rfl

end ArithmeticCore.E.PositivelyHomogeneous
