/- Reading edition
Defines an admissible sequence of points with sections nonvanishing at each new point and
vanishing to prescribed order at earlier ones, and shows it extends by one point.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def HasSuccessiveSeparatingSections (U : BranchedDomain X (n + 1)) (Λ : X → ℝ) (μ : ℕ) {r : ℕ} (ξ : Fin r → ComplexVec (n + 1)) : Prop :=
  ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.boundedStepPoints ((k : ℝ) • Λ),
    (∀ x ∈ U.stableLead (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.VanishesToOrderAt σ (ξ j) (k * μ)

omit [TopologicalSpace X] in
private lemma eq_zero_on_fiber_of_vanishes {U : BranchedDomain X (n + 1)} {σ : X → ℂ} {ξ : ComplexVec (n + 1)} {m : ℕ}
    (h : U.VanishesToOrderAt σ ξ m) (hm : 0 < m) : ∀ x ∈ U.stableLead ξ, σ x = 0 := by
  obtain ⟨C, hC⟩ := h
  intro x hx
  have := hC.self_of_nhds x hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma admissible_snoc2 {U : BranchedDomain X (n + 1)} {Λ : X → ℝ} {μ r : ℕ} {ξ : Fin r → ComplexVec (n + 1)}
    (hξ : HasSuccessiveSeparatingSections U Λ μ ξ) {η : ComplexVec (n + 1)} (hη : MvPolynomial.eval η U.Δ ≠ 0) {k : ℕ} (hk : 0 < k)
    {σ : X → ℂ} (hσ : σ ∈ U.boundedStepPoints ((k : ℝ) • Λ)) (hNonzero : ∀ x ∈ U.stableLead η, σ x ≠ 0)
    (hXiProp2 : ∀ j, U.VanishesToOrderAt σ (ξ j) (k * μ)) :
    HasSuccessiveSeparatingSections U Λ μ (Fin.snoc ξ η : Fin (r + 1) → ComplexVec (n + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    refine ⟨hη, k, hk, σ, hσ, hNonzero, fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => simpa only [Fin.snoc_castSucc] using hXiProp2 j
  | cast i =>
    obtain ⟨hi, k', hk', σ', hσ', hne', hSnocProp⟩ := hξ i
    simp only [Fin.snoc_castSucc]
    refine ⟨hi, k', hk', σ', hσ', hne', fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast j => simpa only [Fin.snoc_castSucc] using hSnocProp j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem exists_points_step : ExistsPointsStep := by
  intro l _ hLevel n μ X _ U Λ hU hΛ hμ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hSection := l.hAddition3 (n + 1) X U hU.1
  have hDeltaNe4 : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0 := hU.1.2.1 x₀ hx₀
  have hPosCount : 0 < U.indexWeight := by
    rw [← hSection.2.1 _ hDeltaNe4]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have hNonempty : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.stableLead ξ).Nonempty := fun ξ hξ =>
    Set.nonempty_of_ncard_ne_zero (by rw [hSection.2.1 ξ hξ]; exact hPosCount.ne')
  have hBound : ∀ r (ξ : Fin r → ComplexVec (n + 1)), HasSuccessiveSeparatingSections U Λ μ ξ →
      r ≤ ⌈U.volume3 (Λ + (μ : ℝ) • U.α)⌉₊ := by
    intro r ξ h
    have h1 := hLevel n μ r X U Λ ξ hU hΛ h
    have hpos : (1 : ℝ) ≤ U.indexWeight * μ ^ (n + 1) := by
      have : 1 ≤ U.indexWeight * μ ^ (n + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hPosCount.ne' (pow_ne_zero _ hμ.ne'))
      exact_mod_cast this
    have : (r : ℝ) ≤ ⌈U.volume3 (Λ + (μ : ℝ) • U.α)⌉₊ :=
      calc (r : ℝ) = r * 1 := (mul_one _).symm
        _ ≤ r * (U.indexWeight * μ ^ (n + 1)) := by gcongr
        _ = r * U.indexWeight * μ ^ (n + 1) := by ring
        _ ≤ U.volume3 (Λ + (μ : ℝ) • U.α) := h1
        _ ≤ ⌈U.volume3 (Λ + (μ : ℝ) • U.α)⌉₊ := Nat.le_ceil _
    exact_mod_cast this
  let S := {r : ℕ | ∃ ξ : Fin r → ComplexVec (n + 1), HasSuccessiveSeparatingSections U Λ μ ξ}
  have hS0 : 0 ∈ S := ⟨Fin.elim0, fun i => i.elim0⟩
  have hBddAbove : BddAbove S := ⟨_, fun r ⟨ξ, h⟩ => hBound r ξ h⟩
  obtain ⟨ξ, hξ⟩ := Nat.sSup_mem ⟨0, hS0⟩ hBddAbove
  refine ⟨sSup S, ξ, ?_, fun i => (hξ i).1, hLevel n μ _ X U Λ ξ hU hΛ hξ, ?_⟩
  · have key : ∀ i j, i < j → ξ i ≠ ξ j := by
      intro i j h hij
      obtain ⟨hΔ, k, hk, σ, -, hσ, hSupportCond⟩ := hξ j
      obtain ⟨x, hx⟩ := hNonempty _ hΔ
      exact hσ x hx (eq_zero_on_fiber_of_vanishes (hSupportCond i h) (Nat.mul_pos hk hμ) x (hij ▸ hx))
    intro i j hij
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ hXiProp2
    by_contra hSigma
    have hsupp : ∃ x ∈ U.Ω, σ x ≠ 0 := by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      apply hSigma
      funext x
      by_cases hx : x ∈ U.Ω
      · exact imported_bound_spec x hx
      · exact hσ.2.1 x hx
    have hPreconn := (hSection.2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hsupp).2
    have hO : IsOpen {η : ComplexVec (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    have hMeasurePos := (hO.measure_pos volume ⟨U.p x₀, hDeltaNe4⟩).ne'
    obtain ⟨η, hEtaMem, hEtaNotMem⟩ : ({η : ComplexVec (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} \
        U.p '' {x ∈ U.Ω | σ x = 0}).Nonempty :=
      nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null hPreconn])
    have hApplied := admissible_snoc2 hξ hEtaMem hk hσ (fun x hx h0 => hEtaNotMem ⟨x, ⟨hx.1, h0⟩, hx.2⟩) hXiProp2
    have := le_csSup hBddAbove ⟨_, hApplied⟩
    omega

end ArithmeticCore.MilnorWood2.Normalization2
