/- Reading edition
Combines bounds on successive derivative ratios with a single-coordinate product identity
to control iterated derivative values at curve points.
-/

module
public import P.Consequences.L.LocalBoundsPipelineStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField

private lemma prod_zpow_single_natCast {M : Type} [DecidableEq M] [Fintype M] (μ : M → ℝ) (i : M) (j : ℕ) :
    ∏ k, μ k ^ (Pi.single i (j : ℤ) : M → ℤ) k = μ i ^ j := by
  rw [Fintype.prod_eq_single i (fun k hk => by simp [hk])]
  simp

private lemma place_iterate_derivative_le {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hV : PlaceResidueProperties) (D : Derivation F K K) (O : points2 F K) (w : AbsoluteValue F ℝ) (f : K)
    (L : ℕ) (μ ν : ℝ) (hμ : 0 < μ) (hν : 1 ≤ ν) (h0 : w (residueValue O f) ≤ ν)
    (hr : ∀ m < L, D^[m] f ≠ 0 →
      residueValue O (D^[m] f) ≠ 0 ∧ w (residueValue O (D^[m + 1] f) / residueValue O (D^[m] f)) ≤ μ) :
    ∀ j ≤ L, w (residueValue O (D^[j] f)) ≤ μ ^ j * ν := by
  have hValueZero : residueValue O (0 : K) = 0 := by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ m ih =>
    have hm : m < L := hj
    have hInduction := ih hm.le
    by_cases hf : D^[m] f = 0
    · have : D^[m + 1] f = 0 := by
        rw [Function.iterate_succ_apply', hf, map_zero]
      rw [this, hValueZero, map_zero]
      positivity
    · obtain ⟨hNonzero, hle⟩ := hr m hm hf
      have hw : w (residueValue O (D^[m] f)) ≠ 0 := by simpa using hNonzero
      have hpos : 0 < w (residueValue O (D^[m] f)) := lt_of_le_of_ne (by positivity) (Ne.symm hw)
      rw [map_div₀, div_le_iff₀ hpos] at hle
      calc w (residueValue O (D^[m + 1] f)) ≤ μ * w (residueValue O (D^[m] f)) := hle
        _ ≤ μ * (μ ^ m * ν) := by gcongr
        _ = μ ^ (m + 1) * ν := by ring

theorem local_bounds_of_derivative_ratios : SpecializationRestrictionsCriterion := by
  intro hV F K _ _ _ _ 𝓑 q M _ _ x Γ L S w μ ν θ hμ hν hθ hS _ hΓ hdiff
  refine ⟨fun i f hf => ⟨(hΓ i f hf).1, fun j hj => ?_⟩, fun i c hc => ?_⟩
  · rw [hS]
    obtain ⟨_, h0, hr⟩ := hΓ i f hf
    have := place_iterate_derivative_le hV 𝓑.D (x i) w f L (μ i) ν (hμ i) hν h0 hr j hj
    rw [prod_zpow_single_natCast]
    simpa using this
  · obtain ⟨hNonzero, hle⟩ := hdiff i c hc
    refine ⟨hNonzero, ?_⟩
    rw [hS]
    have h1 : ∏ k, μ k ^ (Pi.single i ((1 : ℕ) : ℤ) : M → ℤ) k = μ i ^ 1 := prod_zpow_single_natCast μ i 1
    simp only [Nat.cast_one] at h1
    rw [h1]
    simpa using hle

end ArithmeticResults.Curves2
