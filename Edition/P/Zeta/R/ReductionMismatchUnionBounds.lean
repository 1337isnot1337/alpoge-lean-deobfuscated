/- Reading edition
Gives monotonicity and union bounds for probabilities, nondegeneracy transfers for pairs,
and bounds the mismatch probability of a linear combination of reductions by the
mismatches of its parts.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.ZeroEstimates.W.WeightedPrimeReductionInjectivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem event_measure_mono_of_imp {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono fun o ho => h o ho

theorem event_measure_or_le2 (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B := by
  unfold prob
  exact measureReal_union_le (μ := pairConsistencyIndicator) {o | A o} {o | B o}

theorem nondegenerate_snd_of_pair {M N : ℕ} [NeZero M] [NeZero N] {E₁ : SampleDomain → ZMod M} {E₂ : SampleDomain → ZMod N}
    (hE : Uniform2 (pair2 E₁ E₂)) : Uniform2 E₂ :=
  AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hE

theorem nondegenerate_unit_matrix_transform {M : ℕ} [NeZero M] {E₁ E₂ : SampleDomain → ZMod M} (hE : Uniform2 (pair2 E₁ E₂)) {c₁ : ZMod M} (c₂ : ZMod M)
    (hc : IsUnit c₁) : Uniform2 fun o => c₁ * E₁ o + c₂ * E₂ o := by
  let f : ZMod M × ZMod M →+ ZMod M :=
    { toFun := fun p => c₁ * p.1 + c₂ * p.2
      map_zero' := by simp
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, hu⟩ := hc
    refine ⟨(↑u⁻¹ * y, 0), ?_⟩
    show c₁ * (↑u⁻¹ * y) + c₂ * 0 = y
    rw [mul_zero, add_zero, ← hu, Units.mul_inv_cancel_left]
  exact hE.comp (uniform_fibers_surjective_add_hom f hf)

theorem prob_linear_combo_mismatch_le {M : ℕ} [NeZero M] {E₁ E₂ : SampleDomain → ZMod M} {V₁ V₂ W : SampleDomain → ℤ} (c₁ c₂ : ℤ) :
    prob (fun o => (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ project2 M W o) ≤
      prob (fun o => E₁ o ≠ project2 M V₁ o) + prob (fun o => E₂ o ≠ project2 M V₂ o) +
        prob (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) := by
  have h1 : ∀ o, (c₁ : ZMod M) * E₁ o + (c₂ : ZMod M) * E₂ o ≠ project2 M W o →
      (E₁ o ≠ project2 M V₁ o ∨ E₂ o ≠ project2 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o := by
    intro o h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    apply h
    rw [h₁, h₂]
    simp only [project2, h₃]
    push_cast
    ring
  calc _ ≤ prob (fun o => (E₁ o ≠ project2 M V₁ o ∨ E₂ o ≠ project2 M V₂ o) ∨ W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        event_measure_mono_of_imp h1
    _ ≤ prob (fun o => E₁ o ≠ project2 M V₁ o ∨ E₂ o ≠ project2 M V₂ o) + prob (fun o => W o ≠ c₁ * V₁ o + c₂ * V₂ o) :=
        event_measure_or_le2 _ _
    _ ≤ _ := by linarith [event_measure_or_le2 (fun o => E₁ o ≠ project2 M V₁ o) (fun o => E₂ o ≠ project2 M V₂ o)]

theorem reduction_injective_and_nonzero (ω : PrimeWeights2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (hHLower2 : 1 ≤ Hn)
    (hNuBounds : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) {a : ℕ} (hOneLeA3 : 1 ≤ a) (hALeTwo2 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hoff : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) :
    ω.ForMostGoodPrimes (((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / ω.Λ) fun P =>
      (Function.Injective fun v => ((ν v : ℤ) : algClosureZMod P)) ∧ ((a : ℕ) : algClosureZMod P) ≠ 0 ∧
        ∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : algClosureZMod P) ≠ 0 := by
  classical
  set N : Finset ℤ := Finset.univ.image fun v => (a : ℤ) * ν v with hN
  have ha0 : (0 : ℤ) < a := by exact_mod_cast hOneLeA3
  have hinj : Function.Injective fun v => (a : ℤ) * ν v := fun v v' h => hν (mul_left_cancel₀ ha0.ne' h)
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hALeTwo : (a : ℝ) ≤ 2 := by exact_mod_cast hALeTwo2
  have hOneLeA : (1 : ℝ) ≤ a := by exact_mod_cast hOneLeA3
  have hWiNonneg : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have hNBound : ∀ x ∈ N, |(x : ℝ)| ≤ 3 * Hn := by
    intro x hx
    rw [hN, Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hNuBounds v).1
    have h2 := (hNuBounds v).2
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsN : (a : ℤ) * wi + 1 ∉ N := by
    intro hs
    rw [hN, Finset.mem_image] at hs
    obtain ⟨v, -, hv⟩ := hs
    apply hoff v
    linear_combination -hv
  have hNewBound : |(((a : ℤ) * wi + 1 : ℤ) : ℝ)| ≤ 3 * Hn := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hM := most_primes_injOn_reduction ω (N := N) (s := (a : ℤ) * wi + 1) (Hn := 3 * Hn) (by linarith) hNBound hsN hNewBound
  rw [hcard] at hM
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hM (by rw [show (2 : ℝ) * (3 * Hn) = 6 * Hn by ring]) ?_
  intro P hP hI
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 := ω.primeGe P hP
  have hc : ∀ x y : ℤ, ((x : algClosureZMod P) = (y : algClosureZMod P)) ↔ ((x : ZMod (P : ℕ)) = (y : ZMod (P : ℕ))) := by
    intro x y
    rw [← map_intCast (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)) x,
      ← map_intCast (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)) y]
    exact (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective.eq_iff
  have hmem : ∀ v, (a : ℤ) * ν v ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    intro v
    rw [Finset.coe_insert]
    exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)))
  have hMemInsert : (a : ℤ) * wi + 1 ∈ ((insert ((a : ℤ) * wi + 1) N : Finset ℤ) : Set ℤ) := by
    rw [Finset.coe_insert]
    exact Set.mem_insert _ _
  refine ⟨fun v v' h => ?_, fun h0 => ?_, fun v h0 => ?_⟩
  · have h1 := (hc _ _).1 h
    apply hinj
    apply hI (hmem v) (hmem v')
    show (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v' : ℤ) : ZMod (P : ℕ))
    push_cast
    rw [h1]
  · have h1 : ((a : ℕ) : ZMod (P : ℕ)) = 0 := by
      apply (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective
      rw [map_natCast, h0, map_zero]
    have h2 := (CharP.cast_eq_zero_iff (ZMod (P : ℕ)) (P : ℕ) a).1 h1
    have := Nat.le_of_dvd (by omega) h2
    omega
  · have h1 := (hc _ 0).1 (by rw [h0]; simp)
    apply hsN
    have h2 := hI hMemInsert (hmem v) (by
      show (((a : ℤ) * wi + 1 : ℤ) : ZMod (P : ℕ)) = (((a : ℤ) * ν v : ℤ) : ZMod (P : ℕ))
      push_cast at h1 ⊢
      linear_combination h1)
    rw [h2]
    exact Finset.mem_image_of_mem (fun v => (a : ℤ) * ν v) (Finset.mem_univ v)

end ZetaTheory.WeightedStepFiberCompatibility.Approximation15
