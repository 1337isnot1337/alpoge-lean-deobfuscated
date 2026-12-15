/- Reading edition
Proves that if a finite product of functions admitting bounded-pole q-expansions vanishes
identically, then one of its factors vanishes identically.
-/

module
public import P.AdditionalResults.Q.QExpansionArithmeticAndUniqueness

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem HasQExpansionWithPole.exists_eq_zero_of_prod_eq_zero {ι : Type*} {s : Finset ι} {N β : ℕ}
    {F : ι → ℍ → ℂ} {c : ι → ℕ → A} (hN : 0 < N) (hF : ∀ i ∈ s, HasQExpansionWithPole N β (c i) (F i))
    (h : ∀ τ, ∏ i ∈ s, F i τ = 0) : ∃ i ∈ s, F i = 0 := by
  classical
  obtain ⟨Φ, hPhiDef⟩ : ∃ Φ : ι → PowerSeries ℂ,
      ∀ i, Φ i = PowerSeries.mk fun n ↦ algebraMap A ℂ (c i n) := ⟨_, fun _ ↦ rfl⟩
  have hProdHasSum : ∀ τ : ℍ, HasSum (fun n ↦ PowerSeries.coeff n (∏ i ∈ s, Φ i) * qParam N τ ^ n)
      (∏ i ∈ s, qParam N τ ^ β * F i τ) := by
    intro τ
    have key : ∀ t ⊆ s, HasSum (fun n ↦ PowerSeries.coeff n (∏ i ∈ t, Φ i) * qParam N τ ^ n)
        (∏ i ∈ t, qParam N τ ^ β * F i τ) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        simpa using hasSum_single (f := fun n ↦ PowerSeries.coeff n (1 : PowerSeries ℂ) *
          qParam N τ ^ n) 0 (fun n hn ↦ by simp [PowerSeries.coeff_one, hn])
      | insert j t hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        have hjs := ht (Finset.mem_insert_self j t)
        have hΦ : HasSum (fun n ↦ PowerSeries.coeff n (Φ j) * qParam N τ ^ n)
            (qParam N τ ^ β * F j τ) := by
          simpa [hPhiDef] using hF j hjs τ
        have hCoeffEq : (fun n ↦ PowerSeries.coeff n (Φ j * ∏ i ∈ t, Φ i) * qParam N τ ^ n) =
            fun n ↦ (∑ kl ∈ Finset.antidiagonal n, PowerSeries.coeff kl.1 (Φ j) *
              PowerSeries.coeff kl.2 (∏ i ∈ t, Φ i)) * qParam N τ ^ n := by
          funext n
          rw [PowerSeries.coeff_mul]
        rw [hCoeffEq]
        exact hasSum_cauchy_product_pow (x := fun n ↦ PowerSeries.coeff n (Φ j))
          (y := fun n ↦ PowerSeries.coeff n (∏ i ∈ t, Φ i)) hΦ
          (ih fun x hx ↦ ht (Finset.mem_insert_of_mem hx))
    exact key s subset_rfl
  have hProdZero : ∏ i ∈ s, Φ i = 0 := by
    ext n
    simpa using q_coeff_zero_of_hasSum_zero hN
      (d := fun n ↦ PowerSeries.coeff n (∏ i ∈ s, Φ i))
      (fun τ ↦ by simpa [Finset.prod_mul_distrib, h τ] using hProdHasSum τ) n
  obtain ⟨i, hi, hΦ⟩ := Finset.prod_eq_zero_iff.mp hProdZero
  refine ⟨i, hi, funext fun τ ↦ ?_⟩
  have hc : ∀ n, algebraMap A ℂ (c i n) = 0 := fun n ↦ by
    simpa [hPhiDef] using congrArg (PowerSeries.coeff n) hΦ
  have hsum : HasSum (fun n ↦ algebraMap A ℂ (c i n) * qParam N τ ^ n) 0 := by simp [hc]
  have hUnique := (hF i hi τ).unique hsum
  simpa [qParam_ne_zero] using hUnique

end ModularForm
