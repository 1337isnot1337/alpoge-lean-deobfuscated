/- Reading edition
Uses a constant product identity and cyclotomic integral expansions to obtain integral
expansions for scaled Weierstrass difference ratios and their reciprocals under orbit
hypotheses.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.A.ArithmeticOfConstantRatioProducts

@[expose] public section

namespace ArithmeticResults.Modular2

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem series_expansion_congr {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hfg : ∀ τ, f τ = g τ) (h : hasShiftedQExpansion p A f φ) : hasShiftedQExpansion p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem series_expansion_one (p : ℕ) : hasShiftedQExpansion p 0 (fun _ => 1) 1 := fun τ => by
  convert hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) *
    Function.Periodic.qParam p τ ^ n) 0 (fun n hn => by simp [PowerSeries.coeff_one, hn]) using 1
  simp

private theorem series_expansion_finset_prod {p : ℕ} (hp : 0 < p) {ι : Type*} (t : Finset ι) (A : ι → ℕ)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, hasShiftedQExpansion p (A i) (f i) (φ i)) :
    hasShiftedQExpansion p (∑ i ∈ t, A i) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using series_expansion_one p
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine series_expansion_congr (fun τ => ?_) ((h a (Finset.mem_insert_self _ _)).mul hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp [Finset.prod_insert ha]

private theorem mem_series_map_range_iff {R : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ R := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    simp [PowerSeries.coeff_map]
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

private theorem constant_mem_series_map_range {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    PowerSeries.C c ∈ (PowerSeries.map R.subtype).range := by
  refine mem_series_map_range_iff.2 fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

private theorem variable_mem_series_map_range {R : Subring ℂ} :
    (PowerSeries.X : PowerSeries ℂ) ∈ (PowerSeries.map R.subtype).range :=
  ⟨PowerSeries.X, PowerSeries.map_X _⟩

private theorem ratio_unit_expansions_of_const_prod (p E : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p)
    (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k M : ℕ) (c y : ℂ) (hs : (a, b) ∈ s)
    (hk : 0 < k) (hc : c ≠ 0) (hyR : y ∈ cyclotomicIntegers p) (hScaleRelation3 : c * y = (p : ℂ) ^ M)
    (hMapMul6 : ∀ τ, (∏ x ∈ s, (p : ℂ) ^ E * wpDifferenceRatio p x.1 x.2 τ) ^ k = c)
    (hExpansion42 : ∀ x ∈ s, ∃ β : PowerSeries ℂ, (∀ n, PowerSeries.coeff n β ∈ cyclotomicIntegers p) ∧
      hasShiftedQExpansion p (2 * p) (fun τ => (p : ℂ) ^ E * wpDifferenceRatio p x.1 x.2 τ) β) :
    ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ cyclotomicIntegers p ∧ β' n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion p A (fun τ => p ^ m * wpDifferenceRatio p a b τ) β ∧
      HasShiftedQExpansion p A (fun τ => p ^ m / wpDifferenceRatio p a b τ) β' := by
  classical
  have hp : 0 < p := (level_bounds_of_one_lt p).pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set R := cyclotomicIntegers p
  set S := (PowerSeries.map R.subtype).range
  set V : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x τ => (p : ℂ) ^ E * wpDifferenceRatio p x.1 x.2 τ with hV
  have hExistsSeries : ∀ x, ∃ β : PowerSeries ℂ, x ∈ s → β ∈ S ∧ hasShiftedQExpansion p (2 * p) (V x) β := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨β, hCoeffMem72, hβ⟩ := hExpansion42 x hx
      exact ⟨β, fun _ => ⟨mem_series_map_range_iff.2 hCoeffMem72, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using hExistsSeries
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ : hasShiftedQExpansion p (2 * p) (fun τ => (p : ℂ) ^ (M + E) * wpDifferenceRatio p a b τ)
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b)) :=
    series_expansion_congr (fun τ => by simp only [hV]; ring) (((hβ _ hs).2).const_mul2 ((p : ℂ) ^ M))
  set A₂ := j * (2 * p) + ∑ x ∈ s.erase (a, b), (j + 1) * (2 * p)
  set φ₂ := PowerSeries.C ((p : ℂ) ^ (2 * E) * y) *
    (β (a, b) ^ j * ∏ x ∈ s.erase (a, b), β x ^ (j + 1))
  have hP : hasShiftedQExpansion p (∑ x ∈ s.erase (a, b), (j + 1) * (2 * p))
      (fun τ => ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1)) (∏ x ∈ s.erase (a, b), β x ^ (j + 1)) :=
    series_expansion_finset_prod hp _ (fun _ => (j + 1) * (2 * p)) (fun x τ => V x τ ^ (j + 1)) _
      fun x hx => (hβ x (Finset.mem_of_mem_erase hx)).2.pow hp (j + 1)
  have h₂' : hasShiftedQExpansion p A₂ (fun τ => (p : ℂ) ^ (2 * E) * y *
      (V (a, b) τ ^ j * ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1))) φ₂ :=
    (((hβ _ hs).2.pow hp j).mul hp hP).const_mul2 _
  have h₂ : hasShiftedQExpansion p A₂ (fun τ => (p : ℂ) ^ (M + E) / wpDifferenceRatio p a b τ) φ₂ := by
    refine series_expansion_congr (fun τ => ?_) h₂'
    have hτ := hMapMul6 τ
    rw [← Finset.mul_prod_erase s _ hs] at hτ
    have hProdNe : V (a, b) τ * ∏ x ∈ s.erase (a, b), V x τ ≠ 0 := by
      intro h0
      apply hc
      rw [← hτ]
      simp only [hV] at h0 ⊢
      rw [h0, zero_pow (Nat.succ_ne_zero j)]
    have hU : wpDifferenceRatio p a b τ ≠ 0 := by
      intro h0
      apply hProdNe
      simp [hV, h0]
    rw [eq_div_iff hU, Finset.prod_pow]
    apply mul_right_cancel₀ (pow_ne_zero E hp0)
    simp only [hV] at hτ ⊢
    linear_combination ((p : ℂ) ^ (2 * E) * y) * hτ + (p : ℂ) ^ (2 * E) * hScaleRelation3
  refine ⟨M + E, 2 * p + A₂, fun n => PowerSeries.coeff n (PowerSeries.X ^ A₂ *
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b))),
    fun n => PowerSeries.coeff n (PowerSeries.X ^ (2 * p) * φ₂), fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine mem_series_map_range_iff.1 (S.mul_mem (S.pow_mem variable_mem_series_map_range _)
      (S.mul_mem (constant_mem_series_map_range (R.pow_mem (natCast_mem R p) M)) (hβ _ hs).1)) n
  · refine mem_series_map_range_iff.1 (S.mul_mem (S.pow_mem variable_mem_series_map_range _)
      (S.mul_mem (constant_mem_series_map_range (R.mul_mem (R.pow_mem (natCast_mem R p) _) hyR))
        (S.mul_mem (S.pow_mem (hβ _ hs).1 j)
          (S.prod_mem fun x hx => S.pow_mem (hβ x (Finset.mem_of_mem_erase hx)).1 _)))) n
  · have h := h₁.X_pow_mul2 A₂
    exact ⟨h.mdifferentiable2 hp, h⟩
  · have h := h₂.X_pow_mul2 (2 * p)
    rw [add_comm] at h
    exact ⟨h.mdifferentiable2 hp, h⟩

theorem wp_difference_units_of_orbits (hS : orbitPolynomialIntegral) (hIndexJ : jSurjectiveOrbits) : wpDifferenceUnits := by
  intro p _ a b ha hb hab hab'
  refine ⟨torsion_wp_ne_of_ne_and_ne_neg p a b ha hb hab hab', ?_⟩
  obtain ⟨s, k, M, c, y, hs, hk, hsx, hc, hyR, hScaleRelation3, hMapMul6⟩ :=
    exists_wp_ratio_prod_pow_dvd_level_pow hS hIndexJ p a b ha hb hab hab'
  refine ratio_unit_expansions_of_const_prod p _ a b s k M c y hs hk hc hyR hScaleRelation3 hMapMul6 fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsx x hx
  obtain ⟨β, r, m, y', hCoeffMem72, hβ, -⟩ := scaled_wp_ratio_integral_expansion p x.1 x.2 h1 h2 h3 h4
  exact ⟨β, hCoeffMem72, hβ⟩

end ArithmeticResults.Modular2
