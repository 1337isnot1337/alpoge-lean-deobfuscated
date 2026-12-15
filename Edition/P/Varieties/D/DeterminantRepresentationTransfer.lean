/- Reading edition
Uses the core axioms together with a transfer hypothesis to relate determinant-type
representations of nonvanishing functions on two homeomorphic manifolds, cautiously stated
via undefined compatibility predicates.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ProjectiveVarieties2.OperatorModel
theorem determinant_rep_transfer : ChartAnalysisLaws → powerFunctionLocalFacts → twistedCompatibilityTransfers := by
  intro _ pl n a Z₀ Z Γ₀ Γ Φ p₀ p
  have two : ∀ Γ₀' Γ', IsCoverDatum a Z₀ Γ₀' → IsCoverDatum a Z Γ' → twistedFunctionsCompatible a Γ₀' Γ' Φ → twistedFunctionsCompatible a Γ₀ Γ Φ := by
    rintro Γ₀' Γ' q₀ q ⟨ρ, h⟩
    have lc : IsLocallyConstant fun x => (Γ (Φ x) / Γ' (Φ x) * (Γ₀' x / Γ₀ x)) ^ (a⁻¹ : ℂ) :=
      (IsLocallyConstant.comp₂ (((pl n a Z Γ' q).2 Γ p).comp_continuous Φ.continuous) ((pl n a Z₀ Γ₀ p₀).2 Γ₀' q₀) fun u v => (u * v) ^ (a⁻¹ : ℂ) :)
    refine ⟨fun x => (Γ (Φ x) / Γ' (Φ x) * (Γ₀' x / Γ₀ x)) ^ (a⁻¹ : ℂ) * ρ x, fun x => ?_⟩
    obtain ⟨e, c₀, c, h₀, h₁, m₀, m, hContAt⟩ := h x
    refine ⟨?_, c₀, c, h₀, h₁, m₀, m, (lc.continuous.continuousAt.mul hContAt).congr (.of_forall fun y => ?_)⟩
    · have z := (p₀.2 x).1
      have z' := (q.2 (Φ x)).1
      rw [mul_pow, Complex.cpow_nat_inv_pow _ p.1.ne']
      calc _ = Γ (Φ x) / Γ' (Φ x) * (ρ x ^ a * Γ₀' x) := by field_simp
        _ = _ := by rw [e, div_mul_cancel₀ _ z']
    · simp only [Pi.mul_apply]
      ring
  refine ⟨fun b => ?_, two⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Z₀.M → ℂ, ∀ x, δ x = (toMatrix5 (toP (pullbackChart Φ (chartAt (E n) (Φ x))) (pullbackChart Φ (chartAt (E n) (Φ x)) x))).det := ⟨_, fun _ => rfl⟩
  have ms : ∀ (c : ComplexChart n Z.M) x, x ∈ (pullbackChart Φ c).source ↔ Φ x ∈ c.source := fun c x => by simp [pullbackChart]
  have nz : ∀ (c : ComplexChart n Z₀.M) x, IsHolomorphicChart c → x ∈ c.source → (toMatrix5 (toP c (c x))).det ≠ 0 := fun c x h m z =>
    ((pl n a Z₀ Γ₀ p₀).1 c x h m).2.1 (by rw [valid4, z, zero_pow p.1.ne', zero_mul])
  have δ0 : ∀ x, δ x ≠ 0 := fun x => (hδ x).trans_ne (nz _ x (b _) ((ms _ x).2 (mem_chart_source _ _)))
  have key : ∀ (c : ComplexChart n Z.M) x, IsHolomorphicChart (pullbackChart Φ c) → x ∈ (pullbackChart Φ c).source → (toMatrix5 (toP (pullbackChart Φ c) (pullbackChart Φ c x))).det = δ x * (toMatrix5 (toP c (c (Φ x)))).det := fun c x h m => by
    have e : (pullbackChart Φ (chartAt (E n) (Φ x)) ∘ (pullbackChart Φ c).symm : E n → E n) = chartAt (E n) (Φ x) ∘ c.symm := funext fun y => by simp [pullbackChart]
    have e' : translateWitt (pullbackChart Φ c) (pullbackChart Φ (chartAt (E n) (Φ x))) (pullbackChart Φ c x) = toP c (c (Φ x)) := by
      rw [toP, c.left_inv ((ms c x).1 m), translateWitt, translateWitt, e]
      rfl
    rw [(((pl n a Z₀ Γ₀ p₀).1 _ x h m).2.2.1 _ (b (Φ x)) ((ms _ x).2 (mem_chart_source _ _))).1, ← hδ, e']
  refine two (fun x => Γ (Φ x) / δ x ^ a) Γ ⟨p.1, fun x => ⟨div_ne_zero (p.2 _).1 (pow_ne_zero _ (δ0 x)), _, b (Φ x), (ms _ x).2 (mem_chart_source _ _), ?_⟩⟩ p
    ⟨δ, fun x => ⟨mul_div_cancel₀ _ (pow_ne_zero _ (δ0 x)), _, _, b (Φ x), Z.holomorphic (Φ x), (ms _ x).2 (mem_chart_source _ _), mem_chart_source _ _, ?_⟩⟩
  · have h := b (Φ x)
    have ho := ((pl n a Z Γ p).1 _ (Φ x) (Z.holomorphic (Φ x)) (mem_chart_source _ _)).1
    have m := (ms _ x).2 (mem_chart_source (E n) (Φ x))
    generalize chartAt (E n) (Φ x) = c at h ho m
    have e : ∀ᶠ y in 𝓝 (pullbackChart Φ c x), valid4 a (fun x => Γ (Φ x) / δ x ^ a) (pullbackChart Φ c) y = valid4 a Γ c y :=
      mem_of_superset ((pullbackChart Φ c).open_target.mem_nhds ((pullbackChart Φ c).map_source m)) fun y w => by
        obtain ⟨x', m', rfl⟩ := (pullbackChart Φ c).surjOn w
        have z := pow_ne_zero a (δ0 x')
        show valid4 a _ (pullbackChart Φ c) (pullbackChart Φ c x') = valid4 a Γ c (c (Φ x'))
        rw [valid4, valid4, key c x' h m', (pullbackChart Φ c).left_inv m', c.left_inv ((ms c x').1 m'), mul_pow]
        field_simp
    exact (e.eventually_nhds.and ho).mono fun y w => w.2.congr_of_eventuallyEq w.1
  refine (continuousAt_const (y := (1 : ℂ))).congr (mem_of_superset ((pullbackChart Φ _).open_source.mem_nhds ((ms _ x).2 (mem_chart_source (E n) (Φ x)))) fun y w => ?_)
  exact ((div_eq_one_iff_eq (nz _ y (b _) w)).2 ((mul_comm _ _).trans (key _ y (b _) w).symm)).symm
end ProjectiveVarieties2.OperatorModel
