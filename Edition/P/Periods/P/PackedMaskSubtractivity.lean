/- Reading edition
Proves that packed mask matching respects subtraction, using a theta span embedding,
existence of images and compatibility to compare conjugated sections.
-/

import P.Periods.Q.QuadricSectionConjugacy

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem PackedMaskSubtractive

theorem packed_mask_subtractive : ThetaSpanEmbedding → ExistsPackedMaskImage → PackedMaskCompatible → PackedMaskSubtractive := by
  intro hE hS hU g k Γ X σ a a' b b' ha hb
  obtain ⟨m, ψ, f, Λ, span, emb, hper, hψ⟩ := hE g k Γ X
  obtain ⟨c', hc'⟩ := hS g k Γ X σ (a - b)
  refine ((hU g k Γ X σ).1 (a - b) c' (a - b) (a' - b') hc' (by rw [sub_self]; exact zero_mem _)).2 ?_
  have r₀ : (16 : ℕ) ≠ 0 := by norm_num
  have r₁ : Even (16 : ℕ) := ⟨8, rfl⟩
  obtain ⟨ρ, hρ, hRhoSpec⟩ := X.exists_galois_action r₀ r₁
  have mem (i : Fin m) : ψ i ∈ latticeSectionSpace X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Fin m → V (Fin g) → ℂ, ∀ i, ψ' i = (ρ σ ⟨ψ i, mem i⟩ : V (Fin g) → ℂ) := ⟨_, fun _ => rfl⟩
  have pair (i : Fin m) : IsConjugatePair X σ (16 ^ 2) (ψ i) (ψ' i) :=
    ⟨mem i, hψ' i ▸ (ρ σ ⟨ψ i, mem i⟩).2, hψ' i ▸ hρ σ ⟨ψ i, mem i⟩⟩
  have ne (x : V (Fin g)) : ∃ i, ψ i x ≠ 0 := by
    obtain ⟨κ, hKappaNe, e⟩ := hψ x
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (emb.ne_zero (remaining_condition X.Ω x))
    refine ⟨i, ?_⟩
    have := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact mul_ne_zero hKappaNe hi
  obtain ⟨i₀, h₀⟩ := ne (a + b)
  obtain ⟨i₁, h₁⟩ := ne (a - b)
  obtain ⟨K, -, hK⟩ := exists_quadric_conjugacy_scalar ha hb r₀
  have e (i j : Fin m) : σ.1 (ψ i₀ (a + b)) ^ 2 * (σ.1 (ψ i (a - b)) * σ.1 (ψ j (a - b))) =
      K * ψ' i₀ (a' + b') ^ 2 * (ψ' i (a' - b') * ψ' j (a' - b')) := by
    have := hK _ _ _ _ _ _ _ _ (pair i₀) (pair i₀) (pair i) (pair j)
    simp only [normalize_to_quadric, map_mul] at this
    linear_combination this
  have hα : σ.1 (ψ i₀ (a + b)) ^ 2 ≠ 0 := pow_ne_zero _ ((map_ne_zero σ.1).2 h₀)
  have hu : σ.1 (ψ i₁ (a - b)) ≠ 0 := (map_ne_zero σ.1).2 h₁
  have hR : K * ψ' i₀ (a' + b') ^ 2 * (ψ' i₁ (a' - b') * ψ' i₁ (a' - b')) ≠ 0 := by
    rw [← e i₁ i₁]
    exact mul_ne_zero hα (mul_ne_zero hu hu)
  have hB : K * ψ' i₀ (a' + b') ^ 2 ≠ 0 := left_ne_zero_of_mul hR
  have hPsiNe : ψ' i₁ (a' - b') ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hR)
  obtain ⟨κ, -, hκ⟩ := hc' 16 r₀ r₁
  obtain ⟨ν, hν⟩ : ∃ ν : ℂ, ∀ j, ψ' j (a' - b') = ν * ψ' j c' := by
    refine ⟨σ.1 (ψ i₀ (a + b)) ^ 2 * σ.1 (ψ i₁ (a - b)) / (K * ψ' i₀ (a' + b') ^ 2 * ψ' i₁ (a' - b')) * κ,
      fun j => ?_⟩
    have hj := hκ _ _ (pair j).form (pair j).modular (pair j).conj
    rw [mul_assoc, ← hj, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hB hPsiNe)]
    linear_combination -(e i₁ j)
  have all (G : latticeSectionSpace X.Ω X.lattice (16 ^ 2)) : (G : V (Fin g) → ℂ) (a' - b') = ν * (G : V (Fin g) → ℂ) c' := by
    have hG : ρ σ (ρ σ⁻¹ G) = G := by
      rw [show ρ σ (ρ σ⁻¹ G) = (ρ σ * ρ σ⁻¹) G from rfl, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have m' : ((ρ σ⁻¹ G : latticeSectionSpace X.Ω X.lattice (16 ^ 2)) : V (Fin g) → ℂ) ∈ Submodule.span ℂ (Set.range ψ) :=
      by rw [span]; exact (ρ σ⁻¹ G).2
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m'
    have hs : ρ σ⁻¹ G = ∑ i, d i • (⟨ψ i, mem i⟩ : latticeSectionSpace X.Ω X.lattice (16 ^ 2)) :=
      Subtype.ext (by rw [← hd, Submodule.coe_sum]; rfl)
    rw [← hG, hs, map_sum]
    simp only [hRhoSpec, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hψ',
      hν, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨κ₁, hKappaOneNe, e₁⟩ := hψ (a' - b')
  obtain ⟨κ₂, -, e₂⟩ := hψ c'
  have hf : f (remaining_condition X.Ω (a' - b')) = (ν * κ₂ / κ₁) • f (remaining_condition X.Ω c') := by
    funext i
    have x₁ := congrFun e₁ i
    have x₂ := congrFun e₂ i
    have x₃ := all ⟨ψ i, mem i⟩
    simp only [Pi.smul_apply, smul_eq_mul] at x₁ x₂ x₃ ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hKappaOneNe]
    linear_combination -x₁ + ν * x₂ + x₃
  have := (emb.fibre _ _).1 ⟨_, hf⟩
  rw [sub_eq_add_neg (remaining_condition X.Ω (a' - b')), ← periodMap_neg, ← periodMap_add, ← sub_eq_add_neg] at this
  exact (hper _).1 this

end PeriodLatticeRealization.ConcreteEstimates
