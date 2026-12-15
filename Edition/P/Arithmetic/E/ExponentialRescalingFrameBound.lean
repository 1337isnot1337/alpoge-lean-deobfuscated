/- Reading edition
Shows that vectors of norm at most one in the span of an orthonormal frame have
coefficients of valuation at most one, extends this to tensor sums, and derives the
rescaling frame bound.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

namespace NormalizedTensorExpansion
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem exists_bounded_coeffs_of_norm_le_one {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {g : Fin r → V} (hg : IsOrthonormal2 b ν g)
    {v : V} (hWitness : v ∈ Submodule.span k (Set.range g)) (h1 : ν v ≤ 1) :
    ∃ a : Fin r → k, (∀ i, b (a i) ≤ 1) ∧ v = ∑ i, a i • g i := by
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of (e := g) v hWitness
  exact ⟨a, fun i => (valuation_coeff_le_norm_sum2 hg a i).trans h1, rfl⟩

theorem span_le_span_smul_of_ne_zero {r : ℕ} {f : Fin r → V} {c : Fin r → k} (hc : ∀ i, c i ≠ 0) :
    Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range fun i => c i • f i) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have : f i = (c i)⁻¹ • (c i • f i) := by rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem coeff_ne_zero_of_isOrthonormal_smul {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {f : Fin r → V} {c : Fin r → k}
    (h : IsOrthonormal2 b ν fun i => c i • f i) (i : Fin r) : c i ≠ 0 := by
  intro h0
  have h1 := norm_frame_eq_one h i
  simp only [h0, zero_smul] at h1
  rw [norm_zero_of_isOrthonormal h] at h1
  exact zero_ne_one h1

theorem exists_bounded_tensor_coeffs_of_mem_sums {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {W : Submodule k V}
    {W' : Submodule k V'} {r r' : ℕ} {g : Fin r → V} {g' : Fin r' → V'} (hg : IsOrthonormal2 b ν g) (hg' : IsOrthonormal2 b ν' g')
    (hW : W ≤ Submodule.span k (Set.range g)) (hW' : W' ≤ Submodule.span k (Set.range g'))
    {s : V ⊗[k] V'} (hs : s ∈ tensorClosure k (unitBall ν W) (unitBall ν' W')) :
    ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧ s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l') := by
  refine sums_induction_on (p := fun s => ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧
    s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l')) ?_ ?_ ?_ ?_ hs
  · intro u hu q hq
    obtain ⟨a, ha, rfl⟩ := exists_bounded_coeffs_of_norm_le_one hg (hW hu.1) hu.2
    obtain ⟨a', ha', rfl⟩ := exists_bounded_coeffs_of_norm_le_one hg' (hW' hq.1) hq.2
    refine ⟨fun l l' => a l * a' l', fun l l' => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha l) (ha' l')
    · rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
  · exact ⟨0, fun _ _ => by simp, by simp⟩
  · rintro s t ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩
    refine ⟨β + β', fun l l' => (Valuation.map_add b _ _).trans (max_le (hβ l l') (hβ' l l')), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro s ⟨β, hβ, rfl⟩
    refine ⟨-β, fun l l' => by simpa using hβ l l', ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

end NormalizedTensorExpansion

theorem exponential_rescaling_frame_bound_holds : ExponentialFrameStep := by
  intro hA k V V' _ _ _ _ _ b ν μ ν' μ' W W' hν hμ hν' hμ' hle hle' s hs hs0
  obtain ⟨r, f, c, hFSpan, hfμ, hgν, -⟩ := (hA.norm k V V' b).common μ ν W hμ hν
  obtain ⟨r', f', c', hFPrimeSpan, hMuBasis, hNuBasis, -⟩ := (hA.norm k V' V b).common μ' ν' W' hμ' hν'
  have hc := NormalizedTensorExpansion.coeff_ne_zero_of_isOrthonormal_smul hgν
  have hc' := NormalizedTensorExpansion.coeff_ne_zero_of_isOrthonormal_smul hNuBasis
  have hFMem : ∀ l, f l ∈ W := fun l => hFSpan ▸ Submodule.subset_span ⟨l, rfl⟩
  have hFPrimeMem : ∀ l, f' l ∈ W' := fun l => hFPrimeSpan ▸ Submodule.subset_span ⟨l, rfl⟩
  have hcb : ∀ l, b (c l) ≤ 1 := fun l => by
    calc b (c l) = μ (c l • f l) := (norm_smul_frame_eq hfμ _ _).symm
      _ ≤ ν (c l • f l) := hle _ (W.smul_mem _ (hFMem l))
      _ = 1 := norm_frame_eq_one hgν l
  have hBCLe : ∀ l, b (c' l) ≤ 1 := fun l => by
    calc b (c' l) = μ' (c' l • f' l) := (norm_smul_frame_eq hMuBasis _ _).symm
      _ ≤ ν' (c' l • f' l) := hle' _ (W'.smul_mem _ (hFPrimeMem l))
      _ = 1 := norm_frame_eq_one hNuBasis l
  have hW : W ≤ Submodule.span k (Set.range fun i => c i • f i) := by
    rw [← hFSpan]; exact NormalizedTensorExpansion.span_le_span_smul_of_ne_zero hc
  have hW' : W' ≤ Submodule.span k (Set.range fun i => c' i • f' i) := by
    rw [← hFPrimeSpan]; exact NormalizedTensorExpansion.span_le_span_smul_of_ne_zero hc'
  obtain ⟨β, hβ, hBeta⟩ := NormalizedTensorExpansion.exists_bounded_tensor_coeffs_of_mem_sums hgν hNuBasis hW hW' hs
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → Fin r' → k, ∀ l l', δ l l' = β l l' * (c l * c' l') := ⟨_, fun _ _ => rfl⟩
  have hsδ : s = ∑ l, ∑ l', δ l l' • (f l ⊗ₜ[k] f' l') := by
    rw [hBeta]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [hδ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1
    ring
  have hExistsNonzero : ∃ l l', δ l l' ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [hsδ]
    simp [h]
  obtain ⟨l1, hLSpec, hLNe⟩ := hExistsNonzero
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun p : Fin r × Fin r' => b (δ p.1 p.2))
    ⟨(l1, hLSpec), Finset.mem_univ _⟩
  have hc0 : δ p0.1 p0.2 ≠ 0 := by
    intro h0
    have := hp0 (l1, hLSpec) (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hLNe ((Valuation.zero_iff b).1 (le_antisymm this zero_le))
  have hMaxNeZero : b (δ p0.1 p0.2) ≠ 0 := (Valuation.ne_zero_iff b).2 hc0
  have hνf : ∀ l, ν (f l) = b (c l)⁻¹ := fun l => by
    have := norm_smul_frame_eq hgν (c l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc l), one_smul] at this
    exact this
  have hNuBasisVal : ∀ l, ν' (f' l) = b (c' l)⁻¹ := fun l => by
    have := norm_smul_frame_eq hNuBasis (c' l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc' l), one_smul] at this
    exact this
  refine ⟨r, r', f, f', fun l l' => δ l l' / δ p0.1 p0.2, δ p0.1 p0.2, hFMem, hFPrimeMem, hfμ, hMuBasis, hc0, ?_, ?_,
    ⟨p0.1, p0.2, ?_⟩, ?_⟩
  · rw [hsδ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  · intro l l'
    dsimp only
    rw [map_div₀]
    exact div_le_one_of_le₀ (hp0 (l, l') (Finset.mem_univ _)) zero_le
  · dsimp only
    rw [div_self hc0, map_one]
  · intro l l' h1
    dsimp only at h1
    rw [map_div₀, div_eq_one_iff_eq hMaxNeZero] at h1
    have hbl : b (c l) ≠ 0 := (Valuation.ne_zero_iff b).2 (hc l)
    have hCNeZero : b (c' l') ≠ 0 := (Valuation.ne_zero_iff b).2 (hc' l')
    constructor
    · rw [← h1, hνf, hδ, map_mul, map_mul, map_inv₀, mul_comm (b (c l)), ← mul_assoc, mul_inv_cancel_right₀ hbl]
      exact mul_le_one' (hβ l l') (hBCLe l')
    · rw [← h1, hNuBasisVal, hδ, map_mul, map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel_right₀ hCNeZero]
      exact mul_le_one' (hβ l l') (hcb l)

end ArithmeticCore.ValuedFunctionFields.riemannRoch
