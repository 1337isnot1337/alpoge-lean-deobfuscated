/- Reading edition
Studies trace coefficients of products of a section with monomials in frame generators,
proving linearity, vanishing beyond degree n·D, a power expansion formula, and linear
independence of the resulting coefficient matrix columns.
-/

module
public import P.Arithmetic.F.FrameSystemsAndLocalNorms

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type} {η : Frame F K}
  {k m n D : ℕ} {g : Fin m → K}

namespace Frame

omit [NumberField F] in
theorem monomialCoeff_sum_smul (hg : ∀ a, η.IsIntegralOverParameter (η.triv k (g a))) {ι : Type*} [Fintype ι] {u : ι → K}
    (hu : ∀ b, η.IsIntegralOverParameter (η.triv k (u b))) (x : ι → F) (γ : Fin m → ℕ) (i : ℕ) :
    η.trivializedProductTraceCoeff k g γ i (∑ b, x b • u b) = ∑ b, x b * η.trivializedProductTraceCoeff k g γ i (u b) := by
  have hP : η.IsIntegralOverParameter (∏ a, η.triv k (g a) ^ γ a) := IsIntegral.prod _ fun a _ => IsIntegral.pow (hg a) _
  simp only [trivializedProductTraceCoeff, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  rw [tracePoly_sum _ _ fun b _ => IsIntegral.mul (hu b) hP, finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]

omit [NumberField F] in
theorem monomialCoeff_eq_zero_of_gt (hg : ∀ a, η.HasPoleBound2 D (η.triv k (g a))) {s : K}
    (hs : η.HasPoleBound2 D (η.triv k s)) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) {i : ℕ} (hi : n * D < i) :
    η.trivializedProductTraceCoeff k g γ i s = 0 := by
  have hb := (hs.mul (degree_bound_prod_pow hg γ)).tracePoly_natDegree_le
  refine coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_le_of_lt ?_ hi))
  calc D + (∑ a, γ a) * D = (∑ a, γ a + 1) * D := by ring
    _ ≤ n * D := by gcongr; exact hγ

omit [NumberField F] in
theorem tracePoly_coeff_pow_sum_expand (hg : ∀ a, η.IsIntegralOverParameter (η.triv k (g a))) {s : K}
    (hs : η.IsIntegralOverParameter (η.triv k s)) (x : Fin m → F) (j i : ℕ) :
    ∃ γ : (Fin j → Fin m) → Fin m → ℕ, (∀ τ, ∑ a, γ τ a = j) ∧
      (η.tracePoly (η.triv k s * η.triv k (∑ a, x a • g a) ^ j)).coeff i =
        ∑ τ : Fin j → Fin m, (∏ r, x (τ r)) * η.trivializedProductTraceCoeff k g (γ τ) i s := by
  refine ⟨fun τ a => (Finset.univ.filter fun r => τ r = a).card, fun τ => ?_, ?_⟩
  · rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · simp only [map_sum, map_smul]
    rw [tracePoly_mul_sum_pow x hg hs j, finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul, trivializedProductTraceCoeff]

theorem eq_zero_of_monomialCoeffs_vanish (hn : η.degree3 ≤ n) (hg : ∀ a, η.HasPoleBound2 D (η.triv k (g a))) {s : K}
    (hs : s ∈ Submodule.span F (Set.range g))
    (h : ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D, η.trivializedProductTraceCoeff k g γ i s = 0) : s = 0 := by
  have hb : η.HasPoleBound2 D (η.triv k s) := degree_bound_triv_of_mem_span hg hs
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hs
  refine η.triv_injective k ((IsIntegralOverParameter.eq_zero_of_power_tracePoly_eq_zero hb.1 fun j hj => ?_).trans (map_zero _).symm)
  ext i
  obtain ⟨γ, hγ, he⟩ := tracePoly_coeff_pow_sum_expand (fun a => (hg a).1) hb.1 x j i
  rw [hx] at he
  rw [pow_succ', he, coeff_zero]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hτ : ∑ a, γ τ a < n := by rw [hγ τ]; exact hj.trans_le hn
  rcases le_or_gt i (n * D) with hi | hi
  · rw [h _ hτ i hi, mul_zero]
  · rw [monomialCoeff_eq_zero_of_gt hg hb hτ hi, mul_zero]

def MonomialCoeffIndex (m n D : ℕ) : Type := {p : (Fin m → ℕ) × ℕ // ∑ a, p.1 a < n ∧ p.2 ≤ n * D}

instance : Finite (MonomialCoeffIndex m n D) := by
  refine Finite.of_injective (β := (Fin m → Fin n) × Fin (n * D + 1))
    (fun p => (fun a => ⟨p.1.1 a, lt_of_le_of_lt
      (Finset.single_le_sum (fun b _ => Nat.zero_le (p.1.1 b)) (Finset.mem_univ a)) p.2.1⟩,
      ⟨p.1.2, Nat.lt_succ_of_le p.2.2⟩)) ?_
  intro p q hpq
  simp only [Prod.mk.injEq, funext_iff, Fin.mk.injEq] at hpq
  exact Subtype.ext (Prod.ext (funext hpq.1) hpq.2)

theorem linearIndependent_monomialCoeff_cols (hn : η.degree3 ≤ n) (hg : ∀ a, η.HasPoleBound2 D (η.triv k (g a)))
    {f : Fin m → K} (hf : LinearIndependent F f) (hfg : ∀ b, f b ∈ Submodule.span F (Set.range g)) :
    LinearIndependent F
      (Matrix.of fun (p : MonomialCoeffIndex m n D) b => η.trivializedProductTraceCoeff k g p.1.1 p.1.2 (f b)).col := by
  have hu : ∀ b, η.IsIntegralOverParameter (η.triv k (f b)) := fun b => (degree_bound_triv_of_mem_span hg (hfg b)).1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine Fintype.linearIndependent_iff.1 hf c (eq_zero_of_monomialCoeffs_vanish hn hg
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hfg b)) fun γ hγ i hi => ?_)
  have h := congr_arg (LinearMap.proj (R := F) (φ := fun _ : MonomialCoeffIndex m n D => F) ⟨(γ, i), hγ, hi⟩) hc
  rw [map_sum, map_zero] at h
  rw [monomialCoeff_sum_smul (fun a => (hg a).1) hu]
  exact h

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
