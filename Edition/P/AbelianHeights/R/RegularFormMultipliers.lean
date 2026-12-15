/- Reading edition
Shows forms regular on a multiplicative set are closed under zero, addition, and scaling,
assembles the multipliers into a submodule over the integers, and uses it in a multiplier
bound.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open Neron2 Semistable2 NumberField
open scoped nonZeroDivisors

namespace RegularForms

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem regularOn_zero (O : Set K) : RegularOn2 L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem regularOn_add {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn2 L O ω₁)
    (h₂ : RegularOn2 L O ω₂) : RegularOn2 L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem regularOn_smul {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn2 L O ω) : RegularOn2 L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

variable [NumberField L]

def multiplierSubmodule (ω : ⋀[K]^g Ω[K⁄L]) : Submodule (𝓞 L) L where
  carrier := smoothMultipliers2 L (𝓞 L) ω
  zero_mem' := fun O _ _ => by
    rw [map_zero, zero_smul]
    exact regularOn_zero _
  add_mem' := fun {c₁ c₂} h₁ h₂ O hO hR => by
    rw [map_add, add_smul]
    exact regularOn_add (h₁ O hO hR) (h₂ O hO hR)
  smul_mem' := fun r {c} h O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact regularOn_smul (fun x hx y hy => O.mul_mem hx hy) (hR r) (h O hO hR)

end RegularForms

open RegularForms in
public theorem regular_form_multiplier_bound : CountingPrerequisites → HeightBoundTransfer2 := by
  intro k L K F _ _ _ _ _ _ a ψ hClosed g m n H H' hn hcov hloc hstab hH
  have hNNeZero : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set N := (multiplierSubmodule (L := L) (K := K) (m.formIn2 L K)).map (LinearMap.mulLeft (𝓞 L) (n : L))
  have hMemN : ∀ y, y ∈ N ↔ ∃ c ∈ smoothMultipliers2 L (𝓞 L) (m.formIn2 L K), (n : L) * c = y := fun y =>
    Submodule.mem_map
  obtain ⟨c₀, hc₀, hC0Ne⟩ := k.model_comparison_consequence L K F a ψ hClosed g m hcov
  have hNNeBot : N ≠ ⊥ := fun h => by
    have : (n : L) * c₀ ∈ N := (hMemN _).mpr ⟨c₀, hc₀, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact mul_ne_zero hNNeZero hC0Ne this
  have hbounds : IsIntegralTripleFormOn a (N : Set L) (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rintro _ hy s
    obtain ⟨c, hc, rfl⟩ := (hMemN _).mp hy
    simpa [map_mul, map_natCast] using hloc c hc s
  obtain ⟨I, hI0, hIN, hIBound⟩ := k.normalized_model_counting_input L K F a ψ hClosed g m N H hNNeBot hbounds hstab
  have hnorm : FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 L)⁰ (n : L)⁻¹ * I) =
      ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by
    rw [map_mul, FractionalIdeal.absNorm_span_singleton,
      show (n : L)⁻¹ = algebraMap ℚ L (n : ℚ)⁻¹ by simp, Algebra.norm_algebraMap, abs_of_nonneg (by positivity),
      inv_pow]
  have hNormPos : 0 < FractionalIdeal.absNorm I :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0))
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨FractionalIdeal.spanSingleton _ (n : L)⁻¹ * I, ?_, ?_, ?_⟩
  · intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    have : (0 : ℚ) < ((n : ℚ) ^ Module.finrank ℚ L)⁻¹ * FractionalIdeal.absNorm I := by positivity
    linarith
  · ext y
    rw [SetLike.mem_coe, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, rfl⟩ := (hMemN z).mp (hIN ▸ hz : z ∈ (N : Set L))
      rwa [inv_mul_cancel_left₀ hNNeZero]
    · intro hy
      refine ⟨(n : L) * y, ?_, (inv_mul_cancel_left₀ hNNeZero y).symm⟩
      rw [← SetLike.mem_coe, hIN]
      exact (hMemN _).mpr ⟨y, hy, rfl⟩
  · have hd : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
    rw [hnorm, Rat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast hNormPos.ne'), Rat.cast_inv, Rat.cast_pow,
      Real.log_inv, Real.log_pow, Rat.cast_natCast, add_div, neg_div, mul_div_cancel_left₀ _ hd.ne'] at *
    linarith

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
