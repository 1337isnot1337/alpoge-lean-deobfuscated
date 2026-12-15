/- Reading edition
Shows that Frobenius powers act by prime powers after reduction and that automorphisms
with equal reduction kernels differ by a Frobenius power.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.ZeroEstimates.R.ResidueRepresentativesAndFrobenius

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_pow_abs_norm_eq (p : Place2 L) (a : 𝓞 L) :
    p.1.ι a ^ Ideal.absNorm p.1.kernelIdeal2 = p.1.ι a := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  obtain ⟨hN, -, -⟩ := ZeroEstimates.Field.Quantitative2.LowerBound.absNorm_eq_pow_and_degree_bounds p
  haveI hmax : (RingHom.ker p.1.ι).IsMaximal := (ker_isMaximal_and_liesOver_prime (L := L) (p.1.P : ℕ) p.1.ι).1
  letI : Field (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.Quotient.field _
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Ideal.absNorm p.1.kernelIdeal2 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have hAbsNormNeZero : Ideal.absNorm p.1.kernelIdeal2 ≠ 0 := by
    rw [hN]
    exact pow_ne_zero _ p.1.P.2.ne_zero
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Nat.finite_of_card_ne_zero (hcard ▸ hAbsNormNeZero)
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  have h1 := FiniteField.pow_card (Ideal.Quotient.mk (RingHom.ker p.1.ι) a)
  rw [← Nat.card_eq_fintype_card, hcard] at h1
  have h2 := congrArg (RingHom.kerLift p.1.ι) h1
  rwa [map_pow, RingHom.kerLift_mk] at h2

theorem reduction_frobenius_pow (E : ZeroDensityData2 L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.Frame2 ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, E.frob, ih, ← pow_mul, ← pow_succ]

theorem eq_one_of_preserves_reduction (E : ZeroDensityData2 L) (ρ : L ≃ₐ[ℚ] L) (h : ∀ a : 𝓞 L, E.p.1.ι (ρ • a) = E.p.1.ι a) :
    ρ = 1 := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  obtain ⟨σ₀, -, huniq⟩ := existsUnique_frobenius_galois (L := L) (E.p.1.P : ℕ) E.p.2 E.p.1.ι
  have h1 : ∀ x : 𝓞 L, E.p.1.ι ((ρ * E.Frame2) • x) = E.p.1.ι x ^ (E.p.1.P : ℕ) := fun x => by
    rw [mul_smul, h, E.frob]
  have h2 : ρ * E.Frame2 = 1 * E.Frame2 :=
    ((huniq _ h1).trans (huniq _ E.frob).symm).trans (one_mul _).symm
  exact mul_right_cancel h2

theorem frobenius_pow_eq_one_and_degree_le (E : ZeroDensityData2 L) (f : ℕ) (hf : Ideal.absNorm E.p.1.kernelIdeal2 = E.P ^ f) :
    E.Frame2 ^ f = 1 ∧ f ≤ Fintype.card E.w.D := by
  obtain ⟨hN, -, hle⟩ := ZeroEstimates.Field.Quantitative2.LowerBound.absNorm_eq_pow_and_degree_bounds E.p
  have hfd : residueDegree2 L E.p.1.P E.p.1.kernelIdeal2 = f :=
    Nat.pow_right_injective E.p.1.P.2.two_le (hN.symm.trans hf)
  refine ⟨E.eq_one_of_preserves_reduction _ fun a => ?_, ?_⟩
  · rw [reduction_frobenius_pow]
    have h := reduction_pow_abs_norm_eq E.p a
    rwa [hf] at h
  · rw [← Module.finrank_eq_card_basis E.w.b, ← hfd]
    exact hle

theorem exists_frobenius_pow_of_ker_eq (E : ZeroDensityData2 L) (τ τ' : L ≃ₐ[ℚ] L)
    (h : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))) :
    ∃ c : ℕ, τ' = E.Frame2 ^ c * τ := by
  haveI : Fact (E.p.1.P : ℕ).Prime := ⟨E.p.1.P.2⟩
  have hm := (Set.ext_iff.mp (setOf_ker_eq_range_iterateFrobenius (L := L) (E.p.1.P : ℕ)
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)))
    (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).mp h.symm
  obtain ⟨i, hi⟩ := hm
  have hIotaSmulEq : ∀ a : 𝓞 L, E.p.1.ι (τ' • a) = E.p.1.ι ((E.Frame2 ^ (i : ℕ) * τ) • a) := fun a => by
    have hx := RingHom.congr_fun hi a
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, iterateFrobenius_def] at hx
    rw [mul_smul, reduction_frobenius_pow, ← hx]
  refine ⟨i, ?_⟩
  have hρ := E.eq_one_of_preserves_reduction (τ' * (E.Frame2 ^ (i : ℕ) * τ)⁻¹) fun b => by
    rw [mul_smul, hIotaSmulEq, smul_inv_smul]
  exact mul_inv_eq_one.mp hρ

end ZetaTheory.ZeroDensityData2

end
