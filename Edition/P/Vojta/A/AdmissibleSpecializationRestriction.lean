/- Reading edition
Derives a logarithmic lower bound on the height budget and preserves admissibility when
restricting the terminal level under compatible dimension assumptions.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly

namespace AdmissibleSpecializationRestriction

private theorem size_mono {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem log_nat_nonneg_of_two_le {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

private theorem nat_cast_mul_le_mul_of_nonneg {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

private theorem polynomial_bound_mono_left {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : ArithmeticCore.SmallHeight k Q J H) : ArithmeticCore.SmallHeight k' Q J H :=
  ⟨h.1.trans hk, h.2⟩

end AdmissibleSpecializationRestriction

open AdmissibleSpecializationRestriction in
theorem admissible_specialization_restrict : AdmissibleSpecializationRestriction := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have hlog := log_nat_nonneg_of_two_le hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (nat_cast_mul_le_mul_of_nonneg (Nat.pow_le_pow_left (by omega) _) hlog).trans hm
  · exact (nat_cast_mul_le_mul_of_nonneg (Nat.pow_le_pow_right (by omega) (size_mono hL')) hlog).trans hm
  · exact fun H hNonzero hPolyBound ↦ hH H hNonzero (polynomial_bound_mono_left (size_mono hL') hPolyBound)

end ArithmeticCore.V.AtlasAssembly
