/- Reading edition
Shows that a function satisfying the theta scheme transforms under matrices congruent to
the identity modulo 32l by multiplication with a root of unity determined by a quadratic
pairing.
-/

import P.Siegel.T.ThetaRootsOfUnityAlgebraicity

set_option autoImplicit false

noncomputable section
namespace Siegel2.ValuationGaloisDescent
open Matrix Siegel2.uniformHeightOrSubspace
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : AuxVar2 g → F}

lemma theta_matrix_congruence_shift {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : AuxVar2 g → R} (S : Scheme2 (2 * l) ζ u) (C : MatrixFamily g ℤ) (a : AuxVar2 g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * toFamily2 (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, apply_add_four_mul_smul S, pairing_smul_left4]; congr 2; ring

lemma invariance_of_close_scalar (L : ℕ) (hL : Odd L) (S : Scheme2 (2 * L) ζ u) (H : arithmeticSubgroup (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : HasExactLevel L ζ) (G : Good v L u) {A : MatrixFamily g ℤ} (hA : BoundedEntries 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have hIntLNeZero : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : CongruentMod 32 A 1 generalizing A
  · have c := isNearInteger_neg_of_neg (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : CongruentMod 32 (1 : MatrixFamily g ℤ) 1 := fun i j => by simp
  have c := congr_mul_of_odd hL one h1 (congruent_of_theta_values_close v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := matrix_congr_iff_exists_smul.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * toFamily2 (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (valuation_le_one_and_exists_unit v S H hIntLNeZero h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, theta_matrix_congruence_shift S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      char_eq_of_congr S (b := 32 * L * toFamily2 (-C *ᵥ a) a)
        (2 * (toFamily2 (-C *ᵥ a) m + toFamily2 (-C *ᵥ m) a + 2 * L * toFamily2 (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, pairing_add_left4, pairing_add_right2, pairing_smul_left4, pairing_smul_right4]; ring)] at this
    exact this
  have hKappaSubOneLtOne : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨hKappaSubOneLtOne, fun a => ?_⟩
  rw [eA, theta_matrix_congruence_shift S, root_of_unity_eq_one_of_valuation_sub_lt v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← char_natMul_eq_pow S, ← char_eight_sq_mul_eq_one S (toFamily2 (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, valuation_char_eq_one v S (by omega), mul_one])

end Siegel2.ValuationGaloisDescent
