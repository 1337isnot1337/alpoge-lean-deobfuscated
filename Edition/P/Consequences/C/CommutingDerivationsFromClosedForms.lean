/- Reading edition
Uses dual basis expansions and the stated spanning and vanishing hypotheses to prove that
selected derivations commute and annihilate their mutual cotangent evaluations.
-/

module
public import P.Consequences.D.DualTangentFramesAndMinorRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
  {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} {ω : CotangentGenerators ρ} {Z : NormalizedFunctionField k r}

namespace NormalizedFunctionField

private theorem derivation_apply_eq_sum_dual_basis2 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.tripleForm ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (eq_sum_tripleForm_smul δ hδ X)

private theorem triple_form_eq_sum_dual_basis2 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.tripleForm ω a X = ∑ p, Z.tripleForm ω (I₀ p) X * Z.tripleForm ω a (δ p) := by
  have h := congrArg (Z.tripleFormLinear ω a) (eq_sum_tripleForm_smul δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, tripleFormLinear_apply] using h

theorem commute_and_annihilate_triple_forms {deg : Index3 → ℕ} (hRhoHeight : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.Closed2) (hRoot12 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.tripleForm ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (hSpan : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (hVanish2 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.tripleForm ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.tripleForm ω a (δ q)) = 0)
    (hMem2 : ∀ i j, Z.tripleForm ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.tripleForm ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.tripleForm ω (I₀ p) (V j) * δ p (Z.tripleForm ω a (δ q)) = 0 := fun j a q => by
    rw [← derivation_apply_eq_sum_dual_basis2 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.tripleForm ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.tripleForm ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.tripleForm ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.tripleForm ω (P i) (δ p), fun _ _ => rfl⟩
  have hExpansionAux4 : ∀ j p, Z.tripleForm ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (hSpan _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have hHGamma : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hMem2 i j, triple_form_eq_sum_dual_basis2 δ hδ (P i) (V j)]
    simp only [hH, hExpansionAux4, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hImage10 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [derivation_apply_eq_sum_dual_basis2 δ hδ]
    exact hVanish2 _ (hu c) s p
  have hHAux4 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, hImage10, hV]
  have hMulVec7 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => derivation_left_inverse_entry_eq_zero (V c) (mul_eq_one_comm.mp hHGamma) (hHAux4 c) s j
  have hVDerivZero : ∀ i j a, V i (Z.tripleForm ω a (V j)) = 0 := fun i j a => by
    rw [triple_form_eq_sum_dual_basis2 δ hδ a (V j)]
    simp [hExpansionAux4, Finset.sum_mul, Derivation.leibniz, hMulVec7, hImage10, hV]
  refine ⟨fun i j => ?_, hVDerivZero⟩
  rw [eq_sum_tripleForm_smul δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← (cotangent_generator_properties k r Index3 ρ deg hRhoHeight ω Z hRoot12).2.2 hω (I₀ p) (V i) (V j), hVDerivZero, hVDerivZero,
    sub_zero, zero_smul]

end NormalizedFunctionField

end ArithmeticResults.GeneratedCotangent2
