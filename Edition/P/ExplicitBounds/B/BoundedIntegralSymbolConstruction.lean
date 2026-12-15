/- Reading edition
Combines universal symbol scaling with compatibility of evaluation and partial
differentiation under rational scalar multiplication to construct bounded integral
symbols.
-/

import P.ExplicitBounds.C.ConjugateTangentStatements

section

open scoped BigOperators
noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open MvPolynomial

namespace LevelBoundReduction

theorem aeval_intCast_map {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A)
    (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_eq_smul_of_map_eq {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ}
    {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_intCast_map, h, map_smul]

theorem pderiv_map_eq_smul {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_zero_aeval {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p l hp => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp ⊢

theorem two_mul_factorial_le (d : ℕ) : 2 * (d + 1).factorial ≤ factorialSixthPowerBound d := by
  unfold factorialSixthPowerBound
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end LevelBoundReduction

open LevelBoundReduction in
theorem level_bound_of_basic_and_growth : LevelBoundReduction := by
  intro hS hG d
  set 𝒮 := rootInvariants (X : Fin d → MvPolynomial (Fin d) ℚ) with hPolynomialListDef
  have hListDegBound : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, Construction6.Small2 2 (factorialSixthPowerBound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, Construction6.Small2 2 (factorialSixthPowerBound d) F ∧
      F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • 𝒮.get i :=
    fun i => (hListDegBound.2 _ (List.get_mem _ _)).2
  choose ξ hXi5 hξ using hF
  refine ⟨𝒮.length, ξ, hListDegBound.1.trans (two_mul_factorial_le d), hXi5, ?_⟩
  intro F _ _ x₀ s v hd h0 h1 hv hLocal
  set a := Construction6.charpolyCoefficients d x₀
  set c : ℚ := (d.factorial : ℚ) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 hv ?_ ?_
  · intro cc
    obtain ⟨γ, hGammaBase, hγ⟩ := hLocal cc
    refine ⟨γ, hGammaBase, ?_⟩
    intro g hg hg0
    have hGammaEqAevalX : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries ℚ) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [hPolynomialListDef, ← hS.1, ← hGammaEqAevalX]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have haEqCoeffZero : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (hGammaBase l).1.symm
    have hAevalXiZero : aeval a (ξ i) = 0 := by
      rw [aeval_eq_smul_of_map_eq (hξ i), haEqCoeffZero, ← coeff_zero_aeval, hg0, smul_zero]
    have h := hγ i hAevalXiZero
    rw [show aeval γ (ξ i) = c • aeval γ (𝒮.get i) by
      convert aeval_eq_smul_of_map_eq (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left hc
  · intro f hf hfHyp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * eval a (𝒮.get i) := by
      rw [aeval_eq_smul_of_map_eq (hξ i), smul_eq_mul]; rfl
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc hfHyp⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * eval a (pderiv l (𝒮.get i)) := fun l => by
      rw [aeval_eq_smul_of_map_eq (pderiv_map_eq_smul (hξ i) l), smul_eq_mul]; rfl
    simp only [Matrix.of_apply, hx, hd', logDerivDirection, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end ArithBounds.ProjectiveEstimates.LevelBounds
