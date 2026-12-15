/- Reading edition
Computes the twisted derivation action on scalar multiples and finite linear combinations,
records a matrix product identity, and shows negative-index coefficients vanish on R n 0,
supporting a change of transcendence basis.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace TranscendenceBasisChange

variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem twistedDeriv_smul (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : ExtendsDerivation d a)
    (c : k) (f : F) : weightedLieDerivative X n a (c • f) = c • weightedLieDerivative X n a f + d c • f := by
  rw [weightedLieDerivative, weightedLieDerivative, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Algebra.smul_def,
    Algebra.smul_def]
  ring

theorem twistedDeriv_sum_smul (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : ExtendsDerivation d a)
    (c : Fin r → k) (q : Fin r → F) : weightedLieDerivative X n a (∑ j, c j • q j) = ∑ j, (c j • weightedLieDerivative X n a (q j) + d (c j) • q j) := by
  have hAdd2 : ∀ f g, weightedLieDerivative X n a (f + g) = weightedLieDerivative X n a f + weightedLieDerivative X n a g := fun f g => by
    simp only [weightedLieDerivative, map_add]; ring
  have hs := map_sum (AddMonoidHom.mk' (weightedLieDerivative X n a) hAdd2) (fun j => c j • q j) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => twistedDeriv_smul X n h (c j) (q j)

theorem sum_smul_sum_smul_eq_mul (M M' : Matrix (Fin r) (Fin r) k) (q : Fin r → F) (i : Fin r) :
    ∑ j, M i j • ∑ l, M' j l • q l = ∑ l, (M * M') i l • q l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [IsCurveFunctionField k F]

theorem exists_linear_map_eq_local_coeff (hC : LaurentExpansionAxioms) (X : Frame k F) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (n l : ℤ) :
    ∃ L : F →ₗ[k] k, ∀ f, differentialCoeff X n z P l f = L f := by
  obtain ⟨hAdd2, hCSpec, -⟩ := hC k F X P z hz
  refine ⟨{ toFun := differentialCoeff X n z P l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · simp only [differentialCoeff, add_div]
    exact hAdd2 _ _ _
  · simp only [differentialCoeff, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact hCSpec _ _ _

theorem coeff_negIndex_eq_zero_of_mem_R (hC : LaurentExpansionAxioms) (X : Frame k F) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (n : ℤ) (j : ℕ)
    {f : F} (hf : f ∈ X.R n 0) : differentialCoeff X n z P (negativeSucc j) f = 0 := by
  obtain ⟨L, hL⟩ := exists_linear_map_eq_local_coeff hC X P hz n (negativeSucc j)
  obtain ⟨-, -, -, -, hCData, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hL, ← LinearMap.mem_ker]
  refine (Submodule.span_le.mpr fun g hg => ?_) hf
  have h0 : P.OrderAtLeast3 0 (g / X.D z ^ n) := (hK n 0 g).mp (by simpa using hg P)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hL]
  exact (hCData 0 _).mp h0 _ (by simp [negativeSucc]; omega)

end TranscendenceBasisChange

open TranscendenceBasisChange

theorem tau_change_of_basis : TauChangeOfBasisOfInputs := by
  intro _ hC hSpec k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, hmSpec, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at hmSpec ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := exists_linear_map_eq_local_coeff hC X x (hz x hx) n (negativeSucc j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (coeff_negIndex_eq_zero_of_mem_R hC X x (hz x hx) n j (hq l))
      simp only [hL, twistedDeriv_sum_smul X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • weightedLieDerivative X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (hmSpec l)
    rw [hp, sum_smul_sum_smul_eq_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, twistedDeriv_sum_smul X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_smul_sum_smul_eq_mul g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, hSpec k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

end ArithmeticCore.ValuedFunctionFields.Conjugation
