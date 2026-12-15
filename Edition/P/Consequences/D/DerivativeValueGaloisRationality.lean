/- Reading edition
Shows the derivative polynomial evaluated at torsion ℘ values lies in the given number
field, since Galois automorphisms fixing it act through stabilizing matrices that leave
the polynomial invariant.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

open StatementData Matrix MvPolynomial

namespace DerivValueInFieldStep

variable {p : ℕ}

noncomputable def algebraicValueEval (u : AlgebraicNumbers2)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicNumbers2) : TorsionValueIndex p → AlgebraicNumbers2
  | none => u / 2
  | some (false, h, a) => x h a
  | some (true, h, a) => y h a

theorem algebraicValueEval_coe_eq (Λ : PeriodPair) (u : AlgebraicNumbers2)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicNumbers2) (hu : (u : ℂ) = Λ.g₂)
    (hxy : ∀ h a, (x h a : ℂ) = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a))
    (P : MvPolynomial (TorsionValueIndex p) ℤ) :
    ((aeval (algebraicValueEval u x y) P : AlgebraicNumbers2) : ℂ) = aeval (torsionValueEval Λ) P := by
  have hWitness : (fun v => ((algebraicValueEval u x y v : AlgebraicNumbers2) : ℂ)) = torsionValueEval Λ := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp only [algebraicValueEval, torsionValueEval, IntermediateField.coe_div, hu]
      rfl
    · exact (hxy h a).1
    · exact (hxy h a).2
  rw [← hWitness]
  exact comp_aeval_apply (algebraicValueEval u x y)
    (IntermediateField.val (algebraicClosure ℚ ℂ)).toRingHom.toIntAlgHom P

theorem galois_aeval_eq_rename_action (σ : AlgebraicNumbers2 ≃ₐ[ℚ] AlgebraicNumbers2) (u : AlgebraicNumbers2)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → AlgebraicNumbers2) (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hu : σ u = u) (hg : ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g))
    (P : MvPolynomial (TorsionValueIndex p) ℤ) :
    σ (aeval (algebraicValueEval u x y) P) = aeval (algebraicValueEval u x y) (rename (varMatrixAction g) P) := by
  have hWitness : (fun v => σ (algebraicValueEval u x y v)) = algebraicValueEval u x y ∘ varMatrixAction g := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp [algebraicValueEval, varMatrixAction, hu, map_ofNat]
    · exact (hg h a).1
    · exact (hg h a).2
  rw [aeval_rename, ← hWitness]
  exact comp_aeval_apply (algebraicValueEval u x y) σ.toAlgHom.toRingHom.toIntAlgHom P

end DerivValueInFieldStep

open DerivValueInFieldStep in
theorem deriv_value_in_field_holds : DerivValueInFieldStep := by
  intro hfix hshift p _ L j Λ A Q N S b a k hL hS
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hL
  set P := derivativePolynomial Q S b a k
  have hmem : aeval (algebraicValueEval (u : AlgebraicNumbers2) x y) P ∈ L := by
    refine hfix L _ fun σ hSigmaMem => ?_
    obtain ⟨g, hgA, hunit, hg⟩ := hσ σ hSigmaMem
    have hu' : σ (u : AlgebraicNumbers2) = u := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hSigmaMem u u.2
    rw [galois_aeval_eq_rename_action σ _ x y g hu' hg,
      hshift p Q N S b a k g hunit fun i m => hS i m g hgA hunit]
  exact ⟨⟨_, hmem⟩, algebraicValueEval_coe_eq Λ _ x y hu hxy P⟩

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
