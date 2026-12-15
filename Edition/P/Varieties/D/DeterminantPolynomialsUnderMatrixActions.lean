/- Reading edition
Studies determinantal polynomials of polynomial families under row updates and the
infinitesimal matrix action, proving linearity and homogeneity preservation before
assembling a combined statement.
-/

import P.Varieties.A.AlternatingMultiformsAndReduction

noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.Wronskian2
variable {s N d : ℕ} {A : Type} [CommRing A]
theorem det_update_eq_updateRow (G : Fin (s + 1) → Poly2 N A) (j : Fin (s + 1)) (u : Poly2 N A) : determinantForm (Function.update G j u) =
    ((Matrix.of fun j l => rename (fun i => (l, i)) (G j) : Matrix _ _ (MultiForm s N A)).updateRow j fun l => rename (fun i => (l, i)) u).det := by
  refine congrArg Matrix.det (Matrix.ext fun j' l => ?_)
  by_cases e : j' = j
  · subst e
    simp
  · simp [Matrix.updateRow_ne e, Function.update_of_ne e]
theorem det_update_add_mem_span (G : Fin (s + 1) → Poly2 N A) (j : Fin (s + 1)) (u : Poly2 N A) {v : Poly2 N A} (h : v ∈ Submodule.span A (Set.range G)) :
    ∃ c : A, determinantForm (Function.update G j (u + v)) = determinantForm (Function.update G j u) + C c * determinantForm G := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h
  refine ⟨c j, ?_⟩
  rw [det_update_eq_updateRow, det_update_eq_updateRow, determinantForm, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ j fun i => (C (c i) : MultiForm s N A), ← Matrix.det_updateRow_add]
  refine congrArg (fun r => (Matrix.updateRow _ j r).det) (funext fun l => ?_)
  simp [smul_eq_C_mul]
theorem matrix_action_isHomogeneous (Y : Matrix (Fin N) (Fin N) A) {f : Poly2 N A} (h : f.IsHomogeneous d) (p : 0 < d) : (act2 Y f).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => by
    have := ((isHomogeneous_X A j).mul (h.pderiv (i := i))).C_mul (Y i j)
    rwa [Nat.add_sub_cancel' p] at this
theorem arithmeticAction_add2 (Y : Matrix (Fin N) (Fin N) A) (f g : Poly2 N A) : act2 Y (f + g) = act2 Y f + act2 Y g := by
  simp only [act2, map_add, mul_add, Finset.sum_add_distrib]
theorem arithmeticAction_smul2 (Y : Matrix (Fin N) (Fin N) A) (a : A) (f : Poly2 N A) : act2 Y (a • f) = a • act2 Y f := by
  simp only [act2, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]
theorem matrix_action_add_smul (Y Z : Matrix (Fin N) (Fin N) A) (a : A) (F : MultiForm s N A) : matrixAction2 (Y + a • Z) F = matrixAction2 Y F + C a * matrixAction2 Z F := by
  simp only [matrixAction2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem tangent_of_laws (hSubst7 : SubstitutionLaws) (st : SaturationLaws) (ms : ActionLaws) (tb : SlicePolynomialLaws) (pb : DeterminantFormLaws) (pairing2 : DeterminantRepresentation) : DerivationIsMatrixAction := by
  intro s N n d a b k E _ _ _ _ F D hD ⟨e, g, h1, h2, h3⟩
  obtain ⟨G, hGSpec, hG⟩ := pairing2 s N n d a b E F hD
  have hCoeffDeriv : ∀ (f : Poly2 N E) α, (coeffDerivation2 D f).coeff α = D (f.coeff α) := fun f => ((hSubst7 N E f).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨⟨ε, -, hε⟩, tb⟩ := tb s N d
  have hT := (tb E F hD.isMultihomogeneous_action).1
  have hDerivCommute : ∀ β, components3 d (derivCoeffs2 D F) β = coeffDerivation2 D (components3 d F β) := fun β => MvPolynomial.ext _ _ fun α => by
    rw [hε, hCoeffDeriv, hε, ((ms s N E F).2.2.2.2.2.2.2.2.2 k D).1]
  have : ∀ i, ∃ c : Fin N → E, ∀ l, g i l - X l ^ e * ∑ j, C (c j) * X j ∈ defectIdeal d F := fun i => by
    obtain ⟨f, p, q⟩ := hD.nice.2.2.1 e (g i) (h1 i) (h2 i)
    have p : f ∈ homogeneousSubmodule (Fin N) E 1 := p
    rw [homogeneousSubmodule_one_eq_span_X] at p
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 p
    exact ⟨c, by simpa only [smul_eq_C_mul, defectIdeal] using q⟩
  choose Y hY using this
  have m1 : ∀ β, coeffDerivation2 D (components3 d F β) - act2 (.of Y) (components3 d F β) ∈ Submodule.span E (Set.range G) := fun β => by
    refine (hG _).2 ⟨?_, (((hSubst7 N E _).2.2.2.2.2.2.2.2.2 k D).2.1 d (hT β)).sub (matrix_action_isHomogeneous _ (hT β) hD.pos)⟩
    rw [defectIdeal, ← (st N E _).2.1]
    refine fun l => ⟨e, ?_⟩
    have p : ∑ i, pderiv i (components3 d F β) * g i l - X l ^ e * components3 d (derivCoeffs2 D F) β ∈ defectIdeal d F := h3 β l
    show _ ∈ defectIdeal d F
    convert (defectIdeal d F).sub_mem ((defectIdeal d F).sum_mem fun i (_ : i ∈ Finset.univ) => (defectIdeal d F).mul_mem_left (pderiv i (components3 d F β)) (hY i l)) p using 1
    rw [hDerivCommute]
    simp only [mul_sub, Finset.sum_sub_distrib, act2, Finset.mul_sum, Matrix.of_apply, sub_sub_sub_cancel_left]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hh : ∀ j, (G j).IsHomogeneous d := fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2
  obtain ⟨-, -, hTwoPowLe, hFourSmulMem, -, -, -, hPowFiveLeEight, hInvPow⟩ := pb s N d E G hh
  rw [← hGSpec] at hTwoPowLe hFourSmulMem hPowFiveLeEight hInvPow
  have hSpanClosed : ∀ f ∈ Submodule.span E (Set.range (components3 d F)), f ∈ Submodule.span E (Set.range G) ∧ coeffDerivation2 D f - act2 (.of Y) f ∈ Submodule.span E (Set.range G) := fun f m => by
    induction m using Submodule.span_induction with
    | mem x h => obtain ⟨β, rfl⟩ := h; exact ⟨hTwoPowLe β, m1 β⟩
    | zero => exact ⟨zero_mem _, by simp [coeffDerivation2, act2]⟩
    | add x y _ _ p q =>
      refine ⟨add_mem p.1 q.1, ?_⟩
      have : coeffDerivation2 D (x + y) = coeffDerivation2 D x + coeffDerivation2 D y := MvPolynomial.ext _ _ fun α => by simp [hCoeffDeriv]
      rw [this, arithmeticAction_add2, add_sub_add_comm]
      exact add_mem p.2 q.2
    | smul c x _ p =>
      refine ⟨Submodule.smul_mem _ c p.1, ?_⟩
      have : coeffDerivation2 D (c • x) = c • coeffDerivation2 D x + D c • x := MvPolynomial.ext _ _ fun α => by simp [hCoeffDeriv, mul_comm]
      rw [this, arithmeticAction_smul2, add_sub_right_comm, ← smul_sub]
      exact add_mem (Submodule.smul_mem _ c p.2) (Submodule.smul_mem _ _ p.1)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hD.ne
  choose c hc using fun j => det_update_add_mem_span G j (act2 (.of Y) (G j)) (hSpanClosed _ ((Submodule.smul_mem_iff _ hα).1 (hFourSmulMem α j))).2
  refine ⟨.of Y + ((∑ j, c j) / (((s + 1) * d : ℕ) : E)) • 1, ?_⟩
  rw [matrix_action_add_smul, ((ms s N E F).2.2.2.1 d hD.isMultihomogeneous_action).2.2.1, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_pos s.succ_pos hD.pos).ne'), hPowFiveLeEight, hInvPow, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hGSpec, ← hc, add_sub_cancel]
end ProjectiveVarieties2.Wronskian2
