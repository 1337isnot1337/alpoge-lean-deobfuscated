/- Reading edition
Shows every bivariate polynomial, projective map with a target point, and integer
polynomial admits some natural height bound, then assembles these existence results into a
combined implication.
-/

module
public import P.Consequences.Q.QualitativeConsequencesOfExplicitBounds

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module StatementData Polynomial

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem exists_coeff_height_bound (P : MvPolynomial (Fin 2) F) :
    ∃ g : ℕ, ∀ m, ht (P.coeff m) ≤ g := by
  obtain ⟨g, hg⟩ := exists_nat_ge (∑ m ∈ P.support, ht (P.coeff m))
  refine ⟨g, fun m ↦ ?_⟩
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (fun _ _ ↦ ht_nonneg _) hm).trans hg
  · rw [MvPolynomial.notMem_support_iff.mp hm, ht_zero]
    exact Nat.cast_nonneg g

private theorem exists_projective_height_bound {d : ℕ} (f : ProjectiveDynamics F d) (β : F) :
    ∃ g : ℕ, finrank ℚ F ≤ g ∧ ProjectiveMapHeightBound g f ∧ ht β ≤ g := by
  choose c hc using fun e ↦ exists_coeff_height_bound (f.form e)
  obtain ⟨b, hb⟩ := exists_nat_ge (ht β)
  have hle (e : Fin 2) : (f.form e).totalDegree + c e ≤ ∑ e, ((f.form e).totalDegree + c e) :=
    Finset.single_le_sum (f := fun e ↦ (f.form e).totalDegree + c e)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  refine ⟨finrank ℚ F + d + b + ∑ e, ((f.form e).totalDegree + c e), by omega,
    ⟨by omega, fun e ↦ ⟨by linarith [hle e], fun m ↦ (hc e m).trans ?_⟩⟩, hb.trans ?_⟩
  · exact_mod_cast (show c e ≤ _ by linarith [hle e])
  · exact_mod_cast (show b ≤ _ by omega)

end Field

private theorem exists_int_poly_bound (f : ℤ[X]) : ∃ g, IntPolynomialBound g f := by
  refine ⟨f.natDegree + ∑ i ∈ f.support, (f.coeff i).natAbs, Nat.le_add_right _ _, fun i ↦ ?_⟩
  by_cases hi : i ∈ f.support
  · have := Finset.single_le_sum (f := fun i ↦ (f.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (f.coeff i).natAbs ≤ _ by omega)
  · rw [notMem_support_iff.mp hi, abs_zero]
    exact Int.natCast_nonneg _

theorem uniform_bounds_assembly : FieldBoundConsequences := by
  refine ⟨fun F _ _ B ↦ ⟨fun h d f α β hd hα hfin hIdentity ↦ ?_, fun h d f α β hd hα hfin hPrimeAux ↦ ?_⟩,
    fun B h f α hd hf hinf ↦ ?_⟩
  · obtain ⟨g, hF, hf, hβ⟩ := exists_projective_height_bound f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin hIdentity⟩
  · obtain ⟨g, hF, hf, hβ⟩ := exists_projective_height_bound f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin hPrimeAux⟩
  · obtain ⟨g, hg⟩ := exists_int_poly_bound f
    exact ⟨B g, h g f α hg hd hf hinf⟩

end ArithmeticResults.HomogeneousMap
