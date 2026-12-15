/- Reading edition
Proves that a substitution built from powers and products of Witt vectors preserves
weighted degree bounds and coefficient subspaces, and computes its evaluation.
-/

import P.ExplicitBounds.W.WeightedPolynomialFiltration
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions
import P.ExplicitBounds.F.FilteredWittFrameConstruction

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial WittAuxiliary

theorem map_witt_of_finite_coords (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (Construction6.wittOfInitialCoeffs p x₀ y) = Construction6.wittOfInitialCoeffs p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [Construction6.wittOfInitialCoeffs]
  · simp only [WittVector.map_coeff, Construction6.wittOfInitialCoeffs, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def wittPowerProduct {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  Construction6.wittOfInitialCoeffs p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else Construction6.wittOfInitialCoeffs p 1 fun j => y (i, j))

private theorem map_wittPowerProduct {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittPowerProduct p y n i₀ i) = wittPowerProduct p (fun v => g (y v)) n i₀ i := by
  unfold wittPowerProduct
  split_ifs <;> simp [map_witt_of_finite_coords]

private def wittSubstitutionCoord (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : Construction6.WittChartPoly R s m :=
  (wittPowerProduct p (X : Fin s × Fin m → Construction6.WittChartPoly R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem witt_substitution_eq_aeval (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    Construction6.wittMonomialSubstitution p R m e i₀ = aeval (wittSubstitutionCoord p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem witt_variable_tuple_weight_bound {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    WittFilteredShifted (weightedDegreeFiltration (R := R) (Construction6.chartLevelWeight p (s := s) (m := m))) 0 m
      (Construction6.wittOfInitialCoeffs p (A := Construction6.WittChartPoly R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [Construction6.wittOfInitialCoeffs] using
      (weightedDegreeFiltration (R := R) (Construction6.chartLevelWeight p (s := s) (m := m))).one
  · simp only [Construction6.wittOfInitialCoeffs, WittVector.coeff_mk]
    split_ifs with h
    · refine weighted_degree_filtration_monotone _ (le_of_eq ?_)
        (variable_mem_tuple_weight_at_most (R := R) (Construction6.chartLevelWeight p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [Construction6.chartLevelWeight]
      push_cast
      ring
    · exact zero_mem _

private theorem wittPowerProduct_coeff_weight_bound {R : Type} [CommRing R] {s m : ℕ}
    [CharP (Construction6.WittChartPoly R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (wittPowerProduct p (X : Fin s × Fin m → Construction6.WittChartPoly R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      weightBoundSubgroup (Construction6.chartLevelWeight p) (Construction6.chartLevelWeight p v : ℤ) := by
  have hm := weighted_degree_filtration_monotone (R := R) (Construction6.chartLevelWeight p (s := s) (m := m))
  have h1 : WittFilteredShifted (weightedDegreeFiltration (R := R) (Construction6.chartLevelWeight p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else Construction6.wittOfInitialCoeffs p (A := Construction6.WittChartPoly R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact HasWittDegreeBound.toR hm HasWittDegreeBound.one2
    · exact witt_variable_tuple_weight_bound p v.1
  have h : WittFilteredShifted (weightedDegreeFiltration (R := R) (Construction6.chartLevelWeight p (s := s) (m := m))) 0 m
      (wittPowerProduct p (X : Fin s × Fin m → Construction6.WittChartPoly R s m) n i₀ v.1) := by
    rw [wittPowerProduct]
    simpa only [add_zero] using WittFilteredShifted.mul hm (WittFilteredShifted.pow hm (witt_variable_tuple_weight_bound p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [Construction6.chartLevelWeight]
  push_cast
  ring

theorem witt_substitution_preservation (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : Construction6.WittChartPoly R s m) :
    (∀ N, WeightedDegeneration (Construction6.chartLevelWeight p) N Q →
        WeightedDegeneration (Construction6.chartLevelWeight p) N (Construction6.wittMonomialSubstitution p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (Construction6.wittMonomialSubstitution p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (Construction6.wittMonomialSubstitution p R m e i₀ Q) =
          eval₂ f (fun v => ((Construction6.wittOfInitialCoeffs p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else Construction6.wittOfInitialCoeffs p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (Construction6.WittChartPoly R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (Construction6.WittChartPoly R s m)).injective p
    rw [← mem_iff_weighted_degeneration] at hQ ⊢
    rw [witt_substitution_eq_aeval]
    exact aeval_mem_weight_bound2 _ _ _ (fun v => wittPowerProduct_coeff_weight_bound p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        wittSubstitutionCoord p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨wittSubstitutionCoord p K m e i₀ v, by
        rw [wittSubstitutionCoord, wittSubstitutionCoord, ← WittVector.map_coeff, map_wittPowerProduct]
        simp [map_X]⟩
    rw [witt_substitution_eq_aeval, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, wittSubstitutionCoord p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (Construction6.WittChartPoly R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (Construction6.wittMonomialSubstitution p R m e i₀ Q) = _
    rw [witt_substitution_eq_aeval, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, wittSubstitutionCoord, ← WittVector.map_coeff, map_wittPowerProduct]
    simp [wittPowerProduct]

end ArithBounds.WeightedMonomials
