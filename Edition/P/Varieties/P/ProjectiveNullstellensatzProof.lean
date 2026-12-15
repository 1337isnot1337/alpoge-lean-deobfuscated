/- Reading edition
Proves a projective Nullstellensatz form: if all coordinates are radical over homogeneous
generators after a map, some nonzero scalar times a coordinate power lies in the generated
ideal.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Hypersurfaces.H.HomogeneousIdealElimination
set_option autoImplicit false

namespace ProjectiveVarieties2
namespace ProjectiveNullstellensatzAux
open MvPolynomial hiding funext
open Set

variable {R L : Type} [CommRing R] [Field L]

theorem map_mem_span_range_map {n : ℕ} {J : Type} {G : J → MvPolynomial (Fin n) R} (f : R →+* L) {p : MvPolynomial (Fin n) R}
    (hp : p ∈ Ideal.span (range G)) : map f p ∈ Ideal.span (range fun j => map f (G j)) := by
  have hle : Ideal.span (range G) ≤ (Ideal.span (range fun j => map f (G j))).comap (map f) :=
    Ideal.span_le.2 (range_subset_iff.2 fun j => Ideal.mem_comap.2 (Ideal.subset_span ⟨j, rfl⟩))
  exact Ideal.mem_comap.1 (hle hp)

theorem one2 {n : ℕ} {J : Type} [Fintype J] {U : J → MvPolynomial (Fin n) R} {d : J → ℕ}
    (hU : ∀ j, (U j).IsHomogeneous (d j)) (f : R →+* L)
    (h : ∀ i, X i ∈ (Ideal.span (range fun j => map f (U j))).radical) :
    ∃ φ, f φ ≠ 0 ∧ ∃ e, ∀ i, C φ * X i ^ e ∈ Ideal.span (range U) := by
  classical
  choose k hk using h
  obtain ⟨N, hN⟩ := Finite.exists_le k
  let T : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) (n * N + 1) → R) →ₗ[R] MvPolynomial (Fin n) R :=
    ∑ α, (monomial α.1).comp (LinearMap.proj α)
  have hT : ∀ v, T v = ∑ α, monomial α.1 (v α) := fun v => LinearMap.sum_apply _ _ _
  obtain ⟨φ, hPhiSpec, hφ⟩ := SmoothHypersurfaces2.IdealClosure.exists_eval_det_ne_zero_of_indep (((Ideal.span (range U)).restrictScalars R).comap T) f (by
    intro W hW
    have hMemW : ∀ j (G : MvPolynomial (Fin n) L), (fun α => (G * map f (U j)).coeff α.1) ∈ W := fun j G => by
      induction G using MvPolynomial.induction_on' with
      | monomial β c =>
        have := W.smul_mem c (hW (fun α => (monomial β 1 * U j).coeff α.1) (by
          show T _ ∈ Ideal.span (range U)
          rw [hT, SmoothHypersurfaces2.IdealClosure.sum_monomial_antidiag_of_homogeneous ((isHomogeneous_monomial 1 rfl).mul (hU j))]
          split_ifs
          exacts [Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩), zero_mem _]))
        convert this using 1
        funext α
        rw [Pi.smul_apply, Function.comp_apply, ← coeff_map, map_mul, map_monomial, map_one, smul_eq_mul, ← coeff_C_mul,
          ← mul_assoc, C_mul_monomial, mul_one]
      | add p q hp hq => simp only [add_mul, MvPolynomial.coeff_add]; exact add_mem hp hq
    rw [← (Pi.basisFun L _).span_eq, Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => N) (g := α.1)
      (by rw [← Finsupp.degree_eq_sum, SmoothHypersurfaces2.IdealClosure.mem_finsupp_antidiag_iff_degree.1 α.2]; simp)
    obtain ⟨G, hG⟩ := Ideal.mem_span_range_iff_exists_fun.1
      (Ideal.mul_mem_left _ (monomial (α.1 - Finsupp.single i (k i)) 1) (hk i))
    rw [X_pow_eq_monomial, monomial_mul_monomial, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 ((hN i).trans hi.le)),
      mul_one] at hG
    have := W.sum_mem fun j (_ : j ∈ Finset.univ) => hMemW j (G j)
    rw [SetLike.mem_coe]
    convert this using 1
    funext β
    rw [Finset.sum_apply, ← coeff_sum, hG, coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
    simp only [Subtype.ext_iff, eq_comm])
  refine ⟨φ, hPhiSpec, n * N + 1, fun i => ?_⟩
  have : T _ ∈ Ideal.span (range U) := hφ fun α => (X i ^ (n * N + 1) : MvPolynomial (Fin n) R).coeff α.1
  rwa [map_smul, hT, SmoothHypersurfaces2.IdealClosure.sum_monomial_antidiag_of_homogeneous (isHomogeneous_X_pow i _), if_pos rfl, smul_eq_C_mul] at this

end ProjectiveNullstellensatzAux

open MvPolynomial

theorem projective_nullstellensatz_proof : SaturationLaws → GeneratorLaws → ProjectiveNullstellensatz := by
  intro hS _ N A J L _ _ _ G d φ hd hno
  obtain ⟨u, hu, e, he⟩ := ProjectiveNullstellensatzAux.one2 hd φ fun i => by
    obtain ⟨e, he⟩ := (hS N L (Ideal.span (Set.range fun j => map φ (G j)))).2.2.2.2.1 1
      (fun k _ ψ x hx => by
        obtain ⟨hx0, hx1⟩ := hx
        exact (hno k ψ x (And.intro hx0 fun f hf => by
          rw [← eval₂_map]
          exact hx1 _ (ProjectiveNullstellensatzAux.map_mem_span_range_map φ hf))).elim) i
    rw [mul_one] at he
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical he)
  exact ⟨u, e, hu, he⟩

end ProjectiveVarieties2
