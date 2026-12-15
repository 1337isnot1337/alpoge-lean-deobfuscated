import RationalAbc.LocalEstimate.SectionGraph
import RationalAbc.LocalEstimate.SectionSpecialization

/-!
# From an integral matrix defect to a finite set of primes

Project 11, P.M33392:26–29,45–50, P.M69642:58–59, P.M50779:171–184
and P.M45441:148–155 with no correction primes. The local losses take
values in the extended nonnegative reals. Finiteness of the weighted
sum makes every term finite because log P is positive at a prime.

The assumptions below are the arithmetic laws used in this argument.
The general height and projection estimates are inputs from P.M44989
and P.M22145. We use them only for integral matrices.
-/

noncomputable section
open scoped ENNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel.Sub Matrix

variable {G : ValuedSpace.{0} ℚ} {I J : Type} [Fintype I] [Fintype J]

/-- Rational subspaces carry a degree and an admissibility predicate.
The local loss function is supplied separately. Its comparison
with the field-level relative value is assumed in section_price. -/
structure DegreeData (G : ValuedSpace.{0} ℚ) where
  admissible : ∀ {I : Type} [Fintype I], G.Sub I → Prop
  degree : ∀ {I : Type} [Fintype I], G.Sub I → ℝ
  loss : ∀ {I J : Type} [Fintype I] [Fintype J], Matrix J I ℤ → G.Sub I → Nat.Primes → ℝ≥0∞

namespace DegreeData
variable (D : DegreeData G)

def defect (t : Matrix J I ℤ) (S : G.Sub I) : ℝ :=
  D.degree S - D.degree (S ⊓ comap2 (t.map (Int.castRingHom ℚ)) ⊥) -
    D.degree (S.map (t.map (Int.castRingHom ℚ))) +
      ∑' P : Nat.Primes, Real.log (P : ℕ) * (D.loss t S P).toReal

/-- The projection has its own single dimension error. The height
law has two such errors on the sum of domain and target dimensions. -/
structure Laws : Prop where
  mass : G.totalValue = 1
  bottom : ∀ {I : Type} [Fintype I], D.degree (⊥ : G.Sub I) = 0
  free : ∀ {I J : Type} [Fintype I] [Fintype J] (Λ : G.Sub J), D.admissible Λ →
    D.admissible ((⊤ : G.Sub I).blockSum Λ) ∧ D.degree ((⊤ : G.Sub I).blockSum Λ) = D.degree Λ
  nonpos : ∀ {I : Type} [Fintype I] (S : G.Sub I), D.admissible S → D.degree S ≤ 0
  image : ∀ {I J : Type} [Fintype I] [Fintype J] (t : Matrix J I ℤ) (S : G.Sub I),
    D.admissible S → D.admissible (S.map (t.map (Int.castRingHom ℚ)))
  kernel : ∀ {I J : Type} [Fintype I] [Fintype J] (t : Matrix J I ℤ) (S : G.Sub I),
    D.admissible S → D.admissible (S ⊓ comap2 (t.map (Int.castRingHom ℚ)) ⊥)
  finite : ∀ {I J : Type} [Fintype I] [Fintype J] (t : Matrix J I ℤ) (S : G.Sub I),
    D.admissible S → (∑' P : Nat.Primes, ENNReal.ofReal (Real.log (P : ℕ)) * D.loss t S P) ≠ ⊤
  height : ∀ {I J : Type} [Fintype I] [Fintype J] (t : Matrix J I ℤ) (S : G.Sub I),
    D.admissible S → ∀ B : ℝ, 0 < B → (∀ j i, |(t j i : ℝ)| ≤ B) →
    D.defect t S ≤ subspaceLength (M := G) (S.map (t.map (Int.castRingHom ℚ))) * Real.log B +
      2 * wordError (Fintype.card I + Fintype.card J)
  projection : ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (S : G.Sub (I ⊕ J)),
    D.admissible S → D.defect (fromCols (1 : Matrix I I ℤ) (0 : Matrix I J ℤ)) S ≤
      wordError (Fintype.card I + Fintype.card J)

variable {D} (law : D.Laws) {S : G.Sub I}
include law

theorem loss_finite (t : Matrix J I ℤ) (h : D.admissible S) (P : Nat.Primes) :
    D.loss t S P ≠ ⊤ := by
  have pos := (ENNReal.ofReal_pos.2 (Real.log_pos
    (show (1 : ℝ) < (P : ℕ) by exact_mod_cast P.2.one_lt))).ne'
  intro infinite
  exact ENNReal.ne_top_of_tsum_ne_top (law.finite t S h) P (by rw [infinite, ENNReal.mul_top pos])

theorem finite_bound (t : Matrix J I ℤ) (h : D.admissible S) (F : Finset Nat.Primes) :
    D.degree S - D.degree (S ⊓ comap2 (t.map (Int.castRingHom ℚ)) ⊥) -
      D.degree (S.map (t.map (Int.castRingHom ℚ))) +
        ∑ P ∈ F, (D.loss t S P).toReal * Real.log (P : ℕ) ≤ D.defect t S := by
  have term (P : Nat.Primes) :
      (ENNReal.ofReal (Real.log (P : ℕ)) * D.loss t S P).toReal =
        Real.log (P : ℕ) * (D.loss t S P).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  have sum : Summable fun P : Nat.Primes => Real.log (P : ℕ) * (D.loss t S P).toReal := by
    simpa only [term]
      using ENNReal.summable_toReal (law.finite t S h)
  unfold defect
  refine add_le_add le_rfl ?_
  refine le_trans (le_of_eq ?_) (sum.sum_le_tsum F fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg)
  exact Finset.sum_congr rfl fun P _ => mul_comm _ _

variable [DecidableEq I] [DecidableEq J]

theorem graph_admissible (t : Matrix J I ℤ) {Λ : G.Sub J} (h : D.admissible Λ) :
    D.admissible (graphKernel (t.map (Int.castRingHom ℚ)) Λ) := by
  have adm := law.kernel (graphMatrix t) _ (law.free (I := I) Λ h).1
  rw [FieldReduction.graphMatrix_cast] at adm
  exact adm

theorem projection_bound (t : Matrix J I ℤ) {Λ : G.Sub J} (h : D.admissible Λ) :
    D.admissible (Λ.comap2 (t.map (Int.castRingHom ℚ))) ∧
      D.degree (graphKernel (t.map (Int.castRingHom ℚ)) Λ) ≤
        D.degree (Λ.comap2 (t.map (Int.castRingHom ℚ))) + wordError (Fintype.card I + Fintype.card J) := by
  let p := fromCols (1 : Matrix I I ℤ) (0 : Matrix I J ℤ)
  have cast : p.map (Int.castRingHom ℚ) = fromCols (1 : Matrix I I ℚ) (0 : Matrix I J ℚ) := by
    ext i (j | j) <;> simp [p, Matrix.one_apply]
  have adm := graph_admissible law t h
  have hab := law.image p _ adm
  rw [cast, project_graphKernel] at hab
  refine ⟨hab, ?_⟩
  have bound := (finite_bound law p adm ∅).trans (law.projection _ adm)
  rw [cast, kernel_project, project_graphKernel, law.bottom, Finset.sum_empty] at bound
  linarith

end DegreeData
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
