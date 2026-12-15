/- Reading edition
Establishes packed stage relations for torus actions on eventually bounded elements,
including commutation, triviality at zero grading, multiples of gradings, and cumulative
index weighted products.
-/

module
public import P.Zeta.G.GradingEventualProperties
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.C.CumulativeTorusProducts

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.TranslationTorus
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime]

namespace PackedStageLemmas

variable {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem packed_stages_congr {ι : Type} {x x' y y' : ℕ → ι → Ω.F} (h : UniformGeometricApprox p x y) (hx : ∀ D i, x D i = x' D i)
    (hy : ∀ D i, y D i = y' D i) : UniformGeometricApprox p x' y' :=
  ((UniformGeometricApprox.of_eq2 fun D i => (hx D i).symm).trans h).trans (UniformGeometricApprox.of_eq2 hy)

theorem eventual_family_reindex_const {N : GradingRep Ω} {y : Ω.F} (h : PrimeEventualFamily N p fun _ (_ : Unit) => y) (ι : Type) :
    PrimeEventualFamily N p fun _ (_ : ι) => y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD _ => hD ()⟩

theorem torus_grading_commute (X : TorusOrbits m Ω κ) (k k' : ℕ →₀ ℤ) (D : ℕ) (s t : (PrimeFieldClosure p)ˣ) :
    Commute ((X.leftComponent k).tor p D s) ((X.leftComponent k').tor p D t) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, GradingRep.tor_val, GradingRep.tor_val]
  exact ((X.gradingOf_compatible k' k _) _).symm.eq

theorem packed_stages_zero_grading (X : TorusOrbits m Ω κ) {ι : Type} {y : Ω.F} (h : PrimeEventualFamily (X.leftComponent 0) p fun _ (_ : ι) => y)
    (t : ι → (PrimeFieldClosure p)ˣ) : UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent 0).tor p D (t i)) • y) fun _ _ => y := by
  have ha := TorusOrbits.stable_torus_add h h t
  have hn := packedStages_of_primeEventual X h t
  simp only [add_zero, neg_zero] at ha hn
  have hs := hn.smul fun D i => unitAction2 ((X.leftComponent 0).tor p D (t i))
  refine ha.trans (packed_stages_congr hs.symm ?_ ?_)
  · intro D i
    rw [map_mul, mul_smul]
  · intro D i
    simp

theorem packed_stages_nsmul_grading (X : TorusOrbits m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, PrimeEventualFamily (X.leftComponent k) p fun _ (_ : ι) => y)
    (t : ι → (PrimeFieldClosure p)ˣ) (k : ℕ →₀ ℤ) (n : ℕ) :
    UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent (n • k)).tor p D (t i)) • y)
      fun D i => unitAction2 ((X.leftComponent k).tor p D (t i) ^ n) • y := by
  induction n with
  | zero => simpa using packed_stages_zero_grading X (hy 0) t
  | succ n ih =>
    rw [show (n + 1) • k = k + n • k by rw [add_nsmul, one_nsmul, add_comm]]
    have ha := TorusOrbits.stable_torus_add (hy k) (hy (n • k)) t
    have hs := ih.smul fun D i => unitAction2 ((X.leftComponent k).tor p D (t i))
    refine ha.trans (packed_stages_congr hs ?_ ?_)
    · intro D i
      rw [map_mul, mul_smul]
    · intro D i
      rw [pow_succ', map_mul, mul_smul]

theorem packed_stages_cumulative_product (X : TorusOrbits m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, PrimeEventualFamily (X.leftComponent k) p fun _ (_ : ι) => y)
    (t : ι → (PrimeFieldClosure p)ˣ) (j : ℕ) :
    UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
      fun D i => unitAction2 (cumulativeTorusProduct (fun l => X.coordGrading l) p D (t i) j) • y := by
  induction j with
  | zero => simpa [cumulativeTorusProduct] using packed_stages_zero_grading X (hy 0) t
  | succ j ih =>
    have hW : ∑ l ∈ Finset.range (j + 1), Finsupp.single l (l : ℤ) =
        j • Finsupp.single j (1 : ℤ) + ∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ) := by
      rw [Finset.sum_range_succ, add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    have hnl : X.coordGrading j = X.leftComponent (Finsupp.single j 1) := rfl
    rw [hW]
    simp only [cumulativeTorusProduct, hnl]
    have ha := TorusOrbits.stable_torus_add (hy (j • Finsupp.single j (1 : ℤ)))
      (hy (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))) t
    have hn := (packed_stages_nsmul_grading X hy t (Finsupp.single j 1) j).smul fun D i =>
      unitAction2 ((X.leftComponent (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i))
    have hi := ih.smul fun D i => unitAction2 ((X.leftComponent (Finsupp.single j 1)).tor p D (t i) ^ j)
    have e1 : UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent (j • Finsupp.single j (1 : ℤ))).tor p D (t i) *
          (X.leftComponent (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
        fun D i => unitAction2 ((X.leftComponent (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          unitAction2 ((X.leftComponent (Finsupp.single j 1)).tor p D (t i) ^ j) • y := by
      refine packed_stages_congr hn (fun D i => ?_) fun D i => rfl
      rw [← mul_smul, ← map_mul, (torus_grading_commute X _ _ D (t i) (t i)).eq]
    have e2 : UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          unitAction2 ((X.leftComponent (Finsupp.single j 1)).tor p D (t i) ^ j) • y)
        fun D i => unitAction2 ((X.leftComponent (Finsupp.single j 1)).tor p D (t i) ^ j *
          cumulativeTorusProduct (fun l => X.coordGrading l) p D (t i) j) • y := by
      refine packed_stages_congr hi (fun D i => ?_) fun D i => ?_
      · rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ((torus_grading_commute X _ _ D (t i) (t i)).pow_right j).eq]
      · rw [map_mul, mul_smul]
    exact ha.trans (e1.trans e2)

end PackedStageLemmas

open PackedStageLemmas in
theorem packed_stages_neg_index_inv {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) (r : ℕ) {y : Ω.F}
    (hy : ∀ k, PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => y) (t : ℕ → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D (_ : Unit) =>
            unitAction2 ((X.leftComponent (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).tor p D (t D))⁻¹ • y)
      (fun D _ => unitAction2 (cumulativeTorusProduct (fun l => X.coordGrading l) p D (t D) (r + 1)) • y) := by
  have hs : ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun l => Finsupp.single l (l : ℤ)) (r + 1)
  have hy' : ∀ k, PrimeEventualFamily (X.leftComponent k) p fun _ (_ : ℕ) => y := fun k => eventual_family_reindex_const (hy k) ℕ
  rw [hs]
  have h1 := packedStages_of_primeEventual X (hy' (∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ))) t
  have h2 := packed_stages_cumulative_product X hy' t (r + 1)
  exact (h1.trans h2).comp fun D (_ : Unit) => D

end ZetaTheory.ProjectiveLineShells.TranslationTorus
