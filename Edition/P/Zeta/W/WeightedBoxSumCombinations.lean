/- Reading edition
Establishes foldr and finite box-sum identities for the metric cone action, then evaluates
the weighted combination of configuration columns at the constant, uniform, single-index
and rescaled weight vectors.
-/

module

public import P.Zeta.C.CopyFrameDefinitions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace BoxSum

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem smul_foldr_box2 (t : ℝ≥0) (l : List X) :
    t • l.foldr (· ⊞₂ ·) 0 = (l.map (t • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show t • (0 : X) = 0
    rw [← MetricCone.zero_smul' (0 : X), smul_smul, mul_zero]
  | cons x l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, smul_box, ih]

theorem smul_finset_box_sum6 {σ : Type} (t : ℝ≥0) (s : Finset σ) (u : σ → X) :
    t • coneSum s u = coneSum s fun i => t • u i := by
  unfold coneSum
  rw [smul_foldr_box2, List.map_map]
  rfl

theorem foldr_box_eq_zero (l : List X) (h : ∀ x ∈ l, x = 0) : l.foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), zero_box]

theorem foldr_box_eq_single_of_nodup {σ : Type} (u : σ → X) (a : σ) (l : List σ) (hl : l.Nodup) (ha : a ∈ l)
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) : (l.map u).foldr (· ⊞₂ ·) 0 = u a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [foldr_box_eq_zero _ fun y hy => ?_, box_zero]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hu i (by simp [hi]) fun h => hl.1 (h ▸ hi)
    · rw [hu x (by simp) hx, zero_box]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx)) fun i hi => hu i (by simp [hi])

end BoxSum

namespace CopyFrame

variable {E : ZeroDensityData2 L} (F : E.CopyFrame)

def weightedCopySum (w : Fin F.M → ℝ≥0) : E.w.W.M.F := coneSum Finset.univ fun j => w j • F.gatheredCopy j

theorem combination_one_eq_total : F.weightedCopySum 1 = F.C := by
  unfold weightedCopySum C
  exact finsetBoxSum_congr fun j _ => by rw [Pi.one_apply, one_smul]

theorem combination_uniform_eq_mean : F.weightedCopySum (fun _ => (F.M : ℝ≥0)⁻¹) = F.averageCopy := by
  unfold weightedCopySum averageCopy C
  rw [BoxSum.smul_finset_box_sum6]

theorem combination_single_eq_column (j : Fin F.M) : F.weightedCopySum (Pi.single j 1) = F.gatheredCopy j := by
  unfold weightedCopySum
  unfold coneSum
  refine (BoxSum.foldr_box_eq_single_of_nodup _ j _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ _))
    fun i _ hi => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi, MetricCone.zero_smul']
  · rw [Pi.single_eq_same, one_smul]

theorem smul_combination_eq (t : ℝ≥0) (w : Fin F.M → ℝ≥0) : t • F.weightedCopySum w = F.weightedCopySum (t • w) := by
  unfold weightedCopySum
  rw [BoxSum.smul_finset_box_sum6]
  exact finsetBoxSum_congr fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end CopyFrame

end ZetaTheory.ZeroDensityData2

end
