/- Reading edition
Defines an energy product along lists of steps and their upper stack sum, relating actions
on tensor powers to scaled grading elements, and proves projection and permutation
compatibility.
-/

module

public import P.CoordinateModels.T.TorusOrbitPointProductsPart2
public import P.CoordinateModels.D.DyadicGradedLimitsOfOperators
import P.CoordinateModels.C.CentredProjectionsAndTransvectionGradingsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
open Classical in
def energy (D : ℕ) : LevelVector p m → List (LevelVector p m × PrimeFieldClosure p) → (Compatibility Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then energy D v 𝔴 else
      ((X.affineLineGrading v).tor p D (Units.mk0 _ h))⁻¹ * (X.affineLineGrading (v + l.1)).tor p D (Units.mk0 _ h) *
        energy D (v + l.1) 𝔴
open Classical in
def _root_.AuxiliaryTheory.CoordinateModels.UpperStack (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) : LevelVector p m :=
  (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem energy_cons_of_zero (D : ℕ) (v : LevelVector p m) {l : LevelVector p m × PrimeFieldClosure p} (h : l.2 = 0)
    (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.energy D v (l :: 𝔴) = X.energy D v 𝔴 := by
  rw [energy]; exact dite_eq_left h
private theorem energy_cons_of_ne_zero (D : ℕ) (v : LevelVector p m) {l : LevelVector p m × PrimeFieldClosure p} (h : l.2 ≠ 0)
    (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.energy D v (l :: 𝔴) =
      ((X.affineLineGrading v).tor p D (Units.mk0 _ h))⁻¹ * (X.affineLineGrading (v + l.1)).tor p D (Units.mk0 _ h) *
      X.energy D (v + l.1) 𝔴 := by
  rw [energy]; exact dite_eq_right h
private theorem active_sum_cons_of_zero {l : LevelVector p m × PrimeFieldClosure p} (h : l.2 = 0) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    UpperStack (l :: 𝔴) = UpperStack 𝔴 := by
  simp [UpperStack, h]
private theorem active_sum_cons_of_ne_zero {l : LevelVector p m × PrimeFieldClosure p} (h : l.2 ≠ 0) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    UpperStack (l :: 𝔴) = l.1 + UpperStack 𝔴 := by
  simp [UpperStack, h]

private theorem shear_mul_weighted_shear_eq_tor (D : ℕ) (v w : LevelVector p m) {t : PrimeFieldClosure p} (h : t ≠ 0) :
    X.a (transvectionElem 0 v) * X.indicatorWeight 0 w D t =
      unitAction2 (((X.affineLineGrading v).tor p D (Units.mk0 _ h))⁻¹ * (X.affineLineGrading (v + w)).tor p D (Units.mk0 _ h)) *
        X.a (transvectionElem 0 (v + w)) := by
  have e := eq_mul_inv_of_mul_eq (X.action_mul_torus (transvectionElem 0 v) (X.coordGrading 0) D (Units.mk0 _ h)).symm
  have e' := eq_mul_inv_of_mul_eq (X.action_mul_torus (transvectionElem 0 (v + w)) (X.coordGrading 0) D (Units.mk0 _ h)).symm
  rw [limitSmul_shear] at e e'
  rw [indicatorWeight, dite_eq_right h, map_mul, map_inv, map_inv, e, e', transvectionElem_add, map_mul]
  group

theorem shear_smul_word_filtration (D : ℕ) (v : LevelVector p m) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.a (transvectionElem 0 v) • X.scale2 D 𝔴 = unitAction2 (X.energy D v 𝔴) • (X.affineLineGrading (v + UpperStack 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil => simp [scale2, levelProduct, UpperStack, energy, act_shear_span]
  | cons l 𝔴 ih =>
    have e : X.scale2 D (l :: 𝔴) = X.indicatorWeight 0 l.1 D l.2 • X.scale2 D 𝔴 := by
      simp only [scale2, levelProduct, List.map_cons, List.prod_cons, mul_smul]
    rw [e]
    by_cases h : l.2 = 0
    · rw [X.energy_cons_of_zero D v h, active_sum_cons_of_zero h, h, torusConjugate_zero, one_smul, ih]
    · rw [X.energy_cons_of_ne_zero D v h, active_sum_cons_of_ne_zero h, ← mul_smul, X.shear_mul_weighted_shear_eq_tor D v l.1 h, mul_smul, ih,
        ← mul_smul, ← map_mul, add_assoc]

private theorem word_filtration_eq_energy_smul (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.scale2 D 𝔴 = unitAction2 (X.energy D 0 𝔴) • (X.affineLineGrading (UpperStack 𝔴)).up := by
  simpa [transvectionElem_zero] using X.shear_smul_word_filtration D 0 𝔴

private theorem energy_commutes_over {𝒩 : Set (Condition p m)} {W : Condition p m} (hW : ∀ u ∈ W, toFamily2 (basisVector 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (LevelVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : LevelVector p m}
    (hWitness : v ∈ W) :
    X.CommutesOver 𝒩 (X.energy D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.CommutesOver 𝒩 ((X.affineLineGrading u).tor p D t).1 := fun u hu t => by
    rw [GradingRep.tor_val]; exact CommutesOver.subst_computed_inputs (N := X.affineLineGrading u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => rw [energy]; exact CommutesOver.one2
  | cons l 𝔴 ih =>
    have h' : ∀ l' ∈ 𝔴, l'.1 ∈ W := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 = 0
    · rw [X.energy_cons_of_zero D v hl]; exact ih h' hWitness
    · have hw : v + l.1 ∈ W := W.add_mem hWitness (h l List.mem_cons_self)
      rw [X.energy_cons_of_ne_zero D v hl]
      exact ((tor v hWitness _).inv2.mul (tor _ hw _)).mul (ih h' hw)

theorem word_filtration_over {𝒩 : Set (Condition p m)} {W : Condition p m} (hW : ∀ u ∈ W, toFamily2 (basisVector 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (LevelVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.scale2 D 𝔴) := by
  rw [word_filtration_eq_energy_smul]
  refine Over.scaleParameter (X.energy_commutes_over hW hH D h W.zero_mem)
    (Over.zeta (hW _ (list_sum_mem fun x hx => ?_)))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [W.zero_mem, h l hl]

section Support2
variable {π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m}

private theorem active_sum_map (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    UpperStack (𝔴.map fun l => (π l.1, l.2)) = π (UpperStack 𝔴) := by
  simp only [UpperStack, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by
    simp only [Function.comp_apply]; split_ifs <;> simp

private theorem energy_projection_limit (hπ : IsCentredProj π) (D : ℕ) (v : LevelVector p m) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    (X.projGrading hπ).IsUnitLimit (X.energy D v 𝔴) (X.energy D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => rw [List.map_nil, energy, energy]; exact .one2
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases hl : l.2 = 0
    · rw [X.energy_cons_of_zero D v hl, X.energy_cons_of_zero D (π v) (l := (π l.1, l.2)) hl]; exact ih v
    · rw [X.energy_cons_of_ne_zero D v hl, X.energy_cons_of_ne_zero D (π v) (l := (π l.1, l.2)) hl, ← map_add π v l.1]
      exact ((X.tor_proj hπ v D _).inv2.mul (X.tor_proj hπ (v + l.1) D _)).mul (ih (v + l.1))

private theorem word_filtration_projection_limit (hπ : IsCentredProj π) (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    (X.projGrading hπ).HasGradedFiltrationLimit (X.scale2 D 𝔴) (X.scale2 D (𝔴.map fun l => (π l.1, l.2))) := by
  have c := X.energy_projection_limit hπ D 0 𝔴
  rw [map_zero] at c
  rw [word_filtration_eq_energy_smul, word_filtration_eq_energy_smul, active_sum_map]
  exact .scaleParameter c.1 c.2 (X.up_proj hπ _)

private def indexWeightPairs (z : List ((LevelVector p m × (ι → PrimeFieldClosure p)) × ℕ)) : List (ℕ × (ι → PrimeFieldClosure p)) :=
  z.map fun q => (q.2, q.1.2)

private theorem copied_word_projection_limit (hπ : IsCentredProj π) {z : List ((LevelVector p m × (ι → PrimeFieldClosure p)) × ℕ)}
    (hz : ∀ q ∈ z, π (basisVector q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.projGrading hπ).HasGradedFiltrationLimit (X.orbitPoint (ofNatLevels p m (indexWeightPairs z)) D i) (X.orbitPoint (z.map Prod.fst) D i) := by
  have e : ((ofNatLevels p m (indexWeightPairs z)).at i).map (fun l => (π l.1, l.2)) =
      (IndexedLevelList.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [ofNatLevels, indexWeightPairs, IndexedLevelList.at, List.map_map]
    exact List.map_congr_left fun q hq => by simp [hz q hq]
  have c := X.word_filtration_projection_limit hπ D ((ofNatLevels p m (indexWeightPairs z)).at i)
  rw [e, X.tensorPow_erase] at c
  exact c
end Support2

private theorem copy_support_indices_ne_zero {z : List ((LevelVector p m × (ι → PrimeFieldClosure p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) :
    ∀ l ∈ indexWeightPairs z, l.1 ≠ 0 := fun l hl => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem packed_stages_of_word_perm {𝔴 levelList2 : IndexedLevelList p m ι} (h : 𝔴.Perm levelList2) : UniformGeometricApprox p (X.orbitPoint 𝔴) (X.orbitPoint levelList2) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_proj_list 𝔴
  obtain ⟨z', hzPrime, rfl⟩ := exists_perm_lift Prod.fst h z rfl
  have nodeEmbedding : ((indexWeightPairs z).map Prod.fst).Nodup := by simpa [indexWeightPairs, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.packed_of_perm nodeEmbedding (copy_support_indices_ne_zero fun q hq => (hz q hq).1) (hzPrime.map _)
  have hz' : ∀ q ∈ z', π (basisVector q.2) = q.1.1.erase 0 := fun q hq => (hz q (hzPrime.mem_iff.2 hq)).2
  exact ⟨c, hc.mono fun D hD i => GradingRep.controlled_approx_of_graded_limits (X.copied_word_projection_limit hπ (fun q hq => (hz q hq).2) D i)
    (X.copied_word_projection_limit hπ hz' D i) (hD i)⟩

theorem word_point_eventual_grading_bound (𝔴 : IndexedLevelList p m ι) : PrimeEventualFamily (X.coordGrading 0) p (X.orbitPoint 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_proj_list 𝔴
  have nodeEmbedding : ((indexWeightPairs z).map Prod.fst).Nodup := by simpa [indexWeightPairs, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.orbitPoint_controlled nodeEmbedding (copy_support_indices_ne_zero fun q hq => (hz q hq).1)
  have cp := X.copied_word_projection_limit hπ fun q hq => (hz q hq).2
  refine ⟨c, hc.mono fun D hD i f hf hper => ?_⟩
  have cf := X.app_proj hπ 0 f
  rw [map_zero, X.base_grading_zero] at cf
  exact GradingRep.is_eigen_of_graded_limits cf (cp D i) (cp D i) (hD i f hf hper)
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
