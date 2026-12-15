/- Reading edition
Equips the scalar-invariant submodule system with a scaled relative distance, proves limit
closure, strictness, and completeness for positive scaling factors, and packages a strict
measured system over integers.
-/

module
public import P.ZeroEstimates.S.ScalarInvariantSubmoduleSystem

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

attribute [local instance 2000] Pi.Function.module SubmoduleModel.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed2)
  {κ : Type} [Fintype κ]

def scalarInvariantRel (f : ℕ) {κ : Type} [Fintype κ] (A B : (scalarInvariantSystem ω T).Sub κ) : ℝ≥0∞ :=
  T.rel (embedScalarInvariant ω T κ A) (embedScalarInvariant ω T κ B) / f

theorem isMeasuredSystem_scalarInvariant (f : ℕ) : IsMeasuredSystem (scalarInvariantSystem ω T) (scalarInvariantRel ω T f) where
  rel_eq_zero_of_le h := by
    rw [scalarInvariantRel, T.rel_eq_zero_of_le ((embedScalarInvariant_le_iff ω T).mpr h), ENNReal.zero_div]
  rel_refl A B := by
    rw [scalarInvariantRel, scalarInvariantRel, embedScalarInvariant_inf, T.rel_refl]
  rel_add hCB hBA := by
    rw [scalarInvariantRel, scalarInvariantRel, scalarInvariantRel, T.rel_add ((embedScalarInvariant_le_iff ω T).mpr hCB) ((embedScalarInvariant_le_iff ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [scalarInvariantRel, scalarInvariantRel, embedScalarInvariant_sup, embedScalarInvariant_map, embedScalarInvariant_comap, regMap, regComap, T.rel_map]

def scalarInvariantMeasuredSystem (f : ℕ) : MeasuredSystem ℤ := MeasuredSystem.of_dist_le2 (scalarInvariantSystem ω T) (scalarInvariantRel ω T f) (isMeasuredSystem_scalarInvariant ω T f)

theorem stable_of_tendsto_rel_zero [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, IsScalarInvariant T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : IsScalarInvariant T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (zero_le)
  calc T.rel (regSmul T ω a S) S
      ≤ T.rel (regSmul T ω a S) (regSmul T ω a (A n)) + T.rel (regSmul T ω a (A n)) S :=
        MeasuredSystem.rel_triangle _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (regSmul T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (MeasuredSystem.rel_map_le _ _ _ _) (MeasuredSystem.rel_triangle _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.rel_eq_zero_of_le (hA n a), zero_add]

theorem rel_embedScalarInvariant_eq_mul {f : ℕ} (hf : 0 < f) (A B : (scalarInvariantSystem ω T).Sub κ) :
    T.rel (embedScalarInvariant ω T κ A) (embedScalarInvariant ω T κ B) = f * scalarInvariantRel ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

theorem le_of_scalarInvariantRel_eq_zero {f : ℕ} (hf : 0 < f) {A B : (scalarInvariantSystem ω T).Sub κ} (h : scalarInvariantRel ω T f A B = 0) : A ≤ B := by
  rw [scalarInvariantRel, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (embedScalarInvariant_le_iff ω T).mp (T.strict h)
  · exact absurd h (ENNReal.natCast_ne_top f)

theorem complete_scalarInvariantSystem {f : ℕ} (hf : 0 < f) : (scalarInvariantMeasuredSystem ω T f).Complete2 where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => embedScalarInvariant ω T κ (A n))
      (fun m n h => (embedScalarInvariant_le_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => rel_embedScalarInvariant_eq_mul ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (mem_range_embedScalarInvariant_iff ω T S).mpr (stable_of_tendsto_rel_zero ω T _
      (fun n => (mem_range_embedScalarInvariant_iff ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => embedScalarInvariant ω T κ (A n))
      (fun m n h => (embedScalarInvariant_le_iff ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => rel_embedScalarInvariant_eq_mul ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (mem_range_embedScalarInvariant_iff ω T S).mpr (stable_of_tendsto_rel_zero ω T _
      (fun n => (mem_range_embedScalarInvariant_iff ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this

def scalarInvariantStrictSystem (f : ℕ) (hf : 0 < f) : StrictMeasuredSystem.{0} ℤ where
  toMeasuredSystem := scalarInvariantMeasuredSystem ω T f
  strict h := le_of_scalarInvariantRel_eq_zero ω T hf h
  complete := complete_scalarInvariantSystem ω T hf

end ZeroEstimates.Field
