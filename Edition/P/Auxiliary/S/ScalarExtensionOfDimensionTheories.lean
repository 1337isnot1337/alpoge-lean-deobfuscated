/- Reading edition
Extends a dimension theory to a larger scalar ring by restricting scalars, proves the
extension stays measured and strictly complete, and deduces equivalences for
localizations, rational scalars and quotient rings.
-/

module

public import P.Auxiliary.A.ApproximationClosureDimensionTheory
import P.Auxiliary.R.RelativeSizeCalculusDimension
import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem arithmeticAction_algebraMap {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    act2 W (t.map (algebraMap R S)) x = act2 W t x := by
  ext k; simp [arithmeticAction_apply, algebraMap_smul]

section Over
variable (M : FiniteRankModel.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toSubmoduleModel.HasAdmissibleGraph (DistribSMul.toLinearMap R M.W s))

private def scalarEndomorphism (s : S) : M.toSubmoduleModel.endomorphismAlgebra := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem scalarEndomorphism_matrix_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (x : ι → M.W) : SubmoduleModel.endMatrixAction (t.map (scalarEndomorphism M h)) x = act2 M.W t x := by
  ext k; simp [SubmoduleModel.endMatrixAction_apply, arithmeticAction_apply, scalarEndomorphism]
private theorem restrictScalars_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (act2 M.W t)).restrictScalars R =
      (A.restrictScalars R).map (SubmoduleModel.endMatrixAction (t.map (scalarEndomorphism M h))) := by
  ext y; simp [Submodule.mem_map, scalarEndomorphism_matrix_action]
private theorem restrictScalars_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (act2 M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (SubmoduleModel.endMatrixAction (t.map (scalarEndomorphism M h))) := by
  ext y; simp [scalarEndomorphism_matrix_action]
include h in
theorem extended_isSubmoduleSystem : IsSubmoduleSystem S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa [Submodule.restrictScalars_inf] using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa [Submodule.restrictScalars_sup] using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (restrictScalars_map M h t A).symm ▸ SubmoduleModel.map_endMatrixAction_mem _ ⟨_, hA⟩
  closedUnderReindexing t B hB :=
    show _ ∈ M.D _ from (restrictScalars_comap M h t B).symm ▸ SubmoduleModel.comap_endMatrixAction_mem _ ⟨_, hB⟩

def extendedSubmoduleSystem : SubmoduleModel.{u} S := SubmoduleModel.of_dist_le2 M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (extended_isSubmoduleSystem M h)
def restrictSubmodule {ι : Type} (A : (extendedSubmoduleSystem M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem restrictSubmodule_sup {ι : Type} [Fintype ι] (A B : (extendedSubmoduleSystem M h).Sub ι) :
    restrictSubmodule M h (A ⊔ B) = restrictSubmodule M h A ⊔ restrictSubmodule M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem restrictSubmodule_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : (extendedSubmoduleSystem M h).Sub ι) :
    restrictSubmodule M h (A.map t) = (restrictSubmodule M h A).mapEndMatrix (t.map (scalarEndomorphism M h)) :=
  Subtype.ext (restrictScalars_map M h t A.1)
private theorem restrictSubmodule_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : (extendedSubmoduleSystem M h).Sub κ) :
    restrictSubmodule M h (B.comap2 t) = (restrictSubmodule M h B).comapEndMatrix (t.map (scalarEndomorphism M h)) :=
  Subtype.ext (restrictScalars_comap M h t B.1)

theorem extended_isMeasuredSystem : IsMeasuredSystem (extendedSubmoduleSystem M h) fun A B => M.rel (restrictSubmodule M h A) (restrictSubmodule M h B) where
  rel_eq_zero_of_le hAB := M.rel_eq_zero_of_le hAB
  rel_refl A B := M.rel_refl (restrictSubmodule M h A) (restrictSubmodule M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [restrictSubmodule_sup, restrictSubmodule_map, restrictSubmodule_comap]
    exact MeasuredSystem.rel_sup_map_end_matrix_eq_comap M.toMeasuredSystem _ _ _

private def ofScalarStable {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (extendedSubmoduleSystem M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem smul_mem_of_tendsto_rel {ι : Type} [Fintype ι] {A : ℕ → (extendedSubmoduleSystem M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (restrictSubmodule M h (A n)) B + M.rel B (restrictSubmodule M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := scalarEndomorphism M h s
  refine (show B.mapEnd f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (SubmoduleModel.Sub.mem_mapEnd.2 ⟨x, hx, rfl⟩)
  have hA : (restrictSubmodule M h (A n)).mapEnd f ≤ restrictSubmodule M h (A n) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hy
    exact (A n).1.smul_mem s hz
  have h1 : M.rel (B.mapEnd f) ((restrictSubmodule M h (A n)).mapEnd f) ≤ M.rel B (restrictSubmodule M h (A n)) := by
    rw [← MeasuredSystem.rel_sup_left M.toMeasuredSystem, MeasuredSystem.rel_sup_map_end_eq_comap M.toMeasuredSystem]
    exact MeasuredSystem.rel_anti_right M.toMeasuredSystem _ ((SubmoduleModel.Sub.gc_mapEnd_comapEnd f).le_u_l _)
  exact (MeasuredSystem.rel_triangle M.toMeasuredSystem _ ((restrictSubmodule M h (A n)).mapEnd f) _).trans
    ((add_le_add h1 (MeasuredSystem.rel_mono_left M.toMeasuredSystem hA _)).trans_eq (add_comm _ _))

theorem isStrictCompleteFinite_restrict :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (extendedSubmoduleSystem M h) (fun A B => M.rel (restrictSubmodule M h A) (restrictSubmodule M h B))
      (extended_isMeasuredSystem M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => restrictSubmodule M h (A n))
          hA hfin
        ⟨ofScalarStable M h B (smul_mem_of_tendsto_rel M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => restrictSubmodule M h (A n))
          hA hfin
        ⟨ofScalarStable M h B (smul_mem_of_tendsto_rel M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩ }
  fin := M.fin

def extendScalars2 : FiniteRankModel.{u} S := FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2 (extendedSubmoduleSystem M h)
  (fun A B => M.rel (restrictSubmodule M h A) (restrictSubmodule M h B)) (extended_isMeasuredSystem M h)) (isStrictCompleteFinite_restrict M h)
end Over

structure ScalarExtensionEquiv (M : FiniteRankModel.{u} R) (N : FiniteRankModel.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  hDimPreserved : ∀ ι [Fintype ι] A, size2 (app ι A) = size2 A
  mapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  comapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.comap2 t) = (app κ B).comap2 (t.map (algebraMap R S))
private theorem arithmeticAction_scalar_unit {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    act2 W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext; simp [arithmeticAction_apply]

section Fractions
variable (M : FiniteRankModel.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem eq_smul_iff_clear_denominator {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact (hq.smul_left_cancel).symm
private theorem scalar_map_admissible_of_fraction : M.toSubmoduleModel.HasAdmissibleGraph (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (act2 M.W (Matrix.of fun _ (i : Unit ⊕ Unit) => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.closedUnderReindexing _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, eq_smul_iff_clear_denominator hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [arithmeticAction_apply, neg_add_eq_zero]
  exact eq_comm
private theorem smul_mem_of_fraction {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by rw [algebraMap_smul, hw, smul_zero])
  have hk : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (q • 1 : Matrix ι ι R) ⊥ = ⊥ :=
    eq_bot_iff.2 fun y (hy : act2 M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [arithmeticAction_smul_apply, arithmeticAction_one_apply] at hy; exact funext fun i => hinj _ (congrFun hy i)
  have hle : A.map (q • 1 : Matrix ι ι R) ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
    exact A.1.smul_mem q hz
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [eq_of_le_of_dim_le hle (dim_map_of_comap_bot hk A).ge]; exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply] at hzx
  exact ((funext fun i => (eq_smul_iff_clear_denominator hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
private theorem exists_scalarExtension_of_fractions (M : FiniteRankModel.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : FiniteRankModel.{u} S, Nonempty (ScalarExtensionEquiv M N) := by
  have hd : ∀ s : S, M.toSubmoduleModel.HasAdmissibleGraph (DistribSMul.toLinearMap R M.W s) := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; scalar_map_admissible_of_fraction M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; smul_mem_of_fraction M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (extendScalars2 M hd).Sub ι := fun ι _ =>
      { toFun := fun A => ofScalarStable M hd A (hs A)
        invFun := restrictSubmodule M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨extendScalars2 M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (act2 M.W t) ↔ ∃ z ∈ A.1, act2 M.W (t.map (algebraMap R S)) z = y
    simp only [Submodule.mem_map, arithmeticAction_algebraMap]
  · show act2 M.W t y ∈ B.1 ↔ act2 M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [arithmeticAction_algebraMap]
private theorem algebraMap_bijective_of_comap_bot {M : FiniteRankModel.{u} R} {q : R}
    (h : SubmoduleModel.Sub.comap2 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a (ha : q • a = 0) => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (SubmoduleModel.Sub.comap2 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((arithmeticAction_scalar_unit q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [eq_of_le_of_dim_le le_top (dim_map_of_comap_bot h _).ge]; exact Submodule.mem_top
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [arithmeticAction_scalar_unit] using congrFun hy ()⟩

private theorem exists_scalarExtension_localization (M : FiniteRankModel.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, SubmoduleModel.Sub.comap2 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} S, Nonempty (ScalarExtensionEquiv M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb : IsUnit (algebraMap R (Module.End R M.W) q) :=
      (Module.End.isUnit_iff _).2 (algebraMap_bijective_of_comap_bot (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) (by rw [hb.unit_spec]; exact (g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine exists_scalarExtension_of_fractions M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

private theorem exists_scalarExtension_quotient (M : FiniteRankModel.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : SubmoduleModel.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} S, Nonempty (ScalarExtensionEquiv M N) := by
  have hQSmulZero : ∀ w : M.W, q • w = 0 := fun w => by
    have hw : (fun _ => q • w) ∈ (SubmoduleModel.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, arithmeticAction_scalar_unit q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have hKerLeKerG : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    refine RingHom.mem_ker.2 (LinearMap.ext fun w => ?_)
    simp [g, hQSmulZero]
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, hKerLeKerG⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]⟩
  refine exists_scalarExtension_of_fractions M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

theorem exists_scalarExtension_rat (M : FiniteRankModel.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → SubmoduleModel.Sub.comap2 (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} ℚ, Nonempty (ScalarExtensionEquiv M N) :=
  exists_scalarExtension_localization M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

theorem exists_scalarExtension_zmod (M : FiniteRankModel.{u} ℤ) (n : ℕ)
    (h : SubmoduleModel.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} (ZMod n), Nonempty (ScalarExtensionEquiv M N) :=
  exists_scalarExtension_quotient M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simpa using hr)) h
end FiniteRankModel

end AuxiliaryTheory
