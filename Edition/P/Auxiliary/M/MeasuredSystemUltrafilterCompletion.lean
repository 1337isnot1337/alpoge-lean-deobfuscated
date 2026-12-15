/- Reading edition
Constructs ultrafilter products and closures of homomorphism images, then uses the
diagonal map to obtain a dense relative-dimension-preserving map into a strict complete
system.
-/

module

public import P.Auxiliary.S.StrictQuotientsAndDenseExtensions

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u
open SubmoduleModel

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def exists_ultrafilter_limit (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto_ultrafilterLimit_of_bounded (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (exists_ultrafilter_limit 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem ultrafilterLimit_const (c : ℝ≥0∞) : exists_ultrafilter_limit 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_ultrafilterLimit_of_bounded 𝒰 _) tendsto_const_nhds

theorem ultrafilterLimit_add (a b : I → ℝ≥0∞) : exists_ultrafilter_limit 𝒰 (fun i => a i + b i) = exists_ultrafilter_limit 𝒰 a + exists_ultrafilter_limit 𝒰 b :=
  tendsto_nhds_unique (tendsto_ultrafilterLimit_of_bounded 𝒰 _) ((tendsto_ultrafilterLimit_of_bounded 𝒰 a).add (tendsto_ultrafilterLimit_of_bounded 𝒰 b))

variable (M : I → MeasuredSystem.{u} R)

def ultraproductRel {ι : Type} [Fintype ι] (X Y : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι) : ℝ≥0∞ :=
  exists_ultrafilter_limit 𝒰 fun i => (M i).rel (piComponent X i) (piComponent Y i)

theorem ultraproductRel_piSub (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) :
    ultraproductRel 𝒰 M (piSub S) (piSub T) = exists_ultrafilter_limit 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [ultraproductRel, piComponent_piSub, piComponent_piSub]

theorem rel_axioms_product : IsMeasuredSystem (SubmoduleModel.stack fun i => (M i).toSubmoduleModel) (ultraproductRel 𝒰 M) where
  rel_eq_zero_of_le {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [ultraproductRel_piSub, fun i => (M i).rel_eq_zero_of_le (piSub_le_iff.1 h i), ultrafilterLimit_const]
  rel_refl X Y := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [← piSub_inf, ultraproductRel_piSub, Pi.inf_apply, MeasuredSystem.rel_refl]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    obtain ⟨U, rfl⟩ := piSub_bijective.2 Z
    simp only [ultraproductRel_piSub, fun i => (M i).rel_add (piSub_le_iff.1 h i) (piSub_le_iff.1 h' i), ultrafilterLimit_add]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := piSub_bijective.2 X
    obtain ⟨T, rfl⟩ := piSub_bijective.2 Y
    simp only [← piSub_map, ← piSub_comap, ← piSub_sup, ultraproductRel_piSub, Pi.sup_apply, MeasuredSystem.rel_map]

def ultraproduct : MeasuredSystem.{u} R := .of_dist_le2 _ (ultraproductRel 𝒰 M) (rel_axioms_product 𝒰 M)
end Ultra

section Closure
variable {M : SubmoduleModel.{u} R} {Q : MeasuredSystem.{u} R} (φ : M.Hom Q.toSubmoduleModel)

theorem isMeasuredSystem_pullback : IsMeasuredSystem M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  rel_eq_zero_of_le h := Q.rel_eq_zero_of_le (φ.mono h)
  rel_refl A B := by rw [φ.app_inf, Q.rel_refl]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.app_sup, φ.mapCompat, φ.comapComm, Q.rel_map]

def isUltraproductFiltration (X : Q.toSubmoduleModel.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def imageClosureFamily (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], isUltraproductFiltration φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_imageClosureFamily_iff [i : Fintype ι] {X : Q.toSubmoduleModel.Sub ι} : X.1 ∈ imageClosureFamily φ ι ↔ isUltraproductFiltration φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem app_mem_imageClosure (A : M.Sub ι) : isUltraproductFiltration φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem isSubmoduleSystem_imageClosure : IsSubmoduleSystem R Q.W (imageClosureFamily φ) where
  bot_mem ι _ := (mem_imageClosureFamily_iff (X := ⊥)).2 (by simpa using app_mem_imageClosure φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_imageClosureFamily_iff (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_val_inf_apply hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (mem_imageClosureFamily_iff (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_sup hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_imageClosureFamily_iff (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.mapCompat] using tendsto_map2 t hA⟩
  comap_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (mem_imageClosureFamily_iff (X := Sub.comap2 t ⟨_, hX⟩)).2
      ⟨fun n => (A n).comap2 t, by simpa only [φ.comapComm] using tendsto_comap2 t hA⟩

def imageClosureSystem : SubmoduleModel.{u} R := .of_dist_le2 Q.W (imageClosureFamily φ) (isSubmoduleSystem_imageClosure φ)

def imageClosureInclusion : (imageClosureSystem φ).Hom Q.toSubmoduleModel where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  mapCompat _ _ := rfl
  comapComm _ _ := rfl

def toImageClosure : M.Hom (imageClosureSystem φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, mem_imageClosureFamily_iff.2 (app_mem_imageClosure φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  mapCompat t A := Subtype.ext (congrArg Subtype.val (φ.mapCompat t A) :)
  comapComm t A := Subtype.ext (congrArg Subtype.val (φ.comapComm t A) :)

def measuredImageClosure : MeasuredSystem.{u} R := .of_dist_le2 (imageClosureSystem φ) _ (isMeasuredSystem_pullback (imageClosureInclusion φ))

theorem exists_approx_energy (X : (measuredImageClosure φ).toSubmoduleModel.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((imageClosureInclusion φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (mem_imageClosureFamily_iff (X := (imageClosureInclusion φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchySeq_of_asymptotic {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem complete_imageClosure_of_cauchy (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (measuredImageClosure φ).Complete2 :=
  complete_of_cauchy_converges fun ι _ X hX => by
    choose A hA using fun n : ℕ => exists_approx_energy φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have controlled_approx_of_same_point : Tendsto (fun n => (φ.app ι (A n), (imageClosureInclusion φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (imageClosureInclusion φ).app ι (X n) := cauchySeq_iff_rel_le.2 (cauchySeq_iff_rel_le.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchySeq_of_asymptotic hX' controlled_approx_of_same_point)
    exact ⟨⟨Y.1, mem_imageClosureFamily_iff.2 ⟨A, hY⟩⟩, tendsto_iff_rel_add_rel.2 (tendsto_iff_rel_add_rel.1 (hY.congr_uniformity controlled_approx_of_same_point) :)⟩
end Closure

def diagonal2 (𝒰 : Ultrafilter ℕ) (M : MeasuredSystem.{u} R) : M.toSubmoduleModel.Hom (ultraproduct 𝒰 fun _ => M).toSubmoduleModel :=
  Hom.piLift2 fun _ => Hom.id2 M.toSubmoduleModel

theorem rel_diagonal (𝒰 : Ultrafilter ℕ) (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub ι) :
    (ultraproduct 𝒰 fun _ => M).rel ((diagonal2 𝒰 M).app ι A) ((diagonal2 𝒰 M).app ι B) = M.rel A B :=
  (ultraproductRel_piSub 𝒰 (fun _ => M) _ _).trans (ultrafilterLimit_const 𝒰 _)

theorem tendsto_diagonal_of_cauchySeq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : MeasuredSystem.{u} R}
    {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ultraproduct 𝒰 fun _ => M).toSubmoduleModel.Sub ι) (fun n => (diagonal2 𝒰 M).app ι (A n)) atTop
      (𝓝 (piSub A)) := by
  refine tendsto_iff_rel_add_rel.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (ultraproductRel_piSub 𝒰 (fun _ => M) _ _) (ultraproductRel_piSub 𝒰 (fun _ => M) _ _)).trans
    (ultrafilterLimit_add 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto_ultrafilterLimit_of_bounded 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem exists_strict_preserving_rel (M : MeasuredSystem.{u} R) : ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := diagonal2 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := exists_surjective_strict_of_complete (measuredImageClosure δ) <| complete_imageClosure_of_cauchy δ fun ι _ A hA =>
    ⟨_, tendsto_diagonal_of_cauchySeq Nat.hyperfilter_le_atTop (by simpa only [cauchySeq_iff_rel_le, δ, rel_diagonal] using hA)⟩
  refine ⟨N, φ.comp (toImageClosure δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (rel_diagonal _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := exists_approx_energy δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end AuxiliaryTheory.MeasuredSystem2
