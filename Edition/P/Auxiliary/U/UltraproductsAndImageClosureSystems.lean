/- Reading edition
Defines ultrafilter limits of extended reals, builds ultraproducts of measured systems,
constructs the closure of images under a homomorphism, and embeds any measured system
densely and height-preservingly into a complete one.
-/

module

public import P.Auxiliary.S.SurjectiveTransferAndDenseExtension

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

theorem tendsto_ultrafilterLimit_of_bounded (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (exists_ultrafilter_limit 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem ultrafilterLimit_const (c : ℝ≥0∞) : exists_ultrafilter_limit 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto_ultrafilterLimit_of_bounded 𝒰 _) tendsto_const_nhds

theorem ultrafilterLimit_add (a b : I → ℝ≥0∞) : exists_ultrafilter_limit 𝒰 (fun i => a i + b i) = exists_ultrafilter_limit 𝒰 a + exists_ultrafilter_limit 𝒰 b :=
  tendsto_nhds_unique (tendsto_ultrafilterLimit_of_bounded 𝒰 _) ((tendsto_ultrafilterLimit_of_bounded 𝒰 a).add (tendsto_ultrafilterLimit_of_bounded 𝒰 b))

variable (M : I → MeasuredSystem.{u} R)

def ultraproductRel {ι : Type} [Fintype ι] (X Y : (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub ι) : ℝ≥0∞ :=
  exists_ultrafilter_limit 𝒰 fun i => (M i).rel (piComponent X i) (piComponent Y i)

section Comp
variable {N : I → SubmoduleModel.{u} R}

private theorem piComponent_eq_of_piSub {A : (SubmoduleModel.stack N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : piSub S = A) :
    piComponent A = S := by
  subst h; exact piComponent_piSub S

private theorem piComponent_mono2 {A B : (SubmoduleModel.stack N).Sub ι} (h : A ≤ B) : piComponent A ≤ piComponent B :=
  piSub_le_iff.1 (by rwa [piSub_piComponent, piSub_piComponent])

private theorem pi_component_inf (A B : (SubmoduleModel.stack N).Sub ι) : piComponent (A ⊓ B) = piComponent A ⊓ piComponent B :=
  piComponent_eq_of_piSub (by rw [piSub_inf, piSub_piComponent, piSub_piComponent])

private theorem pi_component_map_sup (t : Matrix κ ι R) (A : (SubmoduleModel.stack N).Sub ι) (B : (SubmoduleModel.stack N).Sub κ) :
    piComponent (A.map t ⊔ B) = fun i => (piComponent A i).map t ⊔ piComponent B i := by
  refine piComponent_eq_of_piSub ?_
  change piSub ((fun i => (piComponent A i).map t) ⊔ piComponent B) = _
  rw [piSub_sup, piSub_map, piSub_piComponent, piSub_piComponent]

private theorem pi_component_comap (t : Matrix κ ι R) (B : (SubmoduleModel.stack N).Sub κ) :
    piComponent (B.comap2 t) = fun i => (piComponent B i).comap2 t :=
  piComponent_eq_of_piSub (by rw [piSub_comap, piSub_piComponent])
end Comp

theorem ultraproductRel_piSub (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) :
    ultraproductRel 𝒰 M (piSub S) (piSub T) = exists_ultrafilter_limit 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [ultraproductRel, piComponent_piSub]

theorem isMeasuredSystem_pi : IsMeasuredSystem (SubmoduleModel.stack fun i => (M i).toSubmoduleModel) (ultraproductRel 𝒰 M) :=
  ⟨fun h => by simp only [ultraproductRel, fun i => (M i).rel_eq_zero_of_le (piComponent_mono2 h i), ultrafilterLimit_const],
    fun _ _ => by simp only [ultraproductRel, pi_component_inf, Pi.inf_apply, MeasuredSystem.rel_refl],
    fun h h' => by
      simp only [ultraproductRel, ← ultrafilterLimit_add, fun i => (M i).rel_add (piComponent_mono2 h i) (piComponent_mono2 h' i)],
    fun _ _ _ => by simp only [ultraproductRel, pi_component_map_sup, pi_component_comap, MeasuredSystem.rel_map]⟩

def ultraproduct : MeasuredSystem.{u} R := .of_dist_le2 _ (ultraproductRel 𝒰 M) (isMeasuredSystem_pi 𝒰 M)
end Ultra

section Closure
variable {M : SubmoduleModel.{u} R} {Q : MeasuredSystem.{u} R} (φ : M.Hom Q.toSubmoduleModel)

theorem isMeasuredSystem_comap : IsMeasuredSystem M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.rel_eq_zero_of_le (φ.mono h), fun _ _ => by simp only [Hom.app_inf, MeasuredSystem.rel_refl],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.app_sup, Hom.mapComm, Hom.comapComm, MeasuredSystem.rel_map]⟩

def isUltraproductFiltration (X : Q.toSubmoduleModel.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def imageClosureFamily (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], isUltraproductFiltration φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem mem_imageClosureFamily_iff [i : Fintype ι] {X : Q.toSubmoduleModel.Sub ι} : X.1 ∈ imageClosureFamily φ ι ↔ isUltraproductFiltration φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem app_mem_imageClosure (A : M.Sub ι) : isUltraproductFiltration φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem hom_comap_property : IsSubmoduleSystem R Q.W (imageClosureFamily φ) := by
  constructor
  · intro ι _
    exact (mem_imageClosureFamily_iff (X := ⊥)).2 (φ.app_bot (ι := ι) ▸ app_mem_imageClosure φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_imageClosureFamily_iff (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (tendsto_val_inf_apply ha hb).congr fun n => (φ.app_inf _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_imageClosureFamily_iff (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (tendsto_sup ha hb).congr fun n => (φ.app_sup _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (mem_imageClosureFamily_iff (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (tendsto_map2 t ha).congr fun n => (φ.mapComm t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (mem_imageClosureFamily_iff (X := Sub.comap2 t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).comap2 t, (tendsto_comap2 t hb).congr fun n => (φ.comapComm t _).symm⟩

def imageClosureSystem : SubmoduleModel.{u} R := .of_dist_le2 Q.W (imageClosureFamily φ) (hom_comap_property φ)

def imageClosureInclusion : (imageClosureSystem φ).Hom Q.toSubmoduleModel where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  mapComm _ _ := rfl
  comapComm _ _ := rfl

def toImageClosure : M.Hom (imageClosureSystem φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, mem_imageClosureFamily_iff.2 (app_mem_imageClosure φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  mapComm t A := Subtype.ext (congrArg Subtype.val (φ.mapComm t A) :)
  comapComm t A := Subtype.ext (congrArg Subtype.val (φ.comapComm t A) :)

def measuredImageClosure : MeasuredSystem.{u} R := .of_dist_le2 (imageClosureSystem φ) _ (isMeasuredSystem_comap (imageClosureInclusion φ))

theorem exists_approx_energy (X : (measuredImageClosure φ).toSubmoduleModel.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((imageClosureInclusion φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (mem_imageClosureFamily_iff (φ := φ) (X := (imageClosureInclusion φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

theorem cauchySeq_of_asymptotic {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

theorem complete_imageClosure_of_cauchy (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (measuredImageClosure φ).Complete2 := by
  refine complete_of_cauchy_seq_tendsto fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => exists_approx_energy φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have hPairTendsto : Tendsto (fun n => (φ.app ι (A n), (imageClosureInclusion φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have hImageCauchy : CauchySeq fun n => (imageClosureInclusion φ).app ι (X n) :=
    (cauchySeq_iff_rel_le (M := Q)).2 ((cauchySeq_iff_rel_le (M := measuredImageClosure φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (cauchySeq_of_asymptotic hImageCauchy hPairTendsto)
  exact ⟨⟨Y.1, (mem_imageClosureFamily_iff (X := Y)).2 ⟨A, hY⟩⟩,
    (tendsto_iff_rel_add_rel (M := measuredImageClosure φ)).2 ((tendsto_iff_rel_add_rel (M := Q)).1 (hY.congr_uniformity hPairTendsto))⟩
end Closure

def diagonal2 (𝒰 : Ultrafilter ℕ) (M : MeasuredSystem.{u} R) : M.toSubmoduleModel.Hom (ultraproduct 𝒰 fun _ => M).toSubmoduleModel :=
  Hom.piLift2 fun _ => Hom.id2 M.toSubmoduleModel

private theorem diagonal_app_eq_pi_sub (𝒰 : Ultrafilter ℕ) (M : MeasuredSystem.{u} R) (A : M.toSubmoduleModel.Sub ι) :
    (diagonal2 𝒰 M).app ι A = piSub fun _ => A :=
  Hom.piLift_app _ A

theorem rel_diagonal (𝒰 : Ultrafilter ℕ) (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub ι) :
    (ultraproduct 𝒰 fun _ => M).rel ((diagonal2 𝒰 M).app ι A) ((diagonal2 𝒰 M).app ι B) = M.rel A B := by
  change ultraproductRel 𝒰 (fun _ => M) _ _ = _
  rw [diagonal_app_eq_pi_sub, diagonal_app_eq_pi_sub, ultraproductRel_piSub, ultrafilterLimit_const]

theorem tendsto_diagonal_of_cauchySeq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : MeasuredSystem.{u} R}
    {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ultraproduct 𝒰 fun _ => M).toSubmoduleModel.Sub ι) (fun n => (diagonal2 𝒰 M).app ι (A n)) atTop
      (𝓝 (piSub A)) := by
  refine (tendsto_iff_rel_add_rel (M := ultraproduct 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := cauchySeq_iff_rel_le.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have hEventuallyGeK : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change ultraproductRel 𝒰 (fun _ => M) _ _ + ultraproductRel 𝒰 (fun _ => M) _ _ ≤ ε
  rw [diagonal_app_eq_pi_sub, ultraproductRel_piSub, ultraproductRel_piSub, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (tendsto_ultrafilterLimit_of_bounded 𝒰 _) (hEventuallyGeK.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (tendsto_ultrafilterLimit_of_bounded 𝒰 _) (hEventuallyGeK.mono fun i hi => hk i hi n hn))

theorem exists_strict_preserving_rel (M : MeasuredSystem.{u} R) : ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (measuredImageClosure (diagonal2 𝒰 M)).Complete2 := by
    refine complete_imageClosure_of_cauchy _ fun ι _ A hA => ⟨_, tendsto_diagonal_of_cauchySeq h𝒰 ?_⟩
    rw [cauchySeq_iff_rel_le] at hA ⊢
    simpa only [rel_diagonal] using hA
  obtain ⟨N, ψ, hs, hr⟩ := exists_surjective_strict_of_complete _ hc
  refine ⟨N, ψ.comp (toImageClosure (diagonal2 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := exists_approx_energy (diagonal2 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [edist_eq_rel_add_rel] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (rel_diagonal 𝒰 M A B)

end AuxiliaryTheory.MeasuredSystem2
