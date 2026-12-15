/- Reading edition
Proves that two inductive center conditions persist under open immersions by transporting
support inclusions, local ideal equalities and recursive conditions on smooth divisors.
-/

import Mathlib
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.InductiveCenterConditions

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

noncomputable def comapSubschemeMap {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    (D.comap f).subscheme ⟶ D.subscheme :=
  Scheme.IdealSheafData.subschemeMap (D.comap f) D f (D.le_map_comap f)

theorem comap_subscheme_comm {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    comapSubschemeMap f D ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  simp [comapSubschemeMap]

theorem comap_subscheme_comm_assoc2 {V W T : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData)
    (g : W ⟶ T) :
    comapSubschemeMap f D ≫ D.subschemeι ≫ g = (D.comap f).subschemeι ≫ f ≫ g := by
  rw [← Category.assoc, comap_subscheme_comm, Category.assoc]

structure OpenImmersionCompatibility (k : Type u) [Field k] : Prop where
  openImmersionIdeal :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (J : W.IdealSheafData),
      SupportContainsNoComponent J → SupportContainsNoComponent (J.comap f)
  openImmersionComap :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (D : W.IdealSheafData),
      IsOpenImmersion (comapSubschemeMap f D)
  openImmersionCompat :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
      (p : W ⟶ Spec (CommRingCat.of k)) (D : W.IdealSheafData),
      IsSmoothEffectiveCartierDivisor p D → IsSmoothEffectiveCartierDivisor (f ≫ p) (D.comap f)

private theorem support_comap_eq_preimage {V W : Scheme.{u}} (f : V ⟶ W) (Z : W.IdealSheafData) :
    ((Z.comap f).support : Set ↥V) = ⇑f.base ⁻¹' ((Z.support : Set ↥W)) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

private theorem preimage_comp_base {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (S : Set ↥C) :
    ⇑(a ≫ b).base ⁻¹' S = ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) := by
  ext w
  exact Iff.rfl

private theorem preimage_eq_of_comm_square {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (e : a ≫ b = c ≫ d) (S : Set ↥D) :
    ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) = ⇑c.base ⁻¹' (⇑d.base ⁻¹' S) := by
  rw [← preimage_comp_base, ← preimage_comp_base, e]

private theorem center_cert_congr {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : A.IdealSheafData} {m : ℕ}
    {locusOne locusTwo : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : CenterCondition A p₁ I₁ m locusOne Z₁) (hp : p₁ = p₂) (hI : I₁ = I₂) (hM : locusOne = locusTwo)
    (hDataZ : Z₁ = Z₂) : CenterCondition A p₂ I₂ m locusTwo Z₂ := by
  subst hp; subst hI; subst hM; subst hDataZ; exact h

private theorem residual_cert_congr {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {N₁ N₂ : A.IdealSheafData} {μ : ℕ}
    {locusOne locusTwo : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : AuxiliaryCenterCondition A p₁ N₁ μ locusOne Z₁) (hp : p₁ = p₂) (hN : N₁ = N₂) (hM : locusOne = locusTwo)
    (hDataZ : Z₁ = Z₂) : AuxiliaryCenterCondition A p₂ N₂ μ locusTwo Z₂ := by
  subst hp; subst hN; subst hM; subst hDataZ; exact h

private def CenterCertOnOpens {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    CenterCondition V (f ≫ p) (I.comap f) m (⇑f.base ⁻¹' Mem) (Z.comap f)

private def ResidualCertOnOpens {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    AuxiliaryCenterCondition V (f ≫ p) (N.comap f) μ (⇑f.base ⁻¹' Mem) (Z.comap f)

private theorem center_on_opens_of_support_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    CenterCertOnOpens W p I m Mem Z := by
  intro V f _hf
  refine CenterCondition.basic2 ?_
  rw [support_comap_eq_preimage]
  exact Set.preimage_mono h

private theorem residual_on_opens_of_support_subset {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    ResidualCertOnOpens W p N μ Mem Z := by
  intro V f _hf
  refine AuxiliaryCenterCondition.basic2 ?_
  rw [support_comap_eq_preimage]
  exact Set.preimage_mono h

private theorem center_on_opens_of_two_le {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : 2 ≤ m) : CenterCertOnOpens W p I m Mem Z := by
  intro V f _hf
  exact CenterCondition.exists_cubic_dominant hm

private theorem residual_on_opens_of_two_le {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hMultLe3 : 2 ≤ μ) : ResidualCertOnOpens W p N μ Mem Z := by
  intro V f _hf
  exact AuxiliaryCenterCondition.exists_cubic_dominant hMultLe3

private theorem center_on_opens_of_factorization {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : ((M.support : Set ↥W)) ⊆ Mem) (hMultLe3 : m ≤ μ)
    (hDataZ : ((Z.support : Set ↥W)) ⊆ orderLocus N μ) (ih : ResidualCertOnOpens W p N μ Mem Z) :
    CenterCertOnOpens W p I m Mem Z := by
  intro V f hf
  refine CenterCondition.decompose2 (M.comap f) (N.comap f) μ ?_ ?_ hMultLe3 ?_ (ih V f hf)
  · rw [hI, Scheme.IdealSheafData.comap_mul]
  · rw [support_comap_eq_preimage]
    exact Set.preimage_mono hM
  · rw [support_comap_eq_preimage]
    intro y hy
    rw [mem_order_locus_iff]
    exact le_trans ((mem_order_locus_iff N μ (f.base y)).mp (hDataZ hy))
      (order_at_le_order_at_comap f N y)

private theorem center_on_opens_of_local {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      CenterCertOnOpens (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    CenterCertOnOpens W p I m Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [support_comap_eq_preimage] at h1
    exact h1
  refine CenterCondition.localize (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine center_cert_congr (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact preimage_eq_of_comm_square e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem residual_on_opens_of_local {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ResidualCertOnOpens (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    ResidualCertOnOpens W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [support_comap_eq_preimage] at h1
    exact h1
  refine AuxiliaryCenterCondition.ofLocal (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine residual_cert_congr (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact preimage_eq_of_comm_square e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem smooth_divisor_comap_restrict {k : Type u} [Field k] (hSmoothEtale : OpenImmersionCompatibility k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (OperatorModel : U'.toScheme.IdealSheafData)
    (h : IsSmoothEffectiveCartierDivisor (U'.ι ≫ p) OperatorModel) :
    IsSmoothEffectiveCartierDivisor ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)) (OperatorModel.comap (f ∣_ U')) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have h2 := hSmoothEtale.openImmersionCompat (f ∣_ U') (U'.ι ≫ p) OperatorModel h
  have hRestrictComp : (f ∣_ U') ≫ (U'.ι ≫ p) = (f ⁻¹ᵁ U').ι ≫ (f ≫ p) := by
    rw [← Category.assoc, e1, Category.assoc]
  rwa [hRestrictComp] at h2

private theorem support_subset_comap_restrict {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (OperatorModel : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : ((K.comap U'.ι).support : Set ↥U'.toScheme) ⊆ ((OperatorModel.support : Set ↥U'.toScheme))) :
    ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme)) ⊆
      (((OperatorModel.comap (f ∣_ U')).support : Set ↥(f ⁻¹ᵁ U').toScheme)) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have hComapComp2 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [hComapComp2, support_comap_eq_preimage (f ∣_ U') (K.comap U'.ι), support_comap_eq_preimage (f ∣_ U') OperatorModel]
  exact Set.preimage_mono h

private theorem is_open_support_comap_subscheme {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (OperatorModel : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : IsOpen (⇑OperatorModel.subschemeι.base ⁻¹'
      (((K.comap U'.ι).support : Set ↥U'.toScheme)))) :
    IsOpen (⇑(OperatorModel.comap (f ∣_ U')).subschemeι.base ⁻¹'
      ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme))) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have hComapComp2 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [hComapComp2, support_comap_eq_preimage (f ∣_ U') (K.comap U'.ι),
    preimage_eq_of_comm_square (comap_subscheme_comm (f ∣_ U') OperatorModel).symm
      (((K.comap U'.ι).support : Set ↥U'.toScheme))]
  exact h.preimage (comapSubschemeMap (f ∣_ U') OperatorModel).base.hom.continuous

private theorem no_component_comap_subscheme {k : Type u} [Field k] (hSmoothEtale : OpenImmersionCompatibility k)
    {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (U' : W.Opens)
    (OperatorModel : U'.toScheme.IdealSheafData) (localIdeal : OperatorModel.subscheme.IdealSheafData)
    (h : SupportContainsNoComponent localIdeal) :
    SupportContainsNoComponent (localIdeal.comap (comapSubschemeMap (f ∣_ U') OperatorModel)) := by
  have : IsOpenImmersion (comapSubschemeMap (f ∣_ U') OperatorModel) :=
    hSmoothEtale.openImmersionComap (f ∣_ U') OperatorModel
  exact hSmoothEtale.openImmersionIdeal (comapSubschemeMap (f ∣_ U') OperatorModel) localIdeal h

private theorem local_eq_comap_outside_locus {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (OperatorModel : U'.toScheme.IdealSheafData) (N : W.IdealSheafData) (Mem : Set ↥W)
    (localIdeal : OperatorModel.subscheme.IdealSheafData)
    (h : ∀ x : ↥OperatorModel.subscheme, (OperatorModel.subschemeι ≫ U'.ι).base x ∉ Mem →
      ∃ V₀ : OperatorModel.subscheme.Opens, x ∈ V₀ ∧
        localIdeal.comap V₀.ι = ((N.comap U'.ι).comap OperatorModel.subschemeι).comap V₀.ι)
    (x : ↥(OperatorModel.comap (f ∣_ U')).subscheme)
    (hx : ((OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x ∉ ⇑f.base ⁻¹' Mem) :
    ∃ V₁ : (OperatorModel.comap (f ∣_ U')).subscheme.Opens, x ∈ V₁ ∧
      (localIdeal.comap (comapSubschemeMap (f ∣_ U') OperatorModel)).comap V₁.ι =
        (((N.comap f).comap (f ⁻¹ᵁ U').ι).comap
          (OperatorModel.comap (f ∣_ U')).subschemeι).comap V₁.ι := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : comapSubschemeMap (f ∣_ U') OperatorModel ≫ OperatorModel.subschemeι
      = (OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_subscheme_comm ..
  have hSquareComm : comapSubschemeMap (f ∣_ U') OperatorModel ≫ OperatorModel.subschemeι ≫ U'.ι
      = (OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have hBaseEq : (OperatorModel.subschemeι ≫ U'.ι).base ((comapSubschemeMap (f ∣_ U') OperatorModel).base x)
      = f.base (((OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) :=
    congrArg (fun t : (OperatorModel.comap (f ∣_ U')).subscheme ⟶ W => t.base x) hSquareComm
  have hx' : (OperatorModel.subschemeι ≫ U'.ι).base ((comapSubschemeMap (f ∣_ U') OperatorModel).base x) ∉ Mem := by
    intro hmem
    apply hx
    show f.base (((OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) ∈ Mem
    rw [← hBaseEq]
    exact hmem
  obtain ⟨V₀, hxMemVZero, hVZeroSpec⟩ := h _ hx'
  refine ⟨(comapSubschemeMap (f ∣_ U') OperatorModel) ⁻¹ᵁ V₀, hxMemVZero, ?_⟩
  have hc := congrArg (fun K => Scheme.IdealSheafData.comap K
      ((comapSubschemeMap (f ∣_ U') OperatorModel) ∣_ V₀)) hVZeroSpec
  have hRestrictComp2 : ((comapSubschemeMap (f ∣_ U') OperatorModel) ⁻¹ᵁ V₀).ι ≫ comapSubschemeMap (f ∣_ U') OperatorModel
      = ((comapSubschemeMap (f ∣_ U') OperatorModel) ∣_ V₀) ≫ V₀.ι := (morphismRestrict_ι ..).symm
  have hRestrictSubscheme : ((comapSubschemeMap (f ∣_ U') OperatorModel) ⁻¹ᵁ V₀).ι ≫ (OperatorModel.comap (f ∣_ U')).subschemeι ≫
        (f ⁻¹ᵁ U').ι ≫ f
      = ((comapSubschemeMap (f ∣_ U') OperatorModel) ∣_ V₀) ≫ V₀.ι ≫ OperatorModel.subschemeι ≫ U'.ι := by
    rw [← hSquareComm, ← Category.assoc, hRestrictComp2, Category.assoc]
  simp only [← Scheme.IdealSheafData.comap_comp] at hc ⊢
  rw [hRestrictComp2, hRestrictSubscheme]
  exact hc

private theorem center_cert_on_pulled_back_divisor {k : Type u} [Field k] (hSmoothEtale : OpenImmersionCompatibility k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (OperatorModel : U'.toScheme.IdealSheafData) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (localIdeal : OperatorModel.subscheme.IdealSheafData)
    (h : CenterCertOnOpens OperatorModel.subscheme (OperatorModel.subschemeι ≫ (U'.ι ≫ p)) localIdeal μ
      (⇑(OperatorModel.subschemeι ≫ U'.ι).base ⁻¹' Mem) ((Z.comap U'.ι).comap OperatorModel.subschemeι)) :
    CenterCondition (OperatorModel.comap (f ∣_ U')).subscheme
      ((OperatorModel.comap (f ∣_ U')).subschemeι ≫ ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)))
      (localIdeal.comap (comapSubschemeMap (f ∣_ U') OperatorModel)) μ
      (⇑((OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base ⁻¹' (⇑f.base ⁻¹' Mem))
      (((Z.comap f).comap (f ⁻¹ᵁ U').ι).comap (OperatorModel.comap (f ∣_ U')).subschemeι) := by
  have hq : IsOpenImmersion (comapSubschemeMap (f ∣_ U') OperatorModel) :=
    hSmoothEtale.openImmersionComap (f ∣_ U') OperatorModel
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : comapSubschemeMap (f ∣_ U') OperatorModel ≫ OperatorModel.subschemeι
      = (OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_subscheme_comm ..
  have hSquareComm : comapSubschemeMap (f ∣_ U') OperatorModel ≫ OperatorModel.subschemeι ≫ U'.ι
      = (OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have hCompEq : comapSubschemeMap (f ∣_ U') OperatorModel ≫ (OperatorModel.subschemeι ≫ U'.ι)
      = ((OperatorModel.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι) ≫ f := by
    rw [Category.assoc]; exact hSquareComm
  refine center_cert_congr (h _ (comapSubschemeMap (f ∣_ U') OperatorModel) hq) ?_ rfl ?_ ?_
  · have h5 := congrArg (fun t : (OperatorModel.comap (f ∣_ U')).subscheme ⟶ W => t ≫ p) hSquareComm
    simpa only [Category.assoc] using h5
  · exact preimage_eq_of_comm_square hCompEq Mem
  · simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hSquareComm]

private theorem residual_on_opens_of_divisors {k : Type u} [Field k] (hSmoothEtale : OpenImmersionCompatibility k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), IsSmoothEffectiveCartierDivisor ((U z hz).ι ≫ p) (H z hz))
    (hSupportSub4 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (hSubset56 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (hNone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
    (hSome : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
      J z hz = some localIdeal → SupportContainsNoComponent localIdeal)
    (hJLocal : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
      J z hz = some localIdeal → ∀ x : ↥(H z hz).subscheme,
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V₀ : (H z hz).subscheme.Opens, x ∈ V₀ ∧
          localIdeal.comap V₀.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V₀.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
      J z hz = some localIdeal →
      CenterCertOnOpens (H z hz).subscheme ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) localIdeal μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    ResidualCertOnOpens W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [support_comap_eq_preimage] at h1
    exact h1
  refine AuxiliaryCenterCondition.descend5 (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _)
    (fun y hy => (H (f.base y) (hsup y hy)).comap (f ∣_ U (f.base y) (hsup y hy)))
    (fun y hy => smooth_divisor_comap_restrict hSmoothEtale f (U (f.base y) (hsup y hy))
      (H (f.base y) (hsup y hy)) (hH _ _))
    (fun y hy => support_subset_comap_restrict f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N
      (hSupportSub4 _ _))
    (fun y hy => support_subset_comap_restrict f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (hSubset56 _ _))
    (fun y hy => (J (f.base y) (hsup y hy)).map (fun localIdeal =>
      localIdeal.comap (comapSubschemeMap (f ∣_ U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)))))
    ?_ ?_ ?_ ?_
  · intro y hy hnone
    have hJNone : J (f.base y) (hsup y hy) = none := by
      cases hIndexJ : J (f.base y) (hsup y hy) with
      | none => rfl
      | some localIdeal =>
          rw [hIndexJ] at hnone
          simp at hnone
    exact is_open_support_comap_subscheme f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (hNone _ _ hJNone)
  · intro y hy assignedIndex hsome
    cases hIndexJ : J (f.base y) (hsup y hy) with
    | none =>
        rw [hIndexJ] at hsome
        simp at hsome
    | some localIdeal =>
        rw [hIndexJ] at hsome
        have hComapEq7 : localIdeal.comap (comapSubschemeMap (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = assignedIndex := Option.some.inj hsome
        subst hComapEq7
        exact no_component_comap_subscheme hSmoothEtale f (U (f.base y) (hsup y hy))
          (H (f.base y) (hsup y hy)) localIdeal (hSome _ _ localIdeal hIndexJ)
  · intro y hy assignedIndex hsome x hx
    cases hIndexJ : J (f.base y) (hsup y hy) with
    | none =>
        rw [hIndexJ] at hsome
        simp at hsome
    | some localIdeal =>
        rw [hIndexJ] at hsome
        have hComapEq7 : localIdeal.comap (comapSubschemeMap (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = assignedIndex := Option.some.inj hsome
        subst hComapEq7
        exact local_eq_comap_outside_locus f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N Mem localIdeal
          (hJLocal _ _ localIdeal hIndexJ) x hx
  · intro y hy assignedIndex hsome
    cases hIndexJ : J (f.base y) (hsup y hy) with
    | none =>
        rw [hIndexJ] at hsome
        simp at hsome
    | some localIdeal =>
        rw [hIndexJ] at hsome
        have hComapEq7 : localIdeal.comap (comapSubschemeMap (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = assignedIndex := Option.some.inj hsome
        subst hComapEq7
        exact center_cert_on_pulled_back_divisor hSmoothEtale f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z μ Mem
          localIdeal (ih _ _ localIdeal hIndexJ)

private theorem center_cert_on_opens {k : Type u} [Field k] (hSmoothEtale : OpenImmersionCompatibility k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z) :
    CenterCertOnOpens W p I m Mem Z :=
  CenterCondition.rec (motive_1 := fun W p I m Mem Z _ => CenterCertOnOpens W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => ResidualCertOnOpens W p N μ Mem Z)
    (fun h => center_on_opens_of_support_subset h)
    (fun hm => center_on_opens_of_two_le hm)
    (fun M N μ hI hM hMultLe3 hDataZ _ ih => center_on_opens_of_factorization M N μ hI hM hMultLe3 hDataZ ih)
    (fun U hU _ ih => center_on_opens_of_local U hU ih)
    (fun h => residual_on_opens_of_support_subset h)
    (fun hMultLe3 => residual_on_opens_of_two_le hMultLe3)
    (fun U hU _ ih => residual_on_opens_of_local U hU ih)
    (fun U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal _ ih =>
      residual_on_opens_of_divisors hSmoothEtale U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal ih)
    h

private theorem residual_cert_on_opens {k : Type u} [Field k] (hSmoothEtale : OpenImmersionCompatibility k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    ResidualCertOnOpens W p N μ Mem Z :=
  AuxiliaryCenterCondition.rec (motive_1 := fun W p I m Mem Z _ => CenterCertOnOpens W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => ResidualCertOnOpens W p N μ Mem Z)
    (fun h => center_on_opens_of_support_subset h)
    (fun hm => center_on_opens_of_two_le hm)
    (fun M N μ hI hM hMultLe3 hDataZ _ ih => center_on_opens_of_factorization M N μ hI hM hMultLe3 hDataZ ih)
    (fun U hU _ ih => center_on_opens_of_local U hU ih)
    (fun h => residual_on_opens_of_support_subset h)
    (fun hMultLe3 => residual_on_opens_of_two_le hMultLe3)
    (fun U hU _ ih => residual_on_opens_of_local U hU ih)
    (fun U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal _ ih =>
      residual_on_opens_of_divisors hSmoothEtale U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal ih)
    h

theorem CenterCondition.comap_of_open_immersion {k : Type u} [Field k]
    (hSmoothEtale : OpenImmersionCompatibility k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    CenterCondition V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  center_cert_on_opens hSmoothEtale h V f inferInstance

theorem AuxiliaryCenterCondition.comap_of_open_immersion {k : Type u} [Field k]
    (hSmoothEtale : OpenImmersionCompatibility k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxiliaryCenterCondition W p N μ Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    AuxiliaryCenterCondition V (f ≫ p) (N.comap f) μ (f.base ⁻¹' Mem) (Z.comap f) :=
  residual_cert_on_opens hSmoothEtale h V f inferInstance

theorem CenterCondition.restrict2 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : CenterCondition W p I m Mem Z)
    (hSmoothEtale : OpenImmersionCompatibility k) (U : W.Opens) :
    CenterCondition U.toScheme (U.ι ≫ p) (I.comap U.ι) m (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.comap_of_open_immersion hSmoothEtale U.ι

theorem AuxiliaryCenterCondition.restrict2 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxiliaryCenterCondition W p N μ Mem Z)
    (hSmoothEtale : OpenImmersionCompatibility k) (U : W.Opens) :
    AuxiliaryCenterCondition U.toScheme (U.ι ≫ p) (N.comap U.ι) μ (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.comap_of_open_immersion hSmoothEtale U.ι

end SchemeGeometry
