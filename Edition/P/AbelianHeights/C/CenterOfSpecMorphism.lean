/- Reading edition
Computes sections pulled back along stalk and spectrum maps and shows that a morphism from
a local spectrum compatible with the generic point has a center inside the image.
-/

module
public import P.AbelianHeights.N.NeronCenterOfSmoothPlaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.neronLocalRingContained
open CategoryTheory AlgebraicGeometry

private lemma fromSpecStalk_appLE_eq_germ {X : Scheme} (x : X) (V : X.Opens) (hx : x ∈ V) (e)
    (t : Γ(X, V)) :
    (Scheme.ΓSpecIso (X.presheaf.stalk x)).hom ((X.fromSpecStalk x).appLE V ⊤ e t) =
      X.presheaf.germ V x hx t := by
  have H : (X.fromSpecStalk x).appLE V ⊤ e ≫ (Scheme.ΓSpecIso _).hom = X.presheaf.germ V x hx := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc,
      show (homOfLE le_top).op ≫ (homOfLE e).op = 𝟙 (Opposite.op (⊤ : (Spec (X.presheaf.stalk x)).Opens)) from rfl]
    simp
  exact congr($H t)

private lemma spec_map_comp_appLE_eq {X : Scheme} {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B)
    (h : Spec (.of A) ⟶ X) (U : X.Opens) (e e') (t : Γ(X, U)) :
    (Scheme.ΓSpecIso (.of B)).hom ((Spec.map (CommRingCat.ofHom ι) ≫ h).appLE U ⊤ e t) =
      ι ((Scheme.ΓSpecIso (.of A)).hom (h.appLE U ⊤ e' t)) := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ι)) h U ⊤ ⊤ e' le_rfl]
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ι)
  exact congr($this (h.appLE U ⊤ e' t))

public theorem center_from_spec_morphism : CenterFromSpecMorphism := by
  intro L R _ _ _ A 𝒩 O _ _ ι h hh
  refine ⟨h (IsLocalRing.closedPoint O), ?_⟩
  rintro _ ⟨U, hClosedMem, hUProp, s, rfl⟩
  have hU : ⊤ ≤ h ⁻¹ᵁ U := (IsLocalRing.closed_point_mem_iff.mp hClosedMem).ge
  refine ⟨(Scheme.ΓSpecIso (.of O)).hom (h.appLE U ⊤ hU s), ?_⟩
  have key : ∀ (f : Spec (.of A.functionField2) ⟶ 𝒩.left) (e : ⊤ ≤ f ⁻¹ᵁ U),
      f = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic2 →
      (Scheme.ΓSpecIso (.of A.functionField2)).hom (f.appLE U ⊤ e s) =
        A.toOver.left.germToFunctionField (𝒩.generic2 ⁻¹ᵁ U) (𝒩.generic2.app U s) := by
    rintro f e rfl
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
    exact fromSpecStalk_appLE_eq_germ _ _ _ _ _
  rw [← spec_map_comp_appLE_eq ι h U (fun _ _ => hU trivial) hU s]
  exact key _ _ hh

end ArithmeticCore.AbelianHeights2.Neron2.neronLocalRingContained
