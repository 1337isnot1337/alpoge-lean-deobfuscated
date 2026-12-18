/- Reading edition
Reduces containment of affine coordinate ring images to finitely many generators, defines
the kernel subring of a derivation, and derives a valuation bound.
-/

import P.Arithmetic.S.SpecializationValueCalculus

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly
open FrameCrossProducts

namespace AffineDerivativeBounds

theorem finite_pairs {X : Scheme.{0}} (b : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType b] (O : X.Opens) (h : IsAffineOpen O)
    {L : Type} [Field L] (ρ : Γ(X, O) →+* L) : ∃ s : Finset Γ(X, O), ∀ C : Subring L, (∀ q : ℚ, (q : L) ∈ C) →
      (∀ x ∈ s, ρ x ∈ C) → ∀ x, ρ x ∈ C := by
  have f : (b.appLE ⊤ O le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType b inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨O, h⟩ le_top
  let _ := (b.appLE ⊤ O le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := f.out
  refine ⟨s, fun C hq hC x => ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of ℚ), ⊤) (s : Set Γ(X, O)) := hs.ge trivial
  induction hx using Algebra.adjoin_induction with
  | mem x m => exact hC x m
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective r
    have := eq_ratCast ((ρ.comp (algebraMap Γ(Spec (.of ℚ), ⊤) Γ(X, O))).comp
      (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.toRingHom) q
    exact (show ρ _ = _ from this) ▸ hq q
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q

def constantSubring {K L : Type} [Field K] [Field L] [Algebra K L] (d : Derivation K L L) : Subring L where
  carrier := {x | d x = 0}
  mul_mem' p q := by simp_all
  one_mem' := by simp
  add_mem' p q := by simp_all
  zero_mem' := by simp
  neg_mem' p := by simp_all

end AffineDerivativeBounds

theorem valuation_gradient_bound_of_gamma (h : HypWithLogBound) : LocallyBoundedDerivativeSize := by
  classical
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.existsGamma K L Φ d S
  obtain ⟨y, n⟩ := centre2 S hU
  obtain ⟨T, hT, hTAux⟩ := (g y n.1).2.2.2
  have co := (pointed_family_compatibility Φ.toPointedFamily2).2.1
  have ul := copy_family_assembly.localEquation Φ.X
  have ev : ∀ᶠ z in nhds y, IsUnitAt2 z (Φ.chartRatio y / Φ.chartRatio z) ∧ ∀ f ∈ T, f ∈ localRing2 z :=
    (co y).and ((eventually_all_finset T).2 fun f m => (ul.1 f).1.mem_nhds (hT f m))
  obtain ⟨_, ⟨O, hOAffine, rfl⟩, hxMem2, sub⟩ := Φ.X.isBasis_affineOpens.mem_nhds_iff.1 ev
  have hGenericMem : genericPoint Φ.X ∈ O := ((genericPoint_spec Φ.X).specializes (Set.mem_univ _)).mem_open O.2 hxMem2
  have hPointMem := n.1.mem_open O.2 hxMem2
  obtain ⟨ρ, hρ⟩ := hom O hGenericMem hPointMem
  obtain ⟨s, hs⟩ := AffineDerivativeBounds.finite_pairs (Φ.π ≫ Φ.b) O hOAffine ρ
  obtain ⟨-, sec, fr⟩ := copy_family_assembly.sections' ℚ Φ.X (Φ.π ≫ Φ.b) O hGenericMem
  have reg := fun a z m => (ul.2.2 O hGenericMem a z m).1
  refine ⟨s.image ρ, γ y, ?_, ?_, fun U' r m => ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    exact mem_of_support_monomials_mem2 (n.2 _ (reg a y hxMem2)) (hρ a)
  · by_contra! z
    have all : ∀ a, d (ρ a) = 0 := hs (AffineDerivativeBounds.constantSubring d) (fun q => by
      rw [← map_ratCast (algebraMap K L)]; exact d.map_algebraMap _) fun x m => z _ (Finset.mem_image_of_mem _ m)
    obtain ⟨f, hfMem21, e, sl, hCoeffSpec⟩ := exists_wittWeight_unit S
    obtain ⟨f', hf⟩ := ex hfMem21
    obtain ⟨e', he⟩ := ex hCoeffSpec.2.1
    obtain ⟨_, ⟨_, a, rfl⟩, a0, hIsFormula, _, b, hbEq⟩ := (fr hOAffine).1 _ hPointMem f hfMem21
    have hRhoSat := (ne_zero_iff_isUnitAt3 (hρ a)).2 ⟨a0, reg a _ hPointMem, hIsFormula⟩
    have := all b
    rw [hasValueAt_unique3 (hρ b) (hbEq ▸ mul (hρ a) hf), d.leibniz, all, smul_zero, add_zero, smul_eq_mul] at this
    have k := (g _ specializes_rfl).2.2.1 f e f' e' sl hf he
    rw [(mul_eq_zero.1 this).resolve_left hRhoSat, zero_pow Φ.pos.ne'] at k
    exact pow_ne_zero _ (mul_ne_zero ((ne_zero_iff_isUnitAt3 he).2 hCoeffSpec) (g _ specializes_rfl).1) k.symm
  · have val : ∀ f, (∀ z ∈ O, f ∈ localRing2 z) → ∃ w ∈ U', HasValueAt S.q f w := fun f hf => by
      obtain ⟨_, a, rfl⟩ := (sec f).2 hf
      exact ⟨ρ a, hs U'.toSubring r (fun x hxMem => m _ (Finset.mem_image_of_mem _ hxMem)) a, hρ a⟩
    refine ⟨hTAux U' fun f hfMem21 => val f fun z hzMem25 => (sub hzMem25).2 f hfMem21, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    have sl : ∀ z ∈ O, ∃ e ∈ localRing2 z, Φ.HasDifferentialCoefficient (Φ.chartRatio y) (Φ.X.presheaf.germ O _ hGenericMem a) e := fun z hzMem25 => by
      obtain ⟨e, heMem8, heEq3⟩ := (copy_family_assembly.almostSuperadditive Φ.toNodalFamily2 z).2.2.2 _ (reg a z hzMem25)
      refine ⟨_, mul_mem (mul_mem heMem8 ((pointed_family_compatibility Φ.toPointedFamily2).2.2 z).1) (sub hzMem25).1.2.2, heEq3.trans ?_⟩
      rw [inv_div, mul_assoc, div_mul_cancel₀ _ (weight_ne_zero co y), PointedFamily2.chartRatio, mul_assoc,
        mul_div_cancel₀ _ (weight_ne_zero (pointed_family_compatibility _).1 z)]
    obtain ⟨e, -, heEq3⟩ := sl y hxMem2
    obtain ⟨w, hwMem, hw⟩ := val e fun z hzMem25 => by
      obtain ⟨e', heMem8, hePrime4⟩ := sl z hzMem25
      rwa [mul_right_cancel₀ (weight_ne_zero co y) (smul_left_injective Φ.K Φ.ne (heEq3.symm.trans hePrime4))]
    rw [valuation_derivation_eq g n.1 heEq3 (hρ a) hw U']
    exact mul_le_of_le_one_left' ((U'.valuation_le_one_iff _).2 hwMem)

end ArithmeticCore.Pipeline.Localization5
