/- Reading edition
Shows that an additive family of field automorphisms indexed by a finite group sends
subgroups to automorphism subgroups, whose fixed fields have codimension equal to the
subgroup order, giving a Galois-type correspondence.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Module

namespace GaloisCorrespondence

variable {E H : Type} [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H] (Θ : ThetaGroup E H)

private theorem t_zero_eq_one : Θ.t 0 = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := (Θ.t 0).surjective x
  have h := Θ.t_add2 0 0 y
  rw [add_zero] at h
  rw [AlgEquiv.one_apply]
  exact h.symm

private theorem t_add (a b : H) : Θ.t (a + b) = Θ.t a * Θ.t b := AlgEquiv.ext (Θ.t_add2 a b)

private theorem t_neg (a : H) : Θ.t (-a) = (Θ.t a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← t_add, neg_add_cancel, t_zero_eq_one])

private theorem t_injective : Function.Injective Θ.t := by
  intro a b h
  have h1 : ∀ x, Θ.t (a - b) x = x := fun x => by
    rw [sub_eq_add_neg, t_add, t_neg, h, mul_inv_cancel, AlgEquiv.one_apply]
  exact sub_eq_zero.mp (Θ.faithful _ h1)

private def imageSubgroup (G : AddSubgroup H) : Subgroup (E ≃ₐ[AlgebraicNumbers3] E) where
  carrier := Set.range fun a : G => Θ.t a
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [t_add]⟩
  one_mem' := ⟨0, by simp [t_zero_eq_one]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp [t_neg]⟩

private theorem mem_imageSubgroup {G : AddSubgroup H} {σ : E ≃ₐ[AlgebraicNumbers3] E} :
    σ ∈ imageSubgroup Θ G ↔ ∃ a ∈ G, Θ.t a = σ := by
  show (∃ a : G, Θ.t a = σ) ↔ _
  exact ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

private def imageSubgroupEquiv (G : AddSubgroup H) : G ≃ imageSubgroup Θ G :=
  Equiv.ofBijective (fun a => ⟨Θ.t a, (mem_imageSubgroup Θ).mpr ⟨a, a.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (t_injective Θ (congrArg Subtype.val h)), fun ⟨σ, hσ⟩ => by
      obtain ⟨a, ha, rfl⟩ := (mem_imageSubgroup Θ).mp hσ
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private theorem mem_fixedField_iff2 {G : AddSubgroup H} {x : E} :
    x ∈ FixedPoints.subfield (imageSubgroup Θ G) E ↔ ∀ a ∈ G, Θ.t a x = x := by
  change x ∈ MulAction.fixedPoints (imageSubgroup Θ G) E ↔ _
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.mk_smul, AlgEquiv.smul_def]
  constructor
  · intro h a ha
    exact h _ ((mem_imageSubgroup Θ).mpr ⟨a, ha, rfl⟩)
  · intro h σ hσ
    obtain ⟨a, ha, rfl⟩ := (mem_imageSubgroup Θ).mp hσ
    exact h a ha

private theorem finrank_fixedField_eq_card2 [Finite H] (G : AddSubgroup H) :
    finrank (FixedPoints.subfield (imageSubgroup Θ G) E) E = Nat.card G := by
  have : Finite (imageSubgroup Θ G) := Finite.of_equiv G (imageSubgroupEquiv Θ G)
  have := Fintype.ofFinite (imageSubgroup Θ G)
  rw [FixedPoints.finrank_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr (imageSubgroupEquiv Θ G).symm]

private theorem finrank_eq_card_of_range_fixed [Finite H] {G : AddSubgroup H} {F : Type} [Field F] [Algebra F E]
    (j : F →+* E) (hAlgebraMapEq4 : algebraMap F E = j) (hj : ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x) :
    finrank F E = Nat.card G := by
  have hmem : ∀ x, j x ∈ FixedPoints.subfield (imageSubgroup Θ G) E := fun x =>
    (mem_fixedField_iff2 Θ).mpr ((hj (j x)).mp ⟨x, rfl⟩)
  let i : F ≃+* FixedPoints.subfield (imageSubgroup Θ G) E :=
    RingEquiv.ofBijective (j.codRestrict _ hmem) ⟨fun x y h => j.injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hj y).mpr ((mem_fixedField_iff2 Θ).mp hy)
        exact ⟨x, rfl⟩⟩
  rw [Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hAlgebraMapEq4]; rfl),
    finrank_fixedField_eq_card2]

end GaloisCorrespondence

open GaloisCorrespondence in
public theorem galois_correspondence_holds : thetaTowerStatement := by
  unfold thetaTowerStatement GaloisCorrespondence forallActionData
  intro E H _ _ _ _ Θ
  refine ⟨fun G => ⟨IntermediateField.fixedField (imageSubgroup Θ G), fun x => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩ a ha
      have hy := y.2
      rw [IntermediateField.mem_fixedField_iff] at hy
      exact hy _ ((mem_imageSubgroup Θ).mpr ⟨a, ha, rfl⟩)
    · intro h
      refine ⟨⟨x, ?_⟩, rfl⟩
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      obtain ⟨a, ha, rfl⟩ := (mem_imageSubgroup Θ).mp hσ
      exact h a ha
  · intro F' F _ _ _ _ _ _ G G' j j' hGG' hj hj' hcomp
    letI : Algebra F E := j.toRingHom.toAlgebra
    letI : Algebra F' E := j'.toRingHom.toAlgebra
    haveI : IsScalarTower F' F E := IsScalarTower.of_algebraMap_eq fun x => (hcomp x).symm
    have hF : finrank F E = Nat.card G := finrank_eq_card_of_range_fixed Θ j.toRingHom rfl hj
    have hF' : finrank F' E = Nat.card G' := finrank_eq_card_of_range_fixed Θ j'.toRingHom rfl hj'
    have hTower := Module.finrank_mul_finrank F' F E
    have hidx : Nat.card G * G.relIndex G' = Nat.card G' := by
      simpa [AddSubgroup.relIndex_bot_left] using
        AddSubgroup.relIndex_mul_relIndex ⊥ G G' bot_le hGG'
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hCardPos : 0 < Nat.card G' := Nat.card_pos
    have hrank : finrank F' F = G.relIndex G' := by
      rw [hF, hF', ← hidx, mul_comm (Nat.card G)] at hTower
      exact Nat.eq_of_mul_eq_mul_right hpos hTower
    have hIndexPos : 0 < G.relIndex G' :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hidx; omega
    refine ⟨Module.finite_of_finrank_pos (hrank ▸ hIndexPos), hrank, fun a ha => ?_⟩
    have hinj : Function.Injective j := j.toRingHom.injective
    have hpres : ∀ (c : H) (x : F), ∃ z, j z = Θ.t c (j x) := fun c x => (hj _).mpr fun b hb => by
      rw [← Θ.t_add2, add_comm, Θ.t_add2, (hj (j x)).mp ⟨x, rfl⟩ b hb]
    choose s hs using hpres a
    let φ : F →ₐ[F'] F :=
      { toFun := s
        map_one' := hinj (show j (s 1) = j 1 by simp [hs])
        map_mul' := fun x y => hinj (show j (s (x * y)) = j (s x * s y) by simp [hs])
        map_zero' := hinj (show j (s 0) = j 0 by simp [hs])
        map_add' := fun x y => hinj (show j (s (x + y)) = j (s x + s y) by simp [hs])
        commutes' := fun c => hinj (show j (s (algebraMap F' F c)) = j (algebraMap F' F c) by
          rw [hs, hcomp, (hj' (j' c)).mp ⟨c, rfl⟩ a ha]) }
    have hbij : Function.Bijective φ := ⟨φ.toRingHom.injective, fun y => by
      obtain ⟨z, hz⟩ := hpres (-a) y
      refine ⟨z, hinj ?_⟩
      show j (s z) = j y
      rw [hs, hz, ← Θ.t_add2, add_neg_cancel, t_zero_eq_one, AlgEquiv.one_apply]⟩
    exact ⟨AlgEquiv.ofBijective φ hbij, fun x => hs x⟩

end ArithmeticCore.AbelianHeights2.Dual
