/- Reading edition
Lifts a valuation component through adjoining a root of a monic polynomial. The root and
integral elements stay in the new valuation ring, maps are local, and transcendental
residues remain transcendental, giving uniqueness above components.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

section Derivations

open Polynomial IsLocalRing

def baseToValuation {M : ImportedModel} (Γ : RelativeHeightBounds M) : M.O →+* Γ.V where
  toFun c := ⟨algebraMap M.O M.K c, Γ.base c⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def adjoinRootValuationMap {M : ImportedModel} (Γ : RelativeHeightBounds M) {h : M.O[X]} {M' : ImportedModel}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) : Γ.V →+* W where
  toFun f := ⟨i (AdjoinRoot.of _ f.1), (hW f.1).2 f.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem isLocalHom_adjoinRootValuationMap {M : ImportedModel} (Γ : RelativeHeightBounds M) {h : M.O[X]} {M' : ImportedModel}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) :
    IsLocalHom (adjoinRootValuationMap Γ i W hW) := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨u, hu⟩ := hf
  let ι : M.K →+* M'.K := i.toRingHom.comp (AdjoinRoot.of (h.map (algebraMap M.O M.K)))
  have h1 : ι f.1 * (u⁻¹ : Wˣ).1.1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at this
    exact this
  have hfNe : f.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ι f.1⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact (u⁻¹ : Wˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, (hW _).1 h2⟩, by ext; simp [hfNe]⟩

theorem root_mem_of_monic {M : ImportedModel} (Γ : RelativeHeightBounds M) {h : M.O[X]} {M' : ImportedModel}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (hMonic87 : h.Monic) :
    i (AdjoinRoot.root _) ∈ W := by
  have hint : IsIntegral W (i (AdjoinRoot.root (h.map (algebraMap M.O M.K)))) := by
    refine ⟨h.map ((adjoinRootValuationMap Γ i W hW).comp (baseToValuation Γ)), hMonic87.map _, ?_⟩
    rw [eval₂_map]
    have e1 := hom_eval₂ h ((AdjoinRoot.of (h.map (algebraMap M.O M.K))).comp
      (algebraMap M.O M.K)) i.toRingHom (AdjoinRoot.root _)
    rw [← eval₂_map, AdjoinRoot.eval₂_root, map_zero] at e1
    exact e1.symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem integral_mem_of_monic {M : ImportedModel} (Γ : RelativeHeightBounds M) {h : M.O[X]} {M' : ImportedModel}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (hMonic87 : h.Monic)
    (a : M'.O) : algebraMap M'.O M'.K a ∈ W := by
  obtain ⟨b, rfl⟩ := e.surjective a
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    change ((algebraMap M'.O M'.K).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ W
    rw [hom_eval₂, eval₂_eq_sum_range]
    refine sum_mem fun k _ => mul_mem ?_ (pow_mem ?_ _)
    · change algebraMap _ M'.K (e (AdjoinRoot.of h _)) ∈ W
      rw [he]
      exact (hW _).2 (Γ.base _)
    · change algebraMap _ M'.K (e (AdjoinRoot.root h)) ∈ W
      rw [hr]
      exact root_mem_of_monic Γ i W hW hMonic87

def integralToValuation {M' : ImportedModel} (W : ValuationSubring M'.K)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : M'.O →+* W :=
  (algebraMap M'.O M'.K).codRestrict W hb

end Derivations

section Volume

open Polynomial IsLocalRing

theorem isLocalHom_integralToValuation {M : ImportedModel} (Γ : RelativeHeightBounds M) {h : M.O[X]} {M' : ImportedModel}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : IsLocalHom (integralToValuation W hb) := by
  have := isLocalHom_adjoinRootValuationMap Γ i W hW
  refine ((IsLocalRing.local_hom_TFAE _).out 4 1).mp ?_
  rw [← hmax, Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h1 : integralToValuation W hb (((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) m) =
      adjoinRootValuationMap Γ i W hW (baseToValuation Γ m) := Subtype.ext (he m)
  rw [h1]
  intro hu
  have h2 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
  have h3 : Γ.ρ (baseToValuation Γ m) = 0 := by
    rw [show baseToValuation Γ m = ⟨_, Γ.base m⟩ from rfl, Γ.const,
      (residue_eq_zero_iff _).2 hm, map_zero]
  rw [h3] at h2
  exact not_isUnit_zero h2

theorem transcendental_residue_preserved {M : ImportedModel} (Γ : RelativeHeightBounds M) {h : M.O[X]} {M' : ImportedModel}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hMonic87 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) [Algebra M'.residueField4 (ResidueField W)]
    (halg : ∀ a : M'.O, algebraMap M'.residueField4 (ResidueField W) (residue M'.O a) = residue W ⟨_, hb a⟩)
    (z : Γ.V) (hTranscendental15 : Transcendental M.residueField4 (Γ.ρ z)) :
    Transcendental M'.residueField4 (residue W (adjoinRootValuationMap Γ i W hW z)) := by
  have := isLocalHom_adjoinRootValuationMap Γ i W hW
  let g : M.O →+* M'.O := (e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 3 1).mp (le_of_eq hmax)
  letI : Algebra M.residueField4 M'.residueField4 := (ResidueField.map g).toAlgebra
  letI : Algebra M.residueField4 (ResidueField W) :=
    ((algebraMap M'.residueField4 (ResidueField W)).comp (algebraMap M.residueField4 M'.residueField4)).toAlgebra
  have : IsScalarTower M.residueField4 M'.residueField4 (ResidueField W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral M.residueField4 (residue M'.O (e (AdjoinRoot.root h))) := by
    refine ⟨h.map (residue M.O), hMonic87.map _, ?_⟩
    rw [eval₂_map]
    have h1 : (algebraMap M.residueField4 M'.residueField4).comp (residue M.O) = (residue M'.O).comp g :=
      ResidueField.map_comp_residue g
    rw [h1]
    have h2 := hom_eval₂ h (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
      (AdjoinRoot.root h)
    rw [AdjoinRoot.eval₂_root, map_zero] at h2
    exact h2.symm
  have : Algebra.IsIntegral M.residueField4 M'.residueField4 := ⟨fun y => by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : residue M'.O (e (AdjoinRoot.mk h p)) ∈
          Algebra.adjoin M.residueField4 {residue M'.O (e (AdjoinRoot.root h))} := by
        have h3 := hom_eval₂ p (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
          (AdjoinRoot.root h)
        rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
        change ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ _
        rw [h3]
        have h4 : ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)).comp (AdjoinRoot.of h) =
            (algebraMap M.residueField4 M'.residueField4).comp (residue M.O) := (ResidueField.map_comp_residue g).symm
        rw [h4, ← eval₂_map, ← aeval_def]
        exact aeval_mem_adjoin_singleton _ _
      exact adjoin_le_integralClosure ht hmem⟩
  refine Transcendental.extendScalars_of_isIntegral (R := M.residueField4) M'.residueField4 ?_
  have hKerLe : RingHom.ker Γ.ρ ≤ RingHom.ker ((residue W).comp (adjoinRootValuationMap Γ i W hW)) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h5 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
    rw [hf] at h5
    exact not_isUnit_zero h5
  let liftHom : Γ.L →+* ResidueField W := (Γ.ρ.liftOfSurjective Γ.surjective_to_field) ⟨_, hKerLe⟩
  have hψ : ∀ f, liftHom (Γ.ρ f) = residue W (adjoinRootValuationMap Γ i W hW f) :=
    fun f => RingHom.liftOfSurjective_comp_apply _ Γ.surjective_to_field ⟨_, hKerLe⟩ f
  let ψ : Γ.L →ₐ[M.residueField4] ResidueField W :=
    { liftHom with
      commutes' := fun r => by
        obtain ⟨m, rfl⟩ := residue_surjective r
        change liftHom (algebraMap M.residueField4 Γ.L (residue M.O m)) =
          algebraMap M'.residueField4 (ResidueField W) (ResidueField.map g (residue M.O m))
        rw [← Γ.const m, hψ, ResidueField.map_residue, halg]
        congr 1
        exact Subtype.ext (he m).symm }
  have hResidue : residue W (adjoinRootValuationMap Γ i W hW z) = ψ (Γ.ρ z) := (hψ z).symm
  rw [Transcendental, hResidue, isAlgebraic_algHom_iff ψ liftHom.injective]
  exact hTranscendental15

end Volume

section LimitData

open Polynomial IsLocalRing

def liftComponent {M : ImportedModel} (Γ : RelativeHeightBounds M) {h : M.O[X]} {M' : ImportedModel}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (hMonic87 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hch : ∀ c ∈ M.toImportedCharts, (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1),
      i (AdjoinRoot.of _ c.2)) ∈ M'.toImportedCharts) : RelativeHeightBounds M' :=
  have hb := integral_mem_of_monic Γ i W hW e he hr hMonic87
  have := isLocalHom_integralToValuation Γ i W hW e he hmax hb
  letI : Algebra M'.residueField4 (ResidueField W) := (ResidueField.map (integralToValuation W hb)).toAlgebra
  { V := W
    L := ResidueField W
    ρ := residue W
    surjective_to_field := residue_surjective
    base := hb
    const := fun a => (ResidueField.map_residue (integralToValuation W hb) a).symm
    generic2 := by
      obtain ⟨c, hc, hcAux, z, hz, hTranscendental15⟩ := Γ.generic2
      let S : Subalgebra M'.O M'.K := { W.toSubring with algebraMap_mem' := hb }
      refine ⟨_, hch c hc, fun x hx => ?_, adjoinRootValuationMap Γ i W hW z, ?_,
        transcendental_residue_preserved Γ i W hW e he hMonic87 hmax hb
          (fun a => ResidueField.map_residue _ a) z hTranscendental15⟩
      · refine Algebra.adjoin_le (S := S) ?_ hx
        rintro _ ⟨f, hf, rfl⟩
        exact (hW f).2 (hcAux hf)
      · change i (AdjoinRoot.of _ z.1) = i (AdjoinRoot.of _ c.2)
        rw [hz] }

end LimitData

theorem unique_valuation_above_component : UniqueLiftOfComponentValuation := by
  intro _ hAdjoinRoot hMainBound hAux M Γ h hMonic87 hirr
  obtain ⟨M', e, i, he, hr, hch⟩ := hMainBound M h hMonic87 hirr
  obtain ⟨_, _, _, hAdjoinSpec, _⟩ := hAdjoinRoot M.O M.F h hMonic87 hirr
  have hmax : (IsLocalRing.maximalIdeal M.O).map
      ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) = IsLocalRing.maximalIdeal M'.O := by
    rw [← Ideal.map_map, hAdjoinSpec,
      ← IsLocalRing.maximalIdeal_comap (e : AdjoinRoot h →+* M'.O)]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  refine ⟨M'.K, inferInstance, i, fun W W' hW hW' => ?_⟩
  have hV := hAux M' (liftComponent Γ i W hW e he hr hMonic87 hmax hch)
    (liftComponent Γ i W' hW' e he hr hMonic87 hmax hch)
  simpa only [liftComponent] using hV

end ArithmeticCore.SmoothCurveData
