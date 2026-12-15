/- Reading edition
Uses a renaming that fixes a local variable to extend a nondegenerate family by residue
coordinates while controlling old and new approximation errors.
-/

module
public import P.ZeroEstimates.M.ModularBasisEvaluationMap
public import P.AuxiliaryBounds.I.IndependentModularCoordinateExtension
public import P.AuxiliaryBounds.R.ResidueApproximationOfLatticeDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem exists_rename_fixing_indep {Γ Δ Θ : Type} [Fintype Γ] {X : SampleDomain → Γ} (hX : Uniform2 X) {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hXZ : Indep X Z) {E : SampleDomain → Θ} (hE : Loc E) :
    ∃ g : RenamingGroup, rename2 g Z = Z ∧ Indep X (pair2 Z (rename2 g E)) := by
  classical
  obtain ⟨I, hIMem, hXI⟩ := Locality.exists_common_dependence hDataZ hX.1
  have hci : condIndep Z E Z := by
    refine ⟨hDataZ, hE, hDataZ, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : prob (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = c) = prob (fun ω => E ω = z ∧ Z ω = c) :=
        Locality.prob_congr fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : prob (fun ω => Z ω = c ∧ Z ω = c) = prob (fun ω => Z ω = c) :=
        Locality.prob_congr fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : prob (fun ω => Z ω = c ∧ E ω = z ∧ Z ω = e) = 0 :=
        Locality.prob_eq_zero fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : prob (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        Locality.prob_eq_zero fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, hGSpec18, hDetermined⟩ := hci.exists_renaming_of_fiberCount_eq (fun _ _ h => h) hIMem
  have hT : Indep (restrictTo I₁) (pair2 X Z) :=
    indep_of_disjoint_supports (Locality.restrict_dependsOn I₁)
      (by simpa using Locality.pair_dependsOn_support hXI hIMem) hd.symm
  have hIndepXPair2 : Indep X (pair2 (restrictTo I₁) Z) := (Indep.box_assoc2 hT hXZ).2
  refine ⟨g, hGSpec18, hIndepXPair2.mono (Locality.factors_through_self X) fun ω ω' h => ?_⟩
  simp only [pair2, Prod.mk.injEq] at h ⊢
  exact ⟨h.2, hDetermined ω ω' (by simp only [pair2, Prod.mk.injEq]; exact ⟨h.2, h.1⟩)⟩

theorem exists_nondegenerate_residue_extension {σ Γ T : Type} [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T] {Z : SampleDomain → Γ}
    (hDataZ : Loc Z) {N m : ℕ} [NeZero N] [NeZero m] (hm : m ≤ N) (b : Module.Basis D ℤ O)
    (ρ : T → O →+* ZMod m) (hRowEq2 : Function.Bijective (evalBasisCoords b ρ)) {X : SampleDomain → ResidueVector D N} (hX : Uniform2 X)
    (hXZ : Indep X Z) {t : σ → SampleDomain → ZMod m} (ht : ∀ β, determinedBy (t β) Z) {E : σ → SampleDomain → ZMod m}
    (hE : Uniform2 (fun ω β => E β ω)) :
    ∃ E' : σ ⊕ T → SampleDomain → ZMod m, Uniform2 (fun ω α => E' α ω) ∧
      (∀ β, prob (fun ω => E' (Sum.inl β) ω ≠ t β ω) ≤ prob (fun ω => E β ω ≠ t β ω)) ∧
      prob (fun ω => ∃ τ, E' (Sum.inr τ) ω ≠ ρ τ (lift2 b (X ω))) ≤ Fintype.card D * (m : ℝ) / N := by
  classical
  set jointE : SampleDomain → (σ → ZMod m) := fun ω β => E β ω with hLimit
  obtain ⟨g, hGSpec18, hgSpec⟩ := exists_rename_fixing_indep hX hDataZ hXZ hE.1
  set E₁ : SampleDomain → (σ → ZMod m) := rename2 g jointE with hWithin
  have hNondegE : Uniform2 E₁ := hE.rename2 g
  have hLocPair : Loc (pair2 Z E₁) := Loc.pair2 hDataZ hNondegE.1
  have hNondegX : Uniform2 fun o (_ : Unit) => X o := by
    exact Locality.nondegenerate_comp_equiv hX
      { toFun := fun x (_ : Unit) => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
  have hIndepXPair : Indep (fun o (_ : Unit) => X o) (pair2 Z E₁) :=
    hgSpec.mono (fun ω ω' h => by simp only [h]) (Locality.factors_through_self _)
  obtain ⟨F, Q, hFQ, hind, hFQSpec⟩ :=
    exists_digit_split_family (σ := Unit) (q := fun _ => N) (fun _ => b) hNondegX hLocPair hIndepXPair (fun _ => hm)
  have hNondegFQ2 : Uniform2 (pair2 (F ()) (Q ())) := by
    exact Locality.nondegenerate_comp_equiv hFQ
      { toFun := fun f => f (), invFun := fun x (_ : Unit) => x, left_inv := fun f => funext fun u => by cases u; rfl,
        right_inv := fun _ => rfl }
  have hNondegF : Uniform2 (F ()) := Locality.nondegenerate_fst_of_pair hNondegFQ2
  have hNondegDigits : Uniform2 fun ω => evalBasisCoords b ρ (F () ω) :=
    Locality.nondegenerate_comp_equiv hNondegF (Equiv.ofBijective _ hRowEq2)
  have hIndepDigits : Indep (fun ω => evalBasisCoords b ρ (F () ω)) E₁ :=
    hind.mono (fun ω ω' h => by
      have h' : F () ω = F () ω' := congrFun (congrArg (fun p => p.2.1) h) ()
      simp only [h']) fun ω ω' h => by
        simp only [pair2, Prod.mk.injEq] at h
        exact h.2
  have hNondegPairE : Uniform2 (pair2 E₁ fun ω => evalBasisCoords b ρ (F () ω)) := nondegenerate_pair_iff.2 ⟨hNondegE, hNondegDigits, hIndepDigits.symm⟩
  have hgt : ∀ β, rename2 g (t β) = t β := fun β => funext fun ω => ht β _ _ (congrFun hGSpec18 ω)
  refine ⟨fun α ω => Sum.elim (fun β => E₁ ω β) (fun τ => evalBasisCoords b ρ (F () ω) τ) α, ?_, fun β => ?_, ?_⟩
  · have h := Locality.nondegenerate_comp_equiv hNondegPairE (Equiv.sumArrowEquivProdArrow σ T (ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  · have hloc : Loc (fun ω => E β ω ≠ t β ω) :=
      (Loc.pair2 (hE.1.comp fun s => s β) (hDataZ.of_determined (ht β))).comp fun p : ZMod m × ZMod m => p.1 ≠ p.2
    have : (fun ω => (Sum.elim (fun β => E₁ ω β) (fun τ => evalBasisCoords b ρ (F () ω) τ) (Sum.inl β)) ≠ t β ω) =
        rename2 g (fun ω => E β ω ≠ t β ω) := by
      funext ω
      simp only [Sum.elim_inl, hWithin, rename2, Function.comp_apply, hLimit]
      rw [show t β (g.1.symm ω) = t β ω from congrFun (hgt β) ω]
    rw [this, prob_rename g hloc]
  · refine le_trans (MeasureTheory.measureReal_mono fun ω
      (hω : ∃ τ, evalBasisCoords b ρ (F () ω) τ ≠ ρ τ (lift2 b (X ω))) => ?_) (hFQSpec ())
    show lift2 b (X ω) ≠ lift2 b (F () ω) + (m : ℤ) • ∑ j, ((Q () ω j : ℕ) : ℤ) • b j
    intro h
    obtain ⟨τ, hτ⟩ := hω
    apply hτ
    rw [h, map_add, map_zsmul, zsmul_eq_mul, residue_integerLift_eq_sum]
    simp [evalBasisCoords, ZMod.natCast_zmod_val]

end ZeroEstimates.Field
