/- Reading edition
Constructs auxiliary coordinates making both the family of input pairs and the transformed
family nondegenerate when each coordinate transformation preserves joint nondegeneracy.
-/

module
public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.N.NondegenerateFiniteExtension

@[expose] public section

noncomputable section
open MeasureTheory
namespace ZetaTheory.ZeroDensityData2.FamilyExtensions
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality ZeroEstimates ZeroEstimates.Field

theorem exists_nondegenerate_family_extension {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (Θ : ι → Type) [∀ z, Fintype (Θ z)] [∀ z, Nonempty (Θ z)]
    (f : ∀ z, ResidueVector D (q z) → Θ z → ResidueVector D (q' z))
    (hf : ∀ z (X : SampleDomain → ResidueVector D (q z)) (W : SampleDomain → Θ z) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ),
      Uniform2 (pair2 (pair2 X W) V) → Uniform2 (pair2 (fun o => f z (X o) (W o)) V))
    (X : ∀ z, SampleDomain → ResidueVector D (q z)) (hX : Uniform2 (fun o z => X z o)) :
    ∃ W : ∀ z, SampleDomain → Θ z, Uniform2 (fun o z => (X z o, W z o)) ∧ Uniform2 (fun o z => f z (X z o) (W z o)) := by
  classical
  obtain ⟨auxFamily, hAuxFamily⟩ := ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := ∀ z, Θ z) (fun o z => X z o) hX
  let e : (∀ z, ResidueVector D (q z)) × (∀ z, Θ z) ≃ ∀ z, ResidueVector D (q z) × Θ z :=
    { toFun := fun p z => (p.1 z, p.2 z)
      invFun := fun p => (fun z => (p z).1, fun z => (p z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hPairNondegenerate : Uniform2 (fun o z => (X z o, auxFamily o z)) := nondegenerate_comp_equiv hAuxFamily e
  refine ⟨fun z o => auxFamily o z, hPairNondegenerate, ?_⟩
  have hE : ∀ z, Uniform2 (fun o => (X z o, auxFamily o z)) := (nondegenerate_family_iff.mp hPairNondegenerate).1
  have hFibreProperty : ∀ z, isBalancedMap (fun p : ResidueVector D (q z) × Θ z => f z p.1 p.2) := by
    intro z c
    have h1 : Uniform2 (pair2 (pair2 (X z) (fun o => auxFamily o z)) (fun _ : SampleDomain => ())) :=
      nondegenerate_comp_equiv (hE z) (Equiv.prodPUnit _).symm
    have h2 := nondegenerate_fst_of_pair (hf z (X z) (fun o => auxFamily o z) (fun _ : SampleDomain => ()) h1)
    have h3 := h2.2 c
    have h4 := prob_uniform_pred (hE z) (fun p => f z p.1 p.2 = c)
    have h5 : FiniteEntropy.prob (fun p : ResidueVector D (q z) × Θ z => f z p.1 p.2 = c) =
        1 / Fintype.card (ResidueVector D (q' z)) := h4.symm.trans h3
    simp only [FiniteEntropy.prob] at h5
    have hΓ : (0 : ℝ) < Fintype.card (ResidueVector D (q z) × Θ z) := by exact_mod_cast Fintype.card_pos
    have hΔ : (0 : ℝ) < Fintype.card (ResidueVector D (q' z)) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hΓ.ne' hΔ.ne', one_mul] at h5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hFibreCardMul : ((Finset.univ.filter fun p : ResidueVector D (q z) × Θ z => f z p.1 p.2 = c).card : ℝ) *
        Fintype.card (ResidueVector D (q' z)) = Fintype.card (ResidueVector D (q z) × Θ z) := by
      convert h5 using 4
      ext p
      simp only [Finset.mem_filter]
    exact_mod_cast hFibreCardMul
  have hG : isBalancedMap (fun p : (∀ z, ResidueVector D (q z) × Θ z) => fun z => f z (p z).1 (p z).2) := by
    intro c
    have e2 : {p : ∀ z, ResidueVector D (q z) × Θ z // (fun z => f z (p z).1 (p z).2) = c} ≃
        ∀ z, {b : ResidueVector D (q z) × Θ z // f z b.1 b.2 = c z} :=
      (Equiv.subtypeEquivRight (fun p => funext_iff)).trans
        (Equiv.subtypePiEquivPi (β := fun z => ResidueVector D (q z) × Θ z) (p := fun z b => f z b.1 b.2 = c z))
    rw [Nat.card_congr e2, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => hFibreProperty z (c z)
  exact Uniform2.comp hPairNondegenerate hG

end ZetaTheory.ZeroDensityData2.FamilyExtensions

end
