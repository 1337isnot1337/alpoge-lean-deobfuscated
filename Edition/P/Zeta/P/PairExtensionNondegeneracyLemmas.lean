/- Reading edition
Proves that two-element family extensions and mixed-radix digit packings preserve joint
nondegeneracy, computes modular reduction of negated residue variables, and establishes
joint nondegeneracy for two digit-lifted extended families.
-/

module
public import P.Zeta.P.PairExtensionGatherAndReduction
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.Zeta.M.ModularVectorCouplingsAndTranslations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.PairExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field
open AuxiliaryTheory.PrimeCoordinates.Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_extendFamily (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {q₀ q₁ : ℕ} [NeZero q₀]
    [NeZero q₁] {q : ι → ℕ} [∀ z, NeZero (q z)] (X₀ : SampleDomain → ResidueVector E.w.D q₀) (X₁ : SampleDomain → ResidueVector E.w.D q₁)
    (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (h : Uniform2 (fun o => (X₀ o, X₁ o, fun z => X z o))) :
    E.jointlyNondegenerate (extendPoints X₀ X₁ X) := by
  let e : (∀ i, ResidueVector E.w.D (prependTwoModuli q₀ q₁ q i)) ≃ ResidueVector E.w.D q₀ × ResidueVector E.w.D q₁ × (∀ z, ResidueVector E.w.D (q z)) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd)
  have hu := nondegenerate_comp_equiv h e.symm
  unfold ZeroDensityData2.jointlyNondegenerate
  convert hu using 2 with o
  funext i
  rcases i with _ | _ | z <;> rfl

theorem nondegenerate_mixed_radix_lift (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e N : ℕ} [NeZero N] (hReEq4 : r ≤ e)
    (A : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (V : SampleDomain → ResidueVector E.w.D N)
    (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)) (h : Uniform2 (fun o => ((A o, H' o), (V o, fun z => T z o)))) :
    Uniform2 (fun o => (V o, (fun j => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))),
      fun z => T z o)) := by
  obtain ⟨hNondegLeft, hNondegRight, hI⟩ := nondegenerate_pair_iff.1 h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      Uniform2 (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (RealizationSystem.liftWithHigh A H' hNondegLeft).1
  have hW := key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hReEq4])
  have hDetermined9 : determinedBy (fun o (j : E.w.D) => (((A o j).val + E.P ^ r * (H' o j).val : ℕ) :
      ZMod (E.P ^ e * E.Υ ^ 4))) (pair2 A H') := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    simp only [h1, h2]
  have hIndepMono := hI.mono hDetermined9 (factors_through_self _)
  have hp := nondegenerate_pair_iff.2 ⟨hW, hNondegRight, hIndepMono⟩
  let e' : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × (ResidueVector E.w.D N × (ι → ResidueVector E.w.D (E.P ^ e))) ≃
      ResidueVector E.w.D N × ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → ResidueVector E.w.D (E.P ^ e)) :=
    { toFun := fun x => (x.2.1, x.1, x.2.2), invFun := fun x => (x.2.1, x.1, x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact nondegenerate_comp_equiv hp e'

theorem reduce_mod_pow_neg_eq_neg_cast (E : ZeroDensityData2 L) {r q : ℕ} [NeZero q] (hd : E.P ^ r ∣ q) (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain)
    (j : E.w.D) : E.upper_companion r (fun ω j => -X ω j) o j = -ZMod.castHom hd (ZMod (E.P ^ r)) (X o j) := by
  rw [ShearTransform.reduction_apply_eq_nat_cast, nat_cast_val_eq_cast_hom_pow hd, map_neg]

theorem nondegenerate_extend_lift_family (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hReEq4 : r ≤ e)
    (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (hU : Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.jointlyNondegenerate (extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues X Y)
        (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have hPowDvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hReEq4) _
  have hPowDvdPow : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hReEq4
  let lift : ResidueVector E.w.D (E.P ^ e) → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) := fun y j => (((y j).val : ℕ) : ZMod _)
  let copyMap : SampleDomain → (ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) × (ι → ResidueVector E.w.D (E.P ^ e))) ×
      ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((Y ω, H ω, fun z => T z ω), H' ω)
  have h0 : Uniform2 (pair2 X copyMap) := nondegenerate_comp_equiv hU (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hR, hI⟩ := nondegenerate_pair_iff.1 h0
  obtain ⟨hU', hI'⟩ := hI.shearMatrix hX (fun x => Equiv.addRight (lift x.1.1))
  have h1 := nondegenerate_pair_iff.2 ⟨hU', hR, hI'⟩
  let c2 : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) →+ ResidueVector E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hPowDvd (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let c0 : ResidueVector E.w.D (E.P ^ e) →+ ResidueVector E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hPowDvdPow (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ((ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → ResidueVector E.w.D (E.P ^ e))) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → ResidueVector E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.1 + c0 x.2.1.1, x.2.2), (x.1, x.2.1.2.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk, Prod.mk.injEq, and_true]
      abel)
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, u, t⟩
    have hs : ∀ j, ∃ y, ZMod.castHom hPowDvdPow (ZMod (E.P ^ r)) y = a j + c2 u j := fun j =>
      ZMod.ringHom_surjective _ _
    choose y hy using hs
    refine ⟨(u, ((y, 0, t), h')), ?_⟩
    have hc : c0 y = a + c2 u := funext hy
    show ((-c2 u + c0 y, h'), (u, t)) = ((a, h'), (u, t))
    rw [hc]
    congr 2
    abel
  have h2 := Uniform2.comp h1 (uniform_fibers_surjective_add_hom f hsurj)
  have h3 : Uniform2 (fun o => ((E.upper_companion r (fun ω j => -X ω j) o, H' o), (E.addLiftedResidues X Y o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.upper_companion r (fun ω j => -X ω j) o j =
      -ZMod.castHom hPowDvd (ZMod (E.P ^ r)) (X o j + (((Y o j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) +
      ZMod.castHom hPowDvdPow (ZMod (E.P ^ r)) (Y o j)
    rw [reduce_mod_pow_neg_eq_neg_cast E hPowDvd, map_add, map_natCast, nat_cast_val_eq_cast_hom_pow hPowDvdPow]
    ring
  exact nondegenerate_extendFamily E _ _ T (nondegenerate_mixed_radix_lift E hReEq4 _ H' _ T h3)

theorem nondegenerate_extend_paired_family (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hReEq4 : r ≤ e)
    (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (hU : Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.jointlyNondegenerate (extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T) := by
  have hPowDvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hReEq4) _
  have hPowDvdPow : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hReEq4
  let lift : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) :=
    fun x j => (((x j).val : ℕ) : ZMod _)
  let copyMap : SampleDomain → (ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → ResidueVector E.w.D (E.P ^ e))) ×
      ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) := fun ω => ((X ω, fun z => T z ω), H' ω)
  let e₁ : ((ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → ResidueVector E.w.D (E.P ^ e))) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      (ResidueVector E.w.D (E.P ^ e) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      ((ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → ResidueVector E.w.D (E.P ^ e))) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun x => ((x.1.2.1, x.1.2.2.1), ((x.1.1, x.1.2.2.2), x.2)),
      invFun := fun x => ((x.2.1.1, x.1.1, x.1.2, x.2.1.2), x.2.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h0 : Uniform2 (pair2 (pair2 Y H) copyMap) := nondegenerate_comp_equiv hU e₁
  obtain ⟨hNondegLeft2, hR, hI⟩ := nondegenerate_pair_iff.1 h0
  have hres := ModulusAssembly.nondegenerate_pair_reduce_left2 E r hPowDvdPow Y H hNondegLeft2
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      Uniform2 (fun o (j : E.w.D) => (((E.upper_companion r Y o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (RealizationSystem.liftWithHigh (E.upper_companion r Y) H hres).1
  have hNondegConstructed : Uniform2 (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) :=
    key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hReEq4])
  have hDetermined9 : determinedBy (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) (pair2 Y H) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have h3 : E.upper_companion r Y ω = E.upper_companion r Y ω' := by
      funext j
      rw [ShearTransform.reduction_apply_eq_nat_cast, ShearTransform.reduction_apply_eq_nat_cast, h1]
    funext j
    show (((E.upper_companion r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.upper_companion r Y ω' j).val + E.P ^ r * (H ω' j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [h3, h2]
  have hI2 := hI.mono hDetermined9 (factors_through_self _)
  obtain ⟨hV, hIndepTranslated⟩ := hI2.shearMatrix hNondegConstructed (fun x => Equiv.addRight (lift x.1.1))
  have h1 := nondegenerate_pair_iff.2 ⟨hV, hR, hIndepTranslated⟩
  let c2 : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) →+ ResidueVector E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hPowDvd (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  let f : ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × ((ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → ResidueVector E.w.D (E.P ^ e))) ×
      ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      (ResidueVector E.w.D (E.P ^ r) × ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ×
      (ResidueVector E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → ResidueVector E.w.D (E.P ^ e))) :=
    AddMonoidHom.mk' (fun x => ((-c2 x.2.1.1, x.2.2), (x.1, x.2.1.2))) (fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk])
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨a, h'⟩, v, t⟩
    have hs : ∀ j, ∃ x, ZMod.castHom hPowDvd (ZMod (E.P ^ r)) x = -a j := fun j => ZMod.ringHom_surjective _ _
    choose x hx using hs
    refine ⟨(v, ((x, t), h')), ?_⟩
    have hc : c2 x = -a := funext hx
    show ((-c2 x, h'), (v, t)) = ((a, h'), (v, t))
    rw [hc, neg_neg]
  have h2 := Uniform2.comp h1 (uniform_fibers_surjective_add_hom f hsurj)
  have h3 : Uniform2 (fun o => ((E.upper_companion r (fun ω j => -X ω j) o, H' o),
      (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X o, fun z => T z o))) := by
    convert h2 using 2 with o
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl rfl)
    funext j
    show E.upper_companion r (fun ω j => -X ω j) o j = -ZMod.castHom hPowDvd (ZMod (E.P ^ r)) (X o j)
    exact reduce_mod_pow_neg_eq_neg_cast E hPowDvd X o j
  exact nondegenerate_extendFamily E _ _ T (nondegenerate_mixed_radix_lift E hReEq4 _ H' _ T h3)

end ZetaTheory.ZeroDensityData2.PairExtension

end
