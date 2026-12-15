/- Reading edition
Defines two-element extensions of moduli, profiles, and residue families, rewrites two
gathers plus a family gather as an extended gather, and gives cardinality, divisibility,
and modular reduction lemmas.
-/

module
public import P.Zeta.R.ResidueFamilyShearTransform
public import P.PrimeCoordinates.I.IndependentFlatConeBoxSums
public import P.ZeroEstimates.B.BalancedMapsAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.PairExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def prependTwoModuli {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) : Option (Option ι) → ℕ
  | none => q₀
  | some none => q₁
  | some (some z) => q z

instance instNeZeroExtendModuli {ι : Type} (q₀ q₁ : ℕ) (q : ι → ℕ) [NeZero q₀] [NeZero q₁] [∀ z, NeZero (q z)]
    (i : Option (Option ι)) : NeZero (prependTwoModuli q₀ q₁ q i) := by
  rcases i with _ | _ | z <;> simp only [prependTwoModuli] <;> infer_instance

def prependTwoProfiles {ι : Type} (a₀ a₁ : GaloisWeightFamily L) (a : ι → GaloisWeightFamily L) : Option (Option ι) → GaloisWeightFamily L
  | none => a₀
  | some none => a₁
  | some (some z) => a z

def extendPoints {D ι : Type} {q₀ q₁ : ℕ} {q : ι → ℕ} (X₀ : SampleDomain → ResidueVector D q₀) (X₁ : SampleDomain → ResidueVector D q₁)
    (X : ∀ z, SampleDomain → ResidueVector D (q z)) : ∀ i, SampleDomain → ResidueVector D (prependTwoModuli q₀ q₁ q i)
  | none => X₀
  | some none => X₁
  | some (some z) => X z

theorem shift_chain_of_integer_lifts (E : ZeroDensityData2 L) {m q : ℕ} {a : GaloisWeightFamily L} (h : E.SizeParams m a q) :
    ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩

theorem gather_pair_add_family_eq_extend (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a₀ a₁ : GaloisWeightFamily L)
    (a : ι → GaloisWeightFamily L) (q₀ q₁ : ℕ) [NeZero q₀] [NeZero q₁] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X₀ : SampleDomain → ResidueVector E.w.D q₀) (X₁ : SampleDomain → ResidueVector E.w.D q₁) (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
    (hF : ∀ i, E.SizeParams m (prependTwoProfiles a₀ a₁ a i) (prependTwoModuli q₀ q₁ q i)) (hU : E.jointlyNondegenerate (extendPoints X₀ X₁ X)) :
    E.ℛ.evalOrZero a₀ q₀ X₀ ⊞₂ E.ℛ.evalOrZero a₁ q₁ X₁ ⊞₂ E.combinedOutput a q X =
      E.combinedOutput (prependTwoProfiles a₀ a₁ a) (prependTwoModuli q₀ q₁ q) (extendPoints X₀ X₁ X) := by
  classical
  have := E.w.isDense
  set u : Option (Option ι) → E.w.W.M.F :=
    fun i => E.ℛ.evalOrZero (prependTwoProfiles a₀ a₁ a i) (prependTwoModuli q₀ q₁ q i) (extendPoints X₀ X₁ X i) with hu
  obtain ⟨hEachNondegenerate, hIndependence⟩ := (nondegenerate_family_iff (E := fun i => extendPoints X₀ X₁ X i)).1 hU
  have hN : ∀ i, InFixedPolar (u i) ∧ Invariant2 (extendPoints X₀ X₁ X i) (u i) := fun i =>
    ⟨E.ℛ.outputNode _ (shift_chain_of_integer_lifts E (hF i)) (hF i).2.2.2.2 (hEachNondegenerate i),
      E.ℛ.fix _ (shift_chain_of_integer_lifts E (hF i)) (hF i).2.2.2.2 (hEachNondegenerate i)⟩
  let Z : Option (Option ι) → SampleDomain → (Σ i, ResidueVector E.w.D (prependTwoModuli q₀ q₁ q i)) := fun i ω => ⟨i, extendPoints X₀ X₁ X i ω⟩
  have hfix : ∀ i, Invariant2 (Z i) (u i) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have hUnivFamily : mutuallyIndep fun i : (Finset.univ : Finset (Option (Option ι))) => extendPoints X₀ X₁ X i.1 := by
    refine ⟨fun i => hIndependence.1 i.1, fun cc => ?_⟩
    have h1 := hIndependence.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset (Option (Option ι))), extendPoints X₀ X₁ X α.1 ω = cc α) =
        fun ω => ∀ i, extendPoints X₀ X₁ X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => prob fun ω => extendPoints X₀ X₁ X α.1 ω = cc α) _ (fun α => rfl)).symm
  have hDataZ : mutuallyIndep fun i : (Finset.univ : Finset (Option (Option ι))) => Z i :=
    ZeroEstimates.mutuallyIndep_comp hUnivFamily (fun α x => (⟨α.1, x⟩ : Σ i, ResidueVector E.w.D (prependTwoModuli q₀ q₁ q i)))
  have hMixedLiftUniv : MixedLift.HasCommonFlatCone Finset.univ u :=
    MixedLift.hasCommonFlatCone_of_indep hDataZ (fun i _ => ⟨(hN i).1, hfix i⟩)
  have hErasePairEqMap : (Finset.univ.erase none).erase (some none) =
      (Finset.univ : Finset ι).map ⟨fun z => some (some z), fun x y h => by simpa using h⟩ := by
    ext i
    rcases i with _ | _ | z
    · simp
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq, not_true_eq_false,
        false_and, false_iff, not_exists]
      exact fun x h => Option.some_ne_none x (Option.some.inj h)
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and, ne_eq]
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => ⟨by simp, by simp⟩⟩
  unfold ZeroDensityData2.combinedOutput
  change _ = coneSum Finset.univ u
  rw [hMixedLiftUniv.eq_box_pair_erase (Finset.mem_univ none) (Finset.mem_univ (some none)) (by simp), hErasePairEqMap,
    (hMixedLiftUniv.mono (Finset.subset_univ _)).map]
  rfl

theorem card_le_pow_two_of_fixed_squares (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] {κ : ℕ} (h : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 1) := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  simp only [Fintype.card_option]
  push_cast
  rw [pow_succ]
  nlinarith

theorem admissible_modulus_mul_upsilon_sq (E : ZeroDensityData2 L) {m r e : ℕ} (h : E.AdmissibleModulus m r (E.P ^ e)) (h' : E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4)) :
    E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) := by
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h2 : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneLeUpsilon (by norm_num))
  have h4 : E.P ^ e * E.Υ ^ 4 ≤ E.P ^ e * E.Υ ^ 4 * E.Υ := Nat.le_mul_of_pos_right _ hOneLeUpsilon
  refine ⟨le_trans h.1 (by exact_mod_cast h2), le_trans h.2.1 h2, Or.inl ?_⟩
  rcases h'.2.2 with h5 | h5
  · exact le_trans h3 (le_trans h4 h5)
  · exact h5 ▸ h3

theorem nat_cast_val_eq_cast_hom_pow {N r P : ℕ} [NeZero N] (h : P ^ r ∣ N) (x : ZMod N) :
    ((x.val : ℕ) : ZMod (P ^ r)) = ZMod.castHom h (ZMod (P ^ r)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem reduce_mod_pow_extend_family (E : ZeroDensityData2 L) {ι : Type} {r e : ℕ} (hReEq4 : r ≤ e)
    (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e))
    (i : Option (Option ι)) (o : SampleDomain) :
    E.upper_companion r (extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues X Y)
        (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
      E.upper_companion r (extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o := by
  rcases i with _ | _ | z
  · have hPowDvdMulSq : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hReEq4) _
    have hPowDvdMulFourth : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ hReEq4) _
    funext j
    change E.upper_companion (q := E.P ^ e * E.Υ ^ 2) r (E.addLiftedResidues X Y) o j =
      E.upper_companion (q := E.P ^ e * E.Υ ^ 4) r (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) o j
    rw [ShearTransform.reduction_apply_eq_nat_cast, ShearTransform.reduction_apply_eq_nat_cast]
    simp only [ZeroDensityData2.addLiftedResidues, ZeroDensityData2.liftWithHighMod]
    rw [nat_cast_val_eq_cast_hom_pow hPowDvdMulSq, nat_cast_val_eq_cast_hom_pow hPowDvdMulFourth, map_add, map_add, map_natCast, map_natCast, ShearTransform.reduction_apply_eq_nat_cast,
      ← nat_cast_val_eq_cast_hom_pow hPowDvdMulSq]
    push_cast
    rw [map_natCast, ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero, add_comm]
  · rfl
  · rfl

end ZetaTheory.ZeroDensityData2.PairExtension

end
