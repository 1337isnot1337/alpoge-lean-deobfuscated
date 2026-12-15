/- Reading edition
Shows that the growth predicate at a prime for modular branch data with unipotent lifted
matrices holds exactly when the orbit-point map is injective on the set avoiding excluded
projective points.
-/

module
public import P.AuxiliaryBounds.B.BalancedLatticeSampling
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.G.GeneralPositionOrbitData
public import P.AuxiliaryBounds.I.InjectiveBranchSampleConstruction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.ModularBranchGrowth
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)

theorem isGrowthFunction_iff_orbit_injective (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup RenamingGroup} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : ModularBranchData w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (hMatrixEq3 : ∀ i, D.mappedLift i = !![1, -T.branchSpace (w.decodeTaggedCoefficients β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.Support2 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β b) : ℤ) : ZMod P) ∉ N'') :
    D.Good P ↔ IsInjectiveInSet (GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G) (GeneralPosition2.excludedProjectivePoints (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.SubFamily := hIn hP
  have hι : ∀ x, w.reduceModPrime2 P x = w.ι P hSp x := fun x => by simp [Setup2.reduceModPrime2, hSp]
  set κ : algClosureZMod P := (((T.cappedThreshold P n).val : ℕ) : algClosureZMod P) with hκ
  have hKappaNeZero : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.ackermannBound_isUnit_and_spec hIn hP hn).1
    have hcop : Nat.Coprime (T.cappedThreshold P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.cappedThreshold P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (algClosureZMod P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (algClosureZMod P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (algClosureZMod P) c : algClosureZMod P) : OnePoint (algClosureZMod P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective (mul_right_injective₀ hKappaNeZero (OnePoint.coe_injective h))
  have hMapEqComp : D.branchSpace P = e ∘ f := by
    funext i
    simp only [ModularBranchData.branchSpace, hMatrixEq3 i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.iota_branchSpace_eq hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (PrimeFieldClosure (P : ℕ)) := fun c => embed2 (K := PrimeFieldClosure (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((embed2 (K := PrimeFieldClosure (P : ℕ)) (P : ℕ)).injective h)
  have hd : GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G ∘ y = r ∘ f := rfl
  unfold ModularBranchData.Good IsInjectiveInSet
  rw [hMapEqComp, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ GeneralPosition2.excludedProjectivePoints (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end ZeroEstimates.Field.Quantitative2.ModularBranchGrowth
