/- Reading edition
Proves invariance of the support fibre limit at zero under nonzero rescaling of distinct
nodes and decomposes a paired cone sum into two shifted digit sums.
-/

module
public import P.AuxiliaryBounds.B.BranchCertificateConstruction
public import P.AuxiliaryBounds.S.ShiftedHeightResidueRescaling
public import P.AuxiliaryBounds.F.FibreInterpolationAndPrimePowerLifts
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace PadicLift2

open Classical in
theorem supportFiberLimit_smul_invariant {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    supportFiberLimit p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      supportFiberLimit p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have hGammaMatrix : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, hGammaMatrix]
    simp
  have key := supportFiberLimit_GL_invariant (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply supportFiberLimit_congr
  intro v hMemImage
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hMemImage
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end PadicLift2

namespace Setup2.BranchCertificate
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)
variable {H' k : ℕ} {G : Subgroup RenamingGroup} [Fintype G]

theorem pair_eval_eq_digit_sum_add {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 (pair2 (E 0) (E 1))) :
    w.toBase5.coneSum2 P n ![a, c] E =
      (w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) n c (T.rescale6 P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.cappedThreshold P n * (T.reducedH P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.ackermannBound_isUnit_and_spec hIn hP hn).1.mul ?_
    have h := T.logHeight_isUnit (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.reducedH P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.rescale6 P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [ZeroEstimates.Field.Quantitative2.Setup2.BranchCertificate.rescale6, hu']
  rw [h2, ZeroEstimates.Cone.layered_digit_sum_mul_unit (w.sys P h7) hc u (Uniform2.snd hE)]
  simp only [ZeroEstimates.Setup2.coneSum2, DigitPartitions.finsetBoxSum_split_pair, ZeroEstimates.Setup2.cone2, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

theorem branch_fiber_estimate (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : IsDecreasingProfile n om)
    {E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 (pair2 (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (hHouseLeYSq : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.branchSpace (w.decodeTaggedCoefficients β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (hBranchNeZero : ∀ b : Bool × (w.D → Fin H'), T.branchSpace (w.decodeTaggedCoefficients β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (hGrowth19 : (T.branchTestFamily (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x).Good P) :
    (T.branchTestFamily (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x).branchAverage P (w.A.res P)
        (w.toBase5.coneSum2 P n ![om, om] E) =
      (w.core P).shiftIncrement (((k : ℝ) * t).toNNReal⁻¹ •
        (sampledProjectiveLimit (P : ℕ) (GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G)
          (GeneralPosition2.orbitFieldElement (w.sys P h7) n om (E 0) (T.rescale6 P n (E 1)) t e (w.branchIndexSet Y N') G (T.integerBranchValue β N' ∘ w.decodeTaggedCoefficients β))
          (T.injectiveOrDefault β hk x)).eval2 ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) := by
  set D := T.branchTestFamily (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ hHouseLeYSq hBranchNeZero x with hDDef
  set x' := T.injectiveOrDefault β hk x with hx'
  have hPIn : P ∈ w.SubFamily := hIn hP
  set c : Fin k → ℤ := fun j => T.normalizedBranchResidue P n (w.decodeTaggedCoefficients β (x' j).1) with hc
  set residueScalar : algClosureZMod P := (((T.cappedThreshold P n).val : ℕ) : algClosureZMod P) with hCastEq14
  have hMatrixEq : ∀ j, D.mappedLift j = !![1, -T.branchSpace (w.decodeTaggedCoefficients β (x' j).1); 0, 1] := fun j => rfl
  have hBranchValue : ∀ j, D.branchSpace P j = ((residueScalar * ((c j : ℤ) : algClosureZMod P) : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
    intro j
    simp [ModularBranchData.branchSpace, hMatrixEq, Setup2.reduceModPrime2, hPIn, T.iota_branchSpace_eq hIn hP hn, hCastEq14, hc]
  have hScalarNeZero : residueScalar ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.ackermannBound_isUnit_and_spec hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [hCastEq14, CharP.cast_eq_zero_iff (algClosureZMod P) (P : ℕ)] at h0
    have hValCoprimeP : Nat.Coprime (T.cappedThreshold P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd hValCoprimeP.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hGrowth19.1
    rw [hBranchValue a, hBranchValue b]
    exact congrArg (fun y : algClosureZMod P => ((residueScalar * y : algClosureZMod P) : OnePoint (algClosureZMod P))) hab
  have hCompositionEq : ∀ j, GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G (x' j) =
      (((c j : ℤ) : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ))) := by
    intro j
    simp [GeneralPosition2.orbitPoint5, embed2, hc]
  have hu := T.pair_eval_eq_digit_sum_add h7 hIn hP hn hom hom hE
  have hThetaRealPos : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have hFEq : ∀ j, (w.A.res P).F (D.secondPath j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : RenamingGroup) • indexElement (w.A.res P) (w.branchIndexSet Y N')) := by
    intro j
    show (w.A.res P).F (((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).scale_transfer_props ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : RenamingGroup).1) = _
    obtain ⟨I, hI⟩ := negStep_top_adapted (w.branchIndexSet Y N')
    have hps : ((PartitionPath.negStep ⊤ (w.branchIndexSet Y N')).scale_transfer_props ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).IsAdapted2 := ⟨I, hI.scale_transfer_props hThetaRealPos⟩
    rw [← EquivariantModel.actOn_embed _ _ hps, EquivariantModel.scale _ _ _ hθ.ne' ⟨I, hI⟩, EquivariantModel.actOn_smul,
      EquivariantModel.smul_eq_actOn]
    rfl
  have hKerEq : ∀ l, Setoid.ker (T.integerBranchValue β N' l) = Setoid.ker (T.affineBranchValue β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (integerRingEncoding L).injective.eq_iff
  have hPartitionEq : ∀ l, (w.core P).shiftIncrement (partitionValue (w.core P).W' (T.integerBranchValue β N' l)) =
      (w.A.res P).F (PartitionPath.F (Setoid.ker (T.affineBranchValue β N' l))) := by
    intro l
    have h := Core.pushforward_partition_element (w.core P) (T.loc_isogenyPartition β (N' := N') l)
    unfold partitionValue at h ⊢
    rw [hKerEq]
    exact h
  have hpj : ∀ j, D.scaledPartitionFamily j = PartitionPath.F (Setoid.ker (T.affineBranchValue β N' (w.decodeTaggedCoefficients β (x' j).1))) := fun j => rfl
  have hScaledSumEq : (fun j => t.toNNReal • ((w.toBase5.coneSum2 P n ![om, om] E ⊞₂ (w.A.res P).F (D.scaledPartitionFamily j)) ⊞₂
      (w.A.res P).F (D.secondPath j))) = fun j => (w.core P).shiftIncrement
        (GeneralPosition2.orbitFieldElement (w.sys P h7) n om (E 0) (T.rescale6 P n (E 1)) t e (w.branchIndexSet Y N') G (T.integerBranchValue β N' ∘ w.decodeTaggedCoefficients β)
          (x' j)) := by
    funext j
    rw [hFEq j, hu, hpj j, ← hPartitionEq]
    simp only [GeneralPosition2.orbitFieldElement, digitPairSum, Core.shift_increment_smul, Core.shift_increment_box, Core.shift_increment_renaming_smul2, shift_increment_index_element2, Function.comp]
    rfl
  have hBranchEq : D.branchSpace P = fun j => ((residueScalar * ((c j : ℤ) : algClosureZMod P) : algClosureZMod P) : OnePoint (algClosureZMod P)) := funext hBranchValue
  unfold ModularBranchData.branchAverage sampledProjectiveLimit
  rw [generic_fiber_projective_limit, Core.shift_increment_smul]
  congr 1
  rw [hBranchEq]
  refine (PadicLift2.supportFiberLimit_smul_invariant (P : ℕ) residueScalar hScalarNeZero (fun j => ((c j : ℤ) : algClosureZMod P)) hinj
    (fun j => t.toNNReal • ((w.toBase5.coneSum2 P n ![om, om] E ⊞₂ (w.A.res P).F (D.scaledPartitionFamily j)) ⊞₂
      (w.A.res P).F (D.secondPath j)))).trans ?_
  refine (ZeroEstimates.supportFiberLimit_image_eq_fibreInterp (P : ℕ) (fun j => (((c j : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.toBase5.coneSum2 P n ![om, om] E ⊞₂ (w.A.res P).F (D.scaledPartitionFamily j)) ⊞₂
      (w.A.res P).F (D.secondPath j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).shiftIncrement (ZeroEstimates.supportFiberLimit_image_eq_fibreInterp (P : ℕ)
    (fun j => GeneralPosition2.orbitPoint5 (P : ℕ) (T.normalizedBranchResidue P n ∘ w.decodeTaggedCoefficients β) G (x' j)) c hCompositionEq fun j =>
      GeneralPosition2.orbitFieldElement (w.sys P h7) n om (E 0) (T.rescale6 P n (E 1)) t e (w.branchIndexSet Y N') G (T.integerBranchValue β N' ∘ w.decodeTaggedCoefficients β)
        (x' j))).symm
  rw [shift_increment_fibre_interp_int (w.core P) c hinj]
  exact congrArg (fun z => hDataZ (P : ℕ) c z 0) hScaledSumEq

end Setup2.BranchCertificate

end ZeroEstimates.Field.Quantitative2
