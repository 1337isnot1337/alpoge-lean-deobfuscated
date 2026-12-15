/- Reading edition
Establishes binomial bijectivity and the single-stage contraction identity, then bounds
the approximation error for a cone sum formed from transformed prime-power residues.
-/

module

public import P.Zeta.J.JoinedDigitBinomialTransform
public import P.Zeta.C.ChainContractionOfTwistedCones
public import P.Zeta.S.SignedDigitCorrectionTransport
public import P.ZeroEstimates.I.IndexEquivalenceInvariance
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialDigitTransfer.SingleStageContraction

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem binomial_transform_bijective2 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (ProjectiveLineShells.binomialMatrix (r := r) s) := by
  have hu : IsUnit (ProjectiveLineShells.pascalShiftMatrix r s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [ProjectiveLineShells.pascalShiftMatrix]
    · intro i l hli
      simp [ProjectiveLineShells.pascalShiftMatrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]
  have hs : Function.Surjective (ProjectiveLineShells.pascalShiftMatrix r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 hu
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem contract_chain_zero_eq_single {K : Type} [Field K] (W : EquivariantModel K) (B : Fin (0 + 1) → SignedDigitExpansion) (ϱ : ℝ≥0)
    (y : W.M.F) : ZetaTheory.GridApproximation.contractChain W B ϱ y = ZetaTheory.GridApproximation.addScaledSignedDigits W (B 0) ϱ y := by
  first | rfl | simp [ZetaTheory.GridApproximation.contractChain, List.finRange_succ] | simp [ZetaTheory.GridApproximation.contractChain]

def splitPowerCoordinates (κ : Type) (r : ℕ) (D γ : Type) : (κ × Fin (r + 1) → D → γ) ≃ (Fin 1 × κ → Fin (r + 1) × D → γ) where
  toFun f x idx22 := f (x.2, idx22.1) idx22.2
  invFun g ν j := g (0, ν.1) (ν.2, j)
  left_inv f := rfl
  right_inv g := by
    funext x idx22
    rcases x with ⟨a, k⟩
    rw [Fin.fin_one_eq_zero a]

theorem single_stage_binomial_dist_le {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hQMul2 : q₃ = q₂ * m)
    (hcard : (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) ≤ S) (hEventually17 : PrimePowersSmallRelativeToModulus ω S n q₂)
    (hQSpec9 : SizeParams ω S n fun _ : κ × Fin (r + 1) × w.D => q₃) (v : ℤ)
    (Z : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D q₂) (U : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D m)
    (hZU : Uniform2 (pair2 (fun o ν => Z ν o) fun o ν => U ν o)) (expansion7 : SignedDigitExpansion) (hIsExpansion : expansion7.Is fun o ν => U ν o)
    (hoff : expansion7.isLocalOffBlock fun o ν => Z ν o) {P : Nat.Primes} (hP : P ∈ ω.S)
    (F₀ : κ × Fin (r + 1) → SampleDomain → w.D → ZMod ((P : ℕ) ^ n))
    (Q : κ × Fin (r + 1) → SampleDomain → w.D → Fin (q₂ / (P : ℕ) ^ n))
    (hNondegFQT : Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) fun o ν => U ν o))
    (hX : ∀ x j, prob (fun o => (((Z x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q₂)
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ ν : κ × Fin (r + 1) × w.D, ZeroEstimates.IsDecreasingProfile n (A ν.1 ν.2.1)) (ϱ : ℝ≥0)
    (hToNNRealLe : (ϱ : ℝ) ≤ S) (hGammaLe10 : ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ)
    (ψ : κ × Fin (r + 1) × w.D → (κ × Fin (r + 1) → ResidueVector w.D m) → ZMod ((P : ℕ) ^ n)) :
    dist (addScaledSignedDigits (w.A.res P) expansion7 ϱ (w.toBase5.coneSum2 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1)
        (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)))
      (w.toBase5.coneSum2 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
          ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1)) ≤
      6 * S ^ (-13 : ℝ) := by
  classical
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.pos.ne'⟩
  haveI := (w.core P).dense
  let coordinateEquiv : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    Equiv.ofBijective _ (binomial_transform_bijective2 r (v : ZMod ((P : ℕ) ^ n)))
  let productIndexEquiv : (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f idx22 => coordinateEquiv (fun l => f (l, idx22.2)) idx22.1
      invFun := fun f idx22 => coordinateEquiv.symm (fun l => f (l, idx22.2)) idx22.1
      left_inv := fun f => by funext idx22; simp
      right_inv := fun f => by funext idx22; simp }
  let uncurryEquiv : (κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) ≃ (κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f ν => coordinateEquiv (fun l => f (ν.1, l) ν.2.2) ν.2.1
      invFun := fun g ν j => coordinateEquiv.symm (fun i => g (ν.1, i, j)) ν.2
      left_inv := fun f => by funext ν j; simp
      right_inv := fun g => by funext ν; simp }
  let Ψ : (κ × Fin (r + 1) → ResidueVector w.D m) → κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) := fun t ν => ψ ν t
  let e : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) ≃ κ × Fin (r + 1) × w.D :=
    { toFun := fun i => (i.1.2, i.2.1, i.2.2)
      invFun := fun ν => ((0, ν.1), (ν.2.1, ν.2.2))
      left_inv := by
        rintro ⟨⟨a, k⟩, l, j⟩
        rw [Fin.fin_one_eq_zero a]
      right_inv := fun _ => rfl }
  let X : Fin (0 + 1) × κ → SampleDomain → Fin (r + 1) × w.D → ZMod q₂ := fun x o idx22 => Z (x.2, idx22.1) o idx22.2
  let T : SampleDomain → (κ × Fin (r + 1) → ResidueVector w.D m) := fun o ν => U ν o
  let indexedFamily : Fin (0 + 1) × κ → SampleDomain → Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n) :=
    fun x o idx22 => F₀ (x.2, idx22.1) o idx22.2
  let Q' : Fin (0 + 1) × κ → SampleDomain → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n) :=
    fun x o idx22 => Q (x.2, idx22.1) o idx22.2
  let A' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ℕ → ℝ → ℝ≥0 := fun i => A i.1.2 i.2.1
  let φ' : (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → (κ × Fin (r + 1) → ResidueVector w.D m) →
      ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n)) →
      (Fin (0 + 1) × κ → Fin (r + 1) × w.D → Fin (q₂ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n) :=
    fun i t _ _ => ψ (e i) t
  have hLocT : Loc T := hZU.1.comp Prod.snd
  have hU' : Uniform2 (pair2 (fun o x => X x o) T) := by
    have h := Locality.nondegenerate_comp_equiv hZU ((splitPowerCoordinates κ r w.D (ZMod q₂)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have hNestedPairNondegenerate : Uniform2 (pair2 (pair2 (fun o x => indexedFamily x o) fun o x => Q' x o) T) := by
    have h := Locality.nondegenerate_comp_equiv hNondegFQT
      (((splitPowerCoordinates κ r w.D _).prodCongr (splitPowerCoordinates κ r w.D _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  have hIndexCardLeS : (Fintype.card ((Fin (0 + 1) × κ) × (Fin (r + 1) × w.D)) : ℝ) ≤ S := by
    rw [Fintype.card_congr e]
    exact hcard
  have hPairHLeSSq : H (pair2 (fun o x => X x o) T) ≤ S ^ 2 := by
    refine (ZeroEstimates.entropy_le_log_card hU'.1).trans ?_
    have hProductFunctionCard : Fintype.card ((Fin (0 + 1) × κ → Fin (r + 1) × w.D → ZMod q₂) × (κ × Fin (r + 1) → ResidueVector w.D m)) =
        q₃ ^ Fintype.card (κ × Fin (r + 1) × w.D) := by
      rw [hQMul2]
      simp only [ResidueVector, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    rw [hProductFunctionCard, Nat.cast_pow, Real.log_pow]
    have hLogQNonneg : 0 ≤ Real.log (q₃ : ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    by_cases hNonzero : Nonempty (κ × Fin (r + 1) × w.D)
    · have hl : Real.log (q₃ : ℝ) ≤ S := (hQSpec9 hNonzero.some).1
      calc (Fintype.card (κ × Fin (r + 1) × w.D) : ℝ) * Real.log q₃ ≤ S * S :=
            mul_le_mul hcard hl hLogQNonneg (by linarith)
        _ = S ^ 2 := by ring
    · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hNonzero)]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hB' : ∀ l : Fin (0 + 1), expansion7.Is (pair2 T fun o (x : {x : Fin (0 + 1) × κ // x.1 < l}) => X x o) := by
    intro l
    unfold SignedDigitExpansion.Is at hIsExpansion ⊢
    rw [← hIsExpansion]
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      exact congrArg Prod.fst h
    · intro h
      refine Prod.ext h (funext fun x => absurd x.2 ?_)
      have h1 : x.1.1 = l := Fin.ext (by have := x.1.1.isLt; have := l.isLt; omega)
      rw [h1]
      exact lt_irrefl _
  have hRestrictedX : ∀ l : Fin (0 + 1), expansion7.isLocalOffBlock fun o (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) => X x o := by
    intro l
    refine ⟨hoff.1.comp (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (idx22 : Fin (r + 1) × w.D) =>
      z (x.1.2, idx22.1) idx22.2), fun a b hab => ?_⟩
    have h := hoff.2 hab
    rw [Setoid.ker_def] at h ⊢
    exact congrArg (fun z (x : {x : Fin (0 + 1) × κ // l ≤ x.1}) (idx22 : Fin (r + 1) × w.D) =>
      z (x.1.2, idx22.1) idx22.2) h
  have hSystemEstimate := dist_contractChain_twisted_cone_le (w.toBase5.sys P h7) hS (hEventually17 P hP) hIndexCardLeS X hU' hPairHLeSSq (fun _ => expansion7) hB' hRestrictedX
    indexedFamily Q' hNestedPairNondegenerate (fun x j => hX (x.2, j.1) j.2) productIndexEquiv A' (fun i => hA (e i)) ϱ hToNNRealLe (fun i μ _ => hGammaLe10 (e i) μ)
    (fun _ => 1) φ' (fun _ _ _ _ _ _ _ _ => rfl)
  rw [contract_chain_zero_eq_single] at hSystemEstimate
  simp only [Units.val_one, one_mul] at hSystemEstimate
  have hForallE : ∀ E : SampleDomain → (Fin (0 + 1) × κ) × (Fin (r + 1) × w.D) → ZMod ((P : ℕ) ^ n),
      w.toBase5.coneSum2 P n A' (fun i o => E o i) = (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n A' E) := by
    intro E
    simp only [ZeroEstimates.Setup2.coneSum2, ZeroEstimates.Cone.coneSum2, ZeroEstimates.shift_finsetBoxSum]
    congr 1
    funext i
    simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
  have hTripleNondegenerate : Uniform2 fun o (ν : κ × Fin (r + 1) × w.D) =>
      ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 :=
    Locality.nondegenerate_comp_equiv hNondegFQT.toPaired.toPaired uncurryEquiv
  have hTripleNondegenerate2 : Uniform2 fun o (ν : κ × Fin (r + 1) × w.D) =>
      ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o := by
    let Φ : ((κ × Fin (r + 1) → w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → ResidueVector w.D m) ≃
        ((κ × Fin (r + 1) × w.D → ZMod ((P : ℕ) ^ n)) × (κ × Fin (r + 1) → w.D → Fin (q₂ / (P : ℕ) ^ n))) ×
        (κ × Fin (r + 1) → ResidueVector w.D m) :=
      { toFun := fun z => ((uncurryEquiv z.1.1 + Ψ z.2, z.1.2), z.2)
        invFun := fun z => ((uncurryEquiv.symm (z.1.1 - Ψ z.2), z.1.2), z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    have h := Locality.nondegenerate_comp_equiv hNondegFQT Φ
    have h2 : Uniform2 (pair2 (pair2 (fun o (ν : κ × Fin (r + 1) × w.D) =>
        ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o)
        fun o x => Q x o) T) := by
      convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
    exact h2.toPaired.toPaired
  have L1 : w.toBase5.coneSum2 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1 + ψ ν fun x => U x o) =
      (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n A' fun o i =>
        productIndexEquiv (indexedFamily i.1 o) i.2 + φ' i (T o) (fun j => productIndexEquiv (indexedFamily j.1 o) j.2) fun x => Q' x o) := by
    rw [← ZeroEstimates.Setup2.layered_digit_sum_family_reindex w.toBase5 P n e hA hTripleNondegenerate2]
    exact hForallE (fun o i =>
        productIndexEquiv (indexedFamily i.1 o) i.2 + φ' i (T o) (fun j => productIndexEquiv (indexedFamily j.1 o) j.2) fun x => Q' x o)
  have L2 : w.toBase5.coneSum2 P n (fun ν : κ × Fin (r + 1) × w.D => A ν.1 ν.2.1) (fun (ν : κ × Fin (r + 1) × w.D) o =>
        ProjectiveLineShells.binomialMatrix (v : ZMod ((P : ℕ) ^ n)) (fun l => F₀ (ν.1, l) o ν.2.2) ν.2.1) =
      (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n A' fun o i => productIndexEquiv (indexedFamily i.1 o) i.2) := by
    rw [← ZeroEstimates.Setup2.layered_digit_sum_family_reindex w.toBase5 P n e hA hTripleNondegenerate]
    exact hForallE (fun o i => productIndexEquiv (indexedFamily i.1 o) i.2)
  rw [L1, L2]
  show dist (addScaledSignedDigits (w.toBase5.A.res P) expansion7 ϱ _) _ ≤ _
  rw [← SignedDigitTransport.map_signed_digit_correction (w.toBase5.core P) hIsExpansion hLocT ϱ, (w.toBase5.core P).isometry_pushforward.dist_eq]
  exact hSystemEstimate.trans_eq (by norm_num)

end ZetaTheory.GridApproximation.BinomialDigitTransfer.SingleStageContraction
