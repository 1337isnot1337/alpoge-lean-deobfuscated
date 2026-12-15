/- Reading edition
Defines integer translations and partial shifts on residue tuples, proves they are
bijective and compatible with combining residues, and shows the mixed lift preserves
comparison bounds under both operations.
-/

module
public import P.Zeta.M.MixedModulusResidueLift
public import P.Zeta.A.ActionCloseness
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.B.BalancedPullbackActionBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def shiftResidues {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (Q k)) (d : Δ) : ∀ k, ZMod (Q k) :=
  fun k => X k + ((t d k : ℤ) : ZMod (Q k))

def partialShift4 {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) : ∀ k, ZMod (Q k) :=
  fun k => if k.1 ∈ ch then B k else B k + ((X k).val : ZMod (Q k))

namespace MixedLiftEquivariance

open AuxiliaryTheory.PrimeCoordinates.Locality

section PrimeParameters3

theorem val_add_intCast_cast {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) (z : ℤ) :
    (((x + (z : ZMod m)).val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + (z : ZMod n) := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem val_natCast_val_eq {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) :
    (((x.val : ℕ) : ZMod n)).val = x.val := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem translation_bijective {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (d : Δ) : Function.Bijective fun X : (∀ k, ZMod (Q k)) => shiftResidues t X d := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun X k => X k - ((t d k : ℤ) : ZMod (Q k)), fun X => ?_, fun X => ?_⟩ <;>
  · funext k
    simp [shiftResidues]

theorem partialShift_bijective {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (P k)) : Function.Bijective fun B : (∀ k, ZMod (Q k)) => partialShift4 ch B X := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun B k => if k.1 ∈ ch then B k else B k - ((X k).val : ZMod (Q k)), fun B => ?_, fun B => ?_⟩ <;>
  · funext k
    by_cases hk : k.1 ∈ ch <;> simp [partialShift4, hk]

end PrimeParameters3

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' degreeVec : σ → ℕ)

def combineResidues (p : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec) :
    ∀ k : σ × Fin N, ZMod (q k.1) :=
  assembleResidues N ch q q' degreeVec (p.2, splitResidues N ch q q' p.1)

def translatePair {Δ : Type} (t : Δ → σ × Fin N → ℤ)
    (p : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec) (d : Δ) :
    (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec :=
  (shiftResidues t p.1 d, p.2)

theorem combineResidues_translate {Δ : Type} (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0)
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (p : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec) (d : Δ) :
    combineResidues N ch q q' degreeVec (translatePair N ch q q' degreeVec t p d) = shiftResidues t (combineResidues N ch q q' degreeVec p) d := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [combineResidues, translatePair, assembleResidues, splitResidues, shiftResidues, hk, ht d k hk]
  · simp only [combineResidues, translatePair, assembleResidues, splitResidues, shiftResidues, dif_neg hk]
    exact val_add_intCast_cast (by simp [chosenModulus, hk]) _ _

theorem partialShift_combineResidues [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ × Fin N → ℕ}
    (a : ∀ k, ZMod (Q k)) (p : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec) :
    partialShift4 ch a (combineResidues N ch q q' degreeVec p) = partialShift4 ch a p.1 := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [partialShift4, hk]
  · simp only [partialShift4, hk, if_false, combineResidues, assembleResidues, dif_neg hk, splitResidues]
    rw [val_natCast_val_eq (by simp [chosenModulus, hk]) (p.1 k)]

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]

theorem nondegenerate_combineResidues (X : SampleDomain → (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec)
    (hX : Uniform2 X) : Uniform2 fun o => combineResidues N ch q q' degreeVec (X o) := by
  have hX' : Uniform2 (pair2 (fun o => (X o).1) (fun o => (X o).2)) := hX
  obtain ⟨h1, h2, h3⟩ := nondegenerate_pair_iff.mp hX'
  have hi : Indep (fun o => (X o).2) (fun o => splitResidues N ch q q' (X o).1) :=
    h3.symm.mono (factors_through_self _) (fun a b hab => congrArg (splitResidues N ch q q') hab)
  have hp : Uniform2 (pair2 (fun o => (X o).2) (fun o => splitResidues N ch q q' (X o).1)) :=
    nondegenerate_pair_iff.mpr ⟨h2, nondegenerate_splitResidues N ch q q' _ h1, hi⟩
  exact nondegenerate_assembleResidues N ch q q' degreeVec _ hp

def pairedLift {w : Setup2} (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    StructuralData w ((∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec) :=
  TransferCertificate.add (y.comap2 (combineResidues N ch q q' degreeVec) (nondegenerate_combineResidues N ch q q' degreeVec))
    (TransferCertificate.reweight ρ Prod.snd TransferCertificate.topPath)

theorem push_pairedLift_apply_eq {w : Setup2} (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (Z : SampleDomain → ∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) (hDataZ : Uniform2 Z) :
    (TransferCertificate.push (pairedLift N ch q q' degreeVec y ρ)).Y Z = (mixedLift N ch q q' degreeVec y ρ).Y Z := by
  obtain ⟨U, hU, hIndep⟩ := exists_nondegenerate_indep (ChosenDigits N ch q degreeVec) (show Loc Z ∧ _ from hDataZ).1
  have hex : ∃ U : SampleDomain → ChosenDigits N ch q degreeVec, Uniform2 (pair2 Z U) :=
    ⟨U, nondegenerate_pair_iff.mpr ⟨hDataZ, hU, hIndep.symm⟩⟩
  have hs : Uniform2 (pair2 hex.choose Z) := by
    obtain ⟨h1, h2, h3⟩ := nondegenerate_pair_iff.mp hex.choose_spec
    exact nondegenerate_pair_iff.mpr ⟨h2, h1, h3.symm⟩
  rw [mixedLift_apply N ch q q' degreeVec y ρ hex.choose Z hs]
  show TransferCertificate.pushY (pairedLift N ch q q' degreeVec y ρ) Z = _
  unfold TransferCertificate.pushY
  rw [dif_pos hex]
  show stabilizerProj Z (y.Y (fun o => combineResidues N ch q q' degreeVec (Z o, hex.choose o)) ⊞₂
    ((0 : w.A.M.F) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => hex.choose o)) = _
  rw [zero_box]
  rfl

theorem push_pairedLift_approx_mixedLift {w : Setup2} (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    TransferCertificate.ControlledApprox (TransferCertificate.push (pairedLift N ch q q' degreeVec y ρ)) (mixedLift N ch q q' degreeVec y ρ) 0 := by
  intro Z hDataZ
  rw [push_pairedLift_apply_eq N ch q q' degreeVec y ρ Z hDataZ, dist_self]

end Box

end MixedLiftEquivariance

theorem mixedLift_translation_le {w : Setup2} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' degreeVec : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]
    (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Δ : Type} [Fintype Δ] (η : StructuralData w Δ)
    (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0) (δ : ℝ)
    (h : Le (shiftResidues t) y η δ) : Le (shiftResidues t) (mixedLift N ch q q' degreeVec y ρ) η δ := by
  have hb : ∀ d : Δ, Function.Bijective fun a => MixedLiftEquivariance.translatePair N ch q q' degreeVec t a d :=
    fun d => (MixedLiftEquivariance.translation_bijective t d).prodMap Function.bijective_id
  have hF : Le (MixedLiftEquivariance.translatePair N ch q q' degreeVec t)
      (y.comap2 (MixedLiftEquivariance.combineResidues N ch q q' degreeVec) (MixedLiftEquivariance.nondegenerate_combineResidues N ch q q' degreeVec)) η δ := by
    refine ⟨hb, fun A X hAIdentity => ?_⟩
    obtain ⟨hA, hX, hi⟩ := nondegenerate_pair_iff.mp hAIdentity
    have hgA : Uniform2 (pair2 (fun o => MixedLiftEquivariance.combineResidues N ch q q' degreeVec (A o)) X) :=
      nondegenerate_pair_iff.mpr ⟨MixedLiftEquivariance.nondegenerate_combineResidues N ch q q' degreeVec A hA, hX,
        hi.mono (fun a b hab => congrArg (MixedLiftEquivariance.combineResidues N ch q q' degreeVec) hab)
          (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self X)⟩
    have hDetermined10 : (fun o => MixedLiftEquivariance.combineResidues N ch q q' degreeVec (MixedLiftEquivariance.translatePair N ch q q' degreeVec t (A o) (X o))) =
        fun o => shiftResidues t (MixedLiftEquivariance.combineResidues N ch q q' degreeVec (A o)) (X o) :=
      funext fun o => MixedLiftEquivariance.combineResidues_translate N ch q q' degreeVec t ht (A o) (X o)
    have hy := h.2 _ X hgA
    show dist (y.Y (fun o => MixedLiftEquivariance.combineResidues N ch q q' degreeVec (A o)) ⊞₂ η.Y X)
      (y.Y (fun o => MixedLiftEquivariance.combineResidues N ch q q' degreeVec (MixedLiftEquivariance.translatePair N ch q q' degreeVec t (A o) (X o))) ⊞₂
        η.Y X) ≤ δ
    rw [hDetermined10]
    exact hy
  have hP : Le (MixedLiftEquivariance.translatePair N ch q q' degreeVec t)
      (TransferCertificate.reweight ρ Prod.snd (TransferCertificate.topPath : StructuralData w ((∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) ×
        ChosenDigits N ch q degreeVec))) (TransferCertificate.topPath : StructuralData w Δ) 0 :=
    TransferCertificate.BalancedActionPullback.le_reweight_top_of_invariant hb ρ Prod.snd (fun _ _ => rfl)
  have hn : TransferCertificate.ControlledApprox (TransferCertificate.add η TransferCertificate.topPath) η 0 := by
    intro X _
    show dist (η.Y X ⊞₂ (0 : w.A.M.F)) (η.Y X) ≤ 0
    rw [box_zero, dist_self]
  have hH := TransferCertificate.le_of_close_right (TransferCertificate.add_le_two_pow hF hP) hn
  have hTransfer42 := TransferCertificate.le_push_left (actPair := shiftResidues t) (fun d => MixedLiftEquivariance.translation_bijective t d)
    (fun _ _ => rfl) hH
  exact TransferCertificate.le_mono_error2 (TransferCertificate.le_of_close_left hTransfer42 (MixedLiftEquivariance.push_pairedLift_approx_mixedLift N ch q q' degreeVec y ρ)) (by norm_num)

theorem mixedLift_partialShift_le {w : Setup2} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' degreeVec : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (degreeVec α)]
    (y : StructuralData w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Q : σ × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (ξ : StructuralData w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le (partialShift4 ch) ξ y δ) :
    Le (partialShift4 ch) ξ (mixedLift N ch q q' degreeVec y ρ) δ := by
  have hb : ∀ p : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec,
      Function.Bijective fun a : (∀ k, ZMod (Q k)) => partialShift4 ch a p.1 :=
    fun p => MixedLiftEquivariance.partialShift_bijective ch p.1
  have hF : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec) => partialShift4 ch a p.1) ξ
      (y.comap2 (MixedLiftEquivariance.combineResidues N ch q q' degreeVec) (MixedLiftEquivariance.nondegenerate_combineResidues N ch q q' degreeVec)) δ := by
    refine ⟨hb, fun A X hAIdentity => ?_⟩
    obtain ⟨hA, hX, hi⟩ := nondegenerate_pair_iff.mp hAIdentity
    have hNondeg : Uniform2 (pair2 A fun o => MixedLiftEquivariance.combineResidues N ch q q' degreeVec (X o)) :=
      nondegenerate_pair_iff.mpr ⟨hA, MixedLiftEquivariance.nondegenerate_combineResidues N ch q q' degreeVec X hX,
        hi.mono (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self A)
          (fun a b hab => congrArg (MixedLiftEquivariance.combineResidues N ch q q' degreeVec) hab)⟩
    have hDetermined10 : (fun o => partialShift4 ch (A o) (X o).1) =
        fun o => partialShift4 ch (A o) (MixedLiftEquivariance.combineResidues N ch q q' degreeVec (X o)) :=
      funext fun o => (MixedLiftEquivariance.partialShift_combineResidues N ch q q' degreeVec (A o) (X o)).symm
    have hy := h.2 A _ hNondeg
    show dist (ξ.Y A ⊞₂ y.Y (fun o => MixedLiftEquivariance.combineResidues N ch q q' degreeVec (X o)))
      (ξ.Y (fun o => partialShift4 ch (A o) (X o).1) ⊞₂ y.Y (fun o => MixedLiftEquivariance.combineResidues N ch q q' degreeVec (X o))) ≤ δ
    rw [hDetermined10]
    exact hy
  have hP : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) × ChosenDigits N ch q degreeVec) => partialShift4 ch a p.1)
      (TransferCertificate.topPath : StructuralData w (∀ k, ZMod (Q k)))
      (TransferCertificate.reweight ρ Prod.snd (TransferCertificate.topPath : StructuralData w ((∀ k : σ × Fin N, ZMod (chosenModulus N ch q q' k)) ×
        ChosenDigits N ch q degreeVec))) 0 :=
    ⟨hb, fun _ _ _ => le_of_eq (dist_self _)⟩
  have hn : TransferCertificate.ControlledApprox (TransferCertificate.add ξ TransferCertificate.topPath) ξ 0 := by
    intro X _
    show dist (ξ.Y X ⊞₂ (0 : w.A.M.F)) (ξ.Y X) ≤ 0
    rw [box_zero, dist_self]
  have hH := TransferCertificate.le_of_close_left (TransferCertificate.add_le_two_pow hF hP) hn
  have hTransfer42 := TransferCertificate.le_push_right (actPair := partialShift4 ch) (fun _ _ => rfl) hH
  exact TransferCertificate.le_mono_error2 (TransferCertificate.le_of_close_right hTransfer42 (MixedLiftEquivariance.push_pairedLift_approx_mixedLift N ch q q' degreeVec y ρ)) (by norm_num)

end ZetaTheory
