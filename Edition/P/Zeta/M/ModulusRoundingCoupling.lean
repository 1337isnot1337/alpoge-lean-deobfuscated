/- Reading edition
Rounds a modulus q down to a multiple of d while preserving joint nondegeneracy and
bounding the probability of unequal integer lifts by d/q.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.D.DigitShiftBijectionAndProbabilities
public import P.ZeroEstimates.C.ConeShiftInvarianceAndReductionError

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.ModulusRounding2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality

theorem exists_nondegenerate_truncated_pair {Γ : Type} [Fintype Γ] {q d s : ℕ} [NeZero q] [NeZero d] [NeZero s] (hDLeQ : d ≤ q)
    (hs : s = q / d) {B : SampleDomain → Γ} {X : SampleDomain → ZMod q} (hBX : Uniform2 (pair2 B X)) :
    ∃ X' : SampleDomain → ZMod (d * s), Uniform2 (pair2 B X') ∧ prob (fun o => lift2 X o ≠ lift2 X' o) ≤ (d : ℝ) / q := by
  classical
  have hDSLeQ : d * s ≤ q := by rw [hs]; exact Nat.mul_div_le q d
  have hQSubDSLeD : q - d * s ≤ d := by
    rw [hs]
    have h1 := Nat.div_add_mod q d
    have h2 := Nat.mod_lt q (Nat.pos_of_ne_zero (NeZero.ne d))
    have h3 : d * (q / d) ≤ q := Nat.mul_div_le q d
    omega
  let φ : ZMod q × ZMod (d * s) → ZMod (d * s) × ZMod q := fun p =>
    if p.1.val < d * s then (((p.1.val : ℕ) : ZMod (d * s)), ((p.2.val : ℕ) : ZMod q)) else (p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨x1, e1⟩ ⟨xRight, e2⟩ h
    have he1 : e1.val < q := lt_of_lt_of_le (ZMod.val_lt e1) hDSLeQ
    have hRightValLtQ : e2.val < q := lt_of_lt_of_le (ZMod.val_lt e2) hDSLeQ
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have ha' := congrArg ZMod.val ha
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at ha'
      rw [ZMod.val_natCast_of_lt he1, ZMod.val_natCast_of_lt hRightValLtQ] at hb'
      exact Prod.ext (ZMod.val_injective q ha') (ZMod.val_injective _ hb')
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt he1] at hb'
      have := ZMod.val_lt e1
      omega
    · obtain ⟨-, hb⟩ := Prod.mk.inj h
      have hb' := congrArg ZMod.val hb
      rw [ZMod.val_natCast_of_lt hRightValLtQ] at hb'
      have := ZMod.val_lt e2
      omega
    · obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext hb ha
  have hcard : Fintype.card (ZMod q × ZMod (d * s)) = Fintype.card (ZMod (d * s) × ZMod q) := by
    simp only [Fintype.card_prod, ZMod.card, mul_comm]
  let phiEquiv := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard⟩)
  obtain ⟨E, hE, hEIndep⟩ := exists_nondegenerate_indep (ZMod (d * s)) (Z := pair2 B X) hBX.1
  have hTripleNondegenerate : Uniform2 (pair2 (pair2 B X) E) := nondegenerate_pair_iff.2 ⟨hBX, hE, hEIndep.symm⟩
  let Ψ : (Γ × ZMod q) × ZMod (d * s) ≃ (Γ × ZMod (d * s)) × ZMod q :=
    ((Equiv.prodAssoc Γ (ZMod q) (ZMod (d * s))).trans (Equiv.prodCongr (Equiv.refl Γ) phiEquiv)).trans
      (Equiv.prodAssoc Γ (ZMod (d * s)) (ZMod q)).symm
  have hΨ := nondegenerate_comp_equiv hTripleNondegenerate Ψ
  refine ⟨fun o => (φ (X o, E o)).1, ?_, ?_⟩
  · have h2 : Uniform2 (pair2 (pair2 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) := by
      have heq : (pair2 (pair2 B fun o => (φ (X o, E o)).1) fun o => (φ (X o, E o)).2) =
          fun ω => Ψ (pair2 (pair2 B X) E ω) := by
        funext ω
        first | rfl | simp [pair, Ψ, phiEquiv]
      rw [heq]; exact hΨ
    exact nondegenerate_fst_of_pair h2
  · have himp : ∀ o, lift2 X o ≠ lift2 (fun o => (φ (X o, E o)).1) o → d * s ≤ (X o).val := by
      intro o h
      by_contra hlt
      push_neg at hlt
      apply h
      simp only [lift2, φ, if_pos hlt]
      rw [ZMod.val_natCast_of_lt hlt]
    refine le_trans (ZeroEstimates.probability_mono himp) ?_
    have hPairAux := nondegenerate_snd_of_pair hBX
    have hc := ZeroEstimates.PairConstruction.prob_le_card_div_of_uniform hPairAux (fun x : ZMod q => d * s ≤ x.val) d (by
      intro _
      calc (Finset.univ.filter fun x : ZMod q => d * s ≤ x.val).card
          ≤ (Finset.Ico (d * s) q).card := by
            refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_)
              (fun b _ b' _ h => ZMod.val_injective q h)
            have hb' := (Finset.mem_filter.1 hb).2
            have hlt := ZMod.val_lt b
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        _ = q - d * s := Nat.card_Ico _ _
        _ ≤ d := hQSubDSLeD)
    rwa [ZMod.card] at hc

end ZetaTheory.SelectedCoordinatePairs.ModulusRounding2
