/- Reading edition
Uses injective modular digit encodings to establish nondegeneracy of coupled variables and
bounds coordinatewise disagreement in recombination and renaming by 2/h and 1/h
respectively.
-/

module

public import P.ZeroEstimates.F.FactorizedApproximantNormBounds
public import P.ZeroEstimates.M.ModularDigitCarryEstimates

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ConeTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → RectangleRepresentation g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem mixed_radix_sq_digits_eq_of_cast_eq {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] {v v' : ZMod (h ^ 2)}
    {y y' : ZMod D}
    (he : ((v.val * D + y.val : ℕ) : ZMod (D * h ^ 2)) = ((v'.val * D + y'.val : ℕ) : ZMod (D * h ^ 2))) :
    v = v' ∧ y = y' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have := FrameShift.natCast_zmod_inj_of_lt (FrameShift.dualCore_lt_two_pow (ZMod.val_lt v) y.val_lt)
    (FrameShift.dualCore_lt_two_pow (ZMod.val_lt v') y'.val_lt) he
  obtain ⟨h1, h2⟩ := FrameShift.eq_of_mul_add_eq hD y.val_lt y'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem shifted_digits_eq_of_cast_eq {h D : ℕ} [NeZero h] [NeZero D] {a a' : ZMod h} {l l' : ZMod D} (y : ZMod D)
    (he : ((a.val * D + l.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D)) =
      ((a'.val * D + l'.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D))) : a = a' ∧ l = l' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have hCancel := sub_left_inj.1 he
  have hlt : ∀ {b x : ℕ}, b < h → x < D → b * D + x < h * D := fun hb hx => by
    rw [mul_comm h]; exact FrameShift.dualCore_lt_two_pow hb hx
  have := FrameShift.natCast_zmod_inj_of_lt (hlt a.val_lt l.val_lt) (hlt a'.val_lt l'.val_lt) hCancel
  obtain ⟨h1, h2⟩ := FrameShift.eq_of_mul_add_eq hD l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem nondegenerate_pair2 (ST : FactorizationScaleData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (U : SampleDomain → ∀ α, ZMod (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ZMod ST.h) (L : SampleDomain → ∀ α, ZMod (ST.D α))
    (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀))) :
    Uniform2 (fun ω α => (X ω α, packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.hU2 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.hU2 α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.1 α).val * ST.D α + (p.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))),
      (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, lowerUnit, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', upperUnit2, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hhUpper, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ lowerUnit α = upperUnit2 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := mixed_radix_sq_digits_eq_of_cast_eq e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hUnitEq3 : lowerUnit = upperUnit2 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu hhUpper hl hx hUnitEq3 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hWitness (Equiv.ofBijective f hf))

private theorem nondegenerate_shift (ST : FactorizationScaleData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (U : SampleDomain → ∀ α, ZMod (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ZMod ST.h) (L : SampleDomain → ∀ α, ZMod (ST.D α))
    (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀))) :
    Uniform2 (fun ω α => (shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀) ω α,
      U ω α - ((P * (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀ ω α).val : ℕ) : ZMod (ST.hU2 α)),
      packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let crtCombine : ∀ α, ZMod (ST.h ^ 2) → ZMod (ST.D α) → ZMod (ST.D α * ST.h ^ 2) := fun α a b =>
    ((a.val * ST.D α + b.val : ℕ) : ZMod (ST.D α * ST.h ^ 2))
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.hU2 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.hU2 α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α)))) := fun p =>
    (fun α => (p.1.1 α + ((P * (crtCombine α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (q α)) -
        (((p.2.1.1 α).val : ℕ) : ZMod (q α)),
      p.2.1.1 α - ((P * (crtCombine α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (ST.hU2 α)),
      crtCombine α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, lowerUnit, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', upperUnit2, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hhUpper, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ lowerUnit α = upperUnit2 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, hUEq4, hFrameEq2⟩ := e
        obtain ⟨e1, e2⟩ := mixed_radix_sq_digits_eq_of_cast_eq hFrameEq2
        rw [e1, e2] at eZ hUEq4
        have hSubCancel := sub_left_inj.1 hUEq4
        rw [hSubCancel] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), hSubCancel, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have hUnitEq3 : lowerUnit = upperUnit2 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr hhUpper hl hx hu hUnitEq3 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hWitness (Equiv.ofBijective f hf))

private theorem nondegenerate_pair_shifted_digits (ST : FactorizationScaleData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (U : SampleDomain → ∀ α, ZMod (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ZMod ST.h) (L : SampleDomain → ∀ α, ZMod (ST.D α))
    (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀))) :
    Uniform2 (fun ω α => (X ω α, translationOffset (fun _ => ST.h) ST.D H L Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.hU2 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.h * ST.D α)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.hU2 α)) ×
        ((∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.2.1 α).val * ST.D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, lowerUnit, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', upperUnit2, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hUnitEq3, hy⟩ := he
      subst hr hu hUnitEq3 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := shifted_digits_eq_of_cast_eq (y α) e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hHEq : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx hHEq hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hWitness (Equiv.ofBijective f hf))

theorem nondegenerate_reduction2 (ST : FactorizationScaleData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (U : SampleDomain → ∀ α, ZMod (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ZMod ST.h) (L : SampleDomain → ∀ α, ZMod (ST.D α))
    (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀))) :
    let values4 := packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀
    let Z := shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U values4
    let U₀ : SampleDomain → ∀ α, ZMod (ST.hU2 α) := fun ω α => U ω α - ((P * (values4 ω α).val : ℕ) : ZMod (ST.hU2 α))
    Uniform2 (fun ω α => (Z ω α, U₀ ω α, values4 ω α)) ∧ Uniform2 U₀ ∧
      (∀ α, determinedBy (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, values4 ω α))) ∧
      (∀ α, Uniform2 (pair2 (fun ω => X ω α) (fun ω => values4 ω α))) ∧
      ∀ α, prob (fun ω => lift2 (fun ω => X ω α) ω ≠ lift2 (fun ω => Z ω α) ω + lift2 (fun ω => U₀ ω α) ω) ≤
        4 * (sc.T ^ 40)⁻¹ := by
  intro values4 Z U₀
  have hT : Uniform2 (fun ω α => (Z ω α, U₀ ω α, values4 ω α)) := nondegenerate_shift ST X Rx U V₀ H L Y₀ hWitness
  have hXY : Uniform2 (fun ω α => (X ω α, values4 ω α)) := nondegenerate_pair2 ST X Rx U V₀ H L Y₀ hWitness
  have hUNondegenerate : Uniform2 U := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair hWitness))
  have k : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (values4 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [Z, shiftedX2]
    ring
  refine ⟨hT, ?_, ?_, fun α => (nondegenerate_family_iff.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ZMod (q α) × ZMod (ST.hU2 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.hU2 α)) × (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, hUEq4, hFrameEq2⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + ((P * (values4 ω α).val : ℕ) : ZMod (ST.hU2 α)) := (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + ((P * (values4 ω' α).val : ℕ) : ZMod (ST.hU2 α)) := (sub_add_cancel _ _).symm
      rw [h1, h2, hUEq4, hFrameEq2]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, hFrameEq2]
  · intro α
    have hZNondeg : Uniform2 (fun ω => Z ω α) := Locality.nondegenerate_fst_of_pair ((nondegenerate_family_iff.1 hT).1 α)
    have hUCoordNondeg : Uniform2 (fun ω => U ω α) := (nondegenerate_family_iff.1 hUNondegenerate).1 α
    have hPN : (0 : ℝ) < (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast P.2.pos) (by exact_mod_cast NeZero.pos _)
    have hCardNonneg : (0 : ℝ) ≤ ST.hU2 α := Nat.cast_nonneg _
    have h1 : (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ 40)⁻¹ * ST.hU2 α :=
      calc (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ 4 * (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by linarith
        _ ≤ ST.sc'.τ * ST.hU2 α := ST.hProdLe9 α
        _ ≤ (sc.T ^ 40)⁻¹ * ST.hU2 α := mul_le_mul_of_nonneg_right ST.τ''.2.2.2 hCardNonneg
    have hpos : 0 < sc.T ^ 40 := by
      rcases (show (0 : ℝ) ≤ sc.T ^ 40 by positivity).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, inv_zero, zero_mul] at h1
        linarith
    have h2 : (ST.hU2 α : ℝ) ≤ (sc.T ^ 40)⁻¹ * q α := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact ST.hDivMulLe3 α
    have hb := FrameShift.prob_integerLift_ne_le2 (P := (P : ℕ)) (Y := fun ω => values4 ω α) hZNondeg hUCoordNondeg (fun ω => k ω α) h1 h2
    have hi : (0 : ℝ) ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.2 hpos.le
    exact hb.trans (by linarith)

theorem prob_ne_le_two_div (ST : FactorizationScaleData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (U : SampleDomain → ∀ α, ZMod (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ZMod ST.h) (L : SampleDomain → ∀ α, ZMod (ST.D α))
    (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀))) :
    Uniform2 (combineDigitCoords ST V₀ H L) ∧ ∀ α, prob (fun ω => translatedCoordinate (fun _ => ST.h) ST.D (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀)
      (translationOffset (fun _ => ST.h) ST.D H L Y₀) ω α ≠ combineDigitCoords ST V₀ H L ω α) ≤ 2 / ST.h := by
  have hG : Uniform2 (pair2 U (pair2 V₀ (pair2 H L))) := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair hWitness)
  refine ⟨FrameShift.nondegenerate_digit_combine hG, fun α => ?_⟩
  have hHNondeg : Uniform2 H := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_snd_of_pair (Locality.nondegenerate_snd_of_pair hG))
  have hH : Uniform2 (fun ω => H ω α) := (nondegenerate_family_iff.1 hHNondeg).1 α
  have hb := FrameShift.prob_digit_recombine_ne_le (D := ST.D α) (V₀ := fun ω => V₀ ω α) (L := fun ω => L ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)

theorem prob_ne_le_inv (ST : FactorizationScaleData w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (U : SampleDomain → ∀ α, ZMod (ST.hU2 α))
    (V₀ : SampleDomain → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : SampleDomain → ∀ _ : σ, ZMod ST.h) (L : SampleDomain → ∀ α, ZMod (ST.D α))
    (Y₀ : SampleDomain → ∀ α, ZMod (ST.D α)) (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)))
    (perm6 : RenamingGroup)
    (hRenameZ3 : rename2 perm6 (shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀)) =
      shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀))
    (hRenameU : rename2 perm6 U = U) (hRenameH : rename2 perm6 (translationOffset (fun _ => ST.h) ST.D H L Y₀) = translationOffset (fun _ => ST.h) ST.D H L Y₀)
    (hRenameV : rename2 perm6 (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀) =
      translatedCoordinate (fun _ => ST.h) ST.D (packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀) (translationOffset (fun _ => ST.h) ST.D H L Y₀)) :
    Uniform2 (fun ω α => (X ω α, translationOffset (fun _ => ST.h) ST.D H L Y₀ ω α)) ∧
      ∀ α, prob (fun ω => rename2 perm6 X ω α ≠ shift2 (fun ω => X ω α)
        (fun ω => -((P : ℤ) * ((translationOffset (fun _ => ST.h) ST.D H L Y₀ ω α).val : ℤ))) ω) ≤ 1 / ST.h := by
  refine ⟨nondegenerate_pair_shifted_digits ST X Rx U V₀ H L Y₀ hWitness, fun α => ?_⟩
  have hCoordNondeg : Uniform2 (fun ω => packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    Locality.nondegenerate_snd_of_pair ((nondegenerate_family_iff.1 (nondegenerate_pair2 ST X Rx U V₀ H L Y₀ hWitness)).1 α)
  set values4 := packedCoordinate (fun _ => ST.h) ST.D V₀ Y₀ with hEigen2
  set W := translationOffset (fun _ => ST.h) ST.D H L Y₀ with hW
  set Z := shiftedX2 q ST.hU2 (fun _ => ST.h) ST.D P X U values4 with hDataZ
  have k : ∀ ω, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (values4 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω
    rw [hDataZ]
    simp only [shiftedX2]
    ring
  have hX' : ∀ ω, rename2 perm6 X ω α = X ω α + (((P : ℕ) * (values4 ω α).val : ℕ) : ZMod (q α)) -
      (((P : ℕ) * (values4 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))).val : ℕ) : ZMod (q α)) := by
    intro ω
    have eZ : Z (perm6.1.symm ω) α = Z ω α := congrFun (congrFun hRenameZ3 ω) α
    have hUEq4 : U (perm6.1.symm ω) α = U ω α := congrFun (congrFun hRenameU ω) α
    have hFrameEq2 : values4 (perm6.1.symm ω) α = values4 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun hRenameV ω) α
    show X (perm6.1.symm ω) α = _
    rw [k (perm6.1.symm ω), eZ, hUEq4, hFrameEq2, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := FrameShift.prob_shift_ne_le (X := fun ω => X ω α) (X' := fun ω => rename2 perm6 X ω α)
    (W := fun ω => W ω α) hCoordNondeg hX' hM
  convert hb using 6
  push_cast
  ring

end ZeroEstimates
