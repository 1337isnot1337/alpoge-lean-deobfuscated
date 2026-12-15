/- Reading edition
Splits a stacked family over a single plane into a sum of its two coordinates and
establishes nondegeneracy and small mismatch probabilities for the expanded and sheared
coordinates.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.Approximation15

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem event_measure_mono5 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem nondegenerate_coord5 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : SampleDomain → ∀ α, ZMod (q α)} (hDataZ : Uniform2 Z) (α : τ) : Uniform2 fun o => Z o α := by
  have hb : isBalancedMap (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    uniform_fibers_surjective_add_hom _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact hDataZ.comp hb

private theorem prob_le_card_div_of_val_mem {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : FiniteEntropy.prob P ≤ (s.card : ℝ) / n := by
  classical
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem stack_eq_up_add_lo (e : PairDecomposition Unit Empty σ) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, StructuralData w (Γ α))
    (Z : SampleDomain → ∀ α, Γ α) :
    (StructuralData.stack F).Y Z = (F (e.up ())).Y (fun o => Z o (e.up ())) ⊞₂ (F (e.lo ())).Y (fun o => Z o (e.lo ())) := by
  have hNonzero : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset σ) = {e.up (), e.lo ()} := by
    ext α
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · left; rfl
      · right; rfl
    · exact x.elim
  show StructuralData.lowerProfile F Z = _
  unfold StructuralData.lowerProfile
  rw [huniv, AuxiliaryTheory.PrimeCoordinates.DigitPartitions.finsetBoxSum_pair hNonzero]

theorem expansion_pair_properties (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi) {Hn T : ℝ}
    (hHLower2 : 1 ≤ Hn) (hwH : (wi : ℝ) ≤ Hn) (hT : 1 ≤ T) (hQ : Hn * T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()))
    {X' : SampleDomain → Box (e.scaledModuli a Q)} (hX' : Uniform2 X') :
    Uniform2 (pair2 (fun o => e.ex a wi (X' o) (e.up ())) (fun o => e.ex a wi (X' o) (e.lo ()))) ∧
      (∀ o, ((e.recoveredLowerValue a (X' o) () : ℕ) : ZMod (Q (e.lo ()))) = e.ex a wi (X' o) (e.lo ())) ∧
      prob (fun o => ((X' o (e.up ())).val : ℤ) ≠
        (a : ℤ) * (((e.ex a wi (X' o) (e.up ())).val : ℤ) + wi * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) +
          ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ 2 * (T ^ 4)⁻¹ ∧
      ∀ s : ℤ, 0 ≤ s → (s : ℝ) ≤ Hn →
        prob (fun o => ((e.shearMatrix s (e.ex a wi (X' o)) (e.up ())).val : ℤ) ≠
          ((e.ex a wi (X' o) (e.up ())).val : ℤ) + s * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ (T ^ 4)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  have hNonzero : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have hSymmUpEq : e.symm (e.up ()) = Sum.inl ((), 0) := e.symm_apply_apply _
  have hSymmLoEqInl : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  have hUpModulus : e.scaledModuli a Q (e.up ()) = a * Q (e.up ()) := by simp [PairDecomposition.scaledModuli, hSymmUpEq]
  have hLoModulus : e.scaledModuli a Q (e.lo ()) = Q (e.lo ()) / a := by simp [PairDecomposition.scaledModuli, hSymmLoEqInl]
  have hExUp : ∀ X : Box (e.scaledModuli a Q),
      e.ex a (n : ℤ) X (e.up ()) = ((e.recoveredUpperValue a n X () : ℤ) : ZMod (Q (e.up ()))) := by
    intro X; simp [PairDecomposition.ex, hSymmUpEq]
  have hExLo : ∀ X : Box (e.scaledModuli a Q),
      e.ex a (n : ℤ) X (e.lo ()) = ((e.recoveredLowerValue a X () : ℕ) : ZMod (Q (e.lo ()))) := by
    intro X; simp [PairDecomposition.ex, hSymmLoEqInl]
  have hLoValLtDiv : ∀ X : Box (e.scaledModuli a Q), (X (e.lo ())).val < Q (e.lo ()) / a := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.lo ()))) hLoModulus
  have hUpValLt : ∀ X : Box (e.scaledModuli a Q), (X (e.up ())).val < a * Q (e.up ()) := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.up ()))) hUpModulus
  have hLoCoordLt : ∀ X : Box (e.scaledModuli a Q), e.recoveredLowerValue a X () < Q (e.lo ()) := by
    intro X
    have hr : (X (e.up ())).val % a < a := Nat.mod_lt _ ha.1
    have hd : a * (Q (e.lo ()) / a) = Q (e.lo ()) := Nat.mul_div_cancel' (ha.2 ())
    have h1 : a * ((X (e.lo ())).val + 1) ≤ a * (Q (e.lo ()) / a) := Nat.mul_le_mul_left _ (hLoValLtDiv X)
    rw [hd, Nat.mul_add, Nat.mul_one] at h1
    unfold PairDecomposition.recoveredLowerValue
    linarith
  have hExLoVal : ∀ X : Box (e.scaledModuli a Q), (e.ex a (n : ℤ) X (e.lo ())).val = e.recoveredLowerValue a X () := by
    intro X; rw [hExLo, ZMod.val_natCast, Nat.mod_eq_of_lt (hLoCoordLt X)]
  have hE : Uniform2 fun o => e.ex a (n : ℤ) (X' o) := hX'.comp (e.ex_balanced ha _)
  refine ⟨?_, fun o => (hExLo (X' o)).symm, ?_, ?_⟩
  · let g : Box Q →+ ZMod (Q (e.up ())) × ZMod (Q (e.lo ())) :=
      (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.up ())).prod
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.lo ()))
    have hg : isBalancedMap g := uniform_fibers_surjective_add_hom g (by
      rintro ⟨y₁, y₂⟩
      refine ⟨Function.update (Function.update 0 (e.up ()) y₁) (e.lo ()) y₂, ?_⟩
      simp [g, hNonzero])
    exact hE.comp hg
  · have key : ∀ X : Box (e.scaledModuli a Q), ¬ ((X (e.up ())).val / a < (1 + n) * Q (e.lo ())) →
        ((X (e.up ())).val : ℤ) = (a : ℤ) * (((e.ex a (n : ℤ) X (e.up ())).val : ℤ) +
          (n : ℤ) * ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ)) + ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ) := by
      intro X hX
      rw [not_lt] at hX
      have hx := hLoValLtDiv X
      have hxl : (X (e.lo ())).val < Q (e.lo ()) := lt_of_lt_of_le hx (Nat.div_le_self _ _)
      have hUpDivLt : (X (e.up ())).val / a < Q (e.up ()) := by
        rw [Nat.div_lt_iff_lt_mul ha.1, mul_comm]; exact hUpValLt X
      have hLoCoordXLt := hLoCoordLt X
      have hScaledLoCoordLe : n * e.recoveredLowerValue a X () ≤ n * Q (e.lo ()) := Nat.mul_le_mul_left _ hLoCoordXLt.le
      have hsum : (X (e.lo ())).val + n * e.recoveredLowerValue a X () < (X (e.up ())).val / a := by
        rw [Nat.add_mul, Nat.one_mul] at hX; linarith
      have hUpCoordNonneg : 0 ≤ e.recoveredUpperValue a n X () := by
        unfold PairDecomposition.recoveredUpperValue
        have : (((X (e.lo ())).val + n * e.recoveredLowerValue a X () : ℕ) : ℤ) < (((X (e.up ())).val / a : ℕ) : ℤ) := by
          exact_mod_cast hsum
        simp only [Nat.cast_add, Nat.cast_mul] at this
        linarith
      have hUpCoordLt : e.recoveredUpperValue a n X () < Q (e.up ()) := by
        unfold PairDecomposition.recoveredUpperValue
        have : (((X (e.up ())).val / a : ℕ) : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast hUpDivLt
        have h2 : (0 : ℤ) ≤ (n : ℤ) * (e.recoveredLowerValue a X () : ℤ) := by positivity
        have h3 : (0 : ℤ) ≤ ((X (e.lo ())).val : ℤ) := by positivity
        linarith
      have hExUpValEq : ((e.ex a (n : ℤ) X (e.up ())).val : ℤ) = e.recoveredUpperValue a n X () := by
        rw [hExUp, ZMod.val_intCast, Int.emod_eq_of_lt hUpCoordNonneg (by exact_mod_cast hUpCoordLt)]
      rw [hExUpValEq, hExLoVal X]
      have hUpDivAddMod := Nat.div_add_mod (X (e.up ())).val a
      have hz : (a : ℤ) * (((X (e.up ())).val / a : ℕ) : ℤ) + (((X (e.up ())).val % a : ℕ) : ℤ) =
          ((X (e.up ())).val : ℤ) := by exact_mod_cast hUpDivAddMod
      unfold PairDecomposition.recoveredUpperValue PairDecomposition.recoveredLowerValue
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination -hz
    have hTPowLe11 : (0 : ℝ) < T ^ 4 := by positivity
    have hQUpPos : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hn : (n : ℝ) ≤ Hn := by exact_mod_cast hwH
    have hQLoNonneg : (0 : ℝ) ≤ Q (e.lo ()) := by positivity
    calc _ ≤ prob (fun o => (X' o (e.up ())).val / a < (1 + n) * Q (e.lo ())) :=
          event_measure_mono5 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = FiniteEntropy.prob (fun y : ZMod (e.scaledModuli a Q (e.up ())) => y.val / a < (1 + n) * Q (e.lo ())) :=
          Locality.prob_uniform_pred (nondegenerate_coord5 hX' _) (fun y => y.val / a < (1 + n) * Q (e.lo ()))
      _ ≤ ((Finset.range ((1 + n) * Q (e.lo ()) * a)).card : ℝ) / (e.scaledModuli a Q (e.up ()) : ℕ) :=
          prob_le_card_div_of_val_mem _ (fun y hy => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha.1).mp hy))
      _ ≤ 2 * (T ^ 4)⁻¹ := by
          rw [Finset.card_range, hUpModulus]
          push_cast
          have hLoUpBound : (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Q (e.up ()) := by
            have h1 : (1 + n : ℝ) ≤ 2 * Hn := by linarith
            calc (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Hn * Q (e.lo ()) * T ^ 4 := by
                  gcongr
              _ = 2 * (Hn * T ^ 4 * Q (e.lo ())) := by ring
              _ ≤ 2 * Q (e.up ()) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hLoUpBound (inv_nonneg.mpr hTPowLe11.le)
          rw [mul_assoc, mul_inv_cancel₀ hTPowLe11.ne', mul_one] at this
          nlinarith
  · intro s hs0 hSBound
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    have hExUpNondegenerate : Uniform2 fun o => e.ex a (n : ℤ) (X' o) (e.up ()) := nondegenerate_coord5 hE _
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.shearMatrix (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z hDataZ
      rw [not_le] at hDataZ
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have hScaledLoValLe : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.shear_matrix_up]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    have hTPowLe11 : (0 : ℝ) < T ^ 4 := by positivity
    have hQUpPos : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm : (m : ℝ) ≤ Hn := by exact_mod_cast hSBound
    calc _ ≤ prob (fun o => Q (e.up ()) ≤ (e.ex a (n : ℤ) (X' o) (e.up ())).val + m * Q (e.lo ())) :=
          event_measure_mono5 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = FiniteEntropy.prob (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          Locality.prob_uniform_pred hExUpNondegenerate (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          prob_le_card_div_of_val_mem _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ (T ^ 4)⁻¹ := by
          rw [Nat.card_Ico]
          have hc : ((Q (e.up ()) - (Q (e.up ()) - m * Q (e.lo ())) : ℕ) : ℝ) ≤ m * Q (e.lo ()) := by
            exact_mod_cast tsub_tsub_le
          have hLoUpBound : (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Q (e.up ()) := by
            calc (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Hn * Q (e.lo ()) * T ^ 4 := by gcongr
              _ = Hn * T ^ 4 * Q (e.lo ()) := by ring
              _ ≤ Q (e.up ()) := hQ
          rw [div_le_iff₀ hQUpPos]
          have := mul_le_mul_of_nonneg_right hLoUpBound (inv_nonneg.mpr hTPowLe11.le)
          rw [mul_assoc, mul_inv_cancel₀ hTPowLe11.ne', mul_one] at this
          nlinarith

end ZetaTheory.WeightedStepFiberCompatibility.Approximation15
