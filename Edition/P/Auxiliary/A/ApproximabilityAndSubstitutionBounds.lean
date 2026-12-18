/- Reading edition
Approximable controls θx^⊗l modulo ℤ for all θ at arbitrarily large l. The source name
hpos identifies the transformed basis labels. For |Q| ≥ 2, Flat.subst uses restriction
to x ⊗ b, integral b and the size and error bounds to obtain 32 log |Q| ≤ s + F(b).
-/

module

public import P.Auxiliary.O.OppositeSideDeltaValuationLowerBound
public import P.Auxiliary.F.FourPointFlatApproximation
import P.Auxiliary.C.CoprimeDenominatorApproximation
import P.Auxiliary.T.TensorPowerApproximationBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def TensorValuation.Approximable {P : Type} (F : TensorValuation P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * tensorPow l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (mkLabeled D y) ≤ s * l

private theorem tensorPow_oppositeSideDelta (Q : Type) [DecidableEq Q] (l : ℕ) : tensorPow l (oppositeSideDelta Q) = oppositeSideDelta (Fin l → Q) := by
  funext z
  simp only [tensorPow, oppositeSideDelta, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem large_alphabet_lower_bound (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.asympMonotoneAll → ∀ s : ℝ,
      F.ControlledApprox (oppositeSideDelta Q) referencePoint (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := flat_val_approx_oppositeSideDelta_ge K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, hTransformBound⟩ := F.exists_flat_of_similarity (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : EuclideanPlane => !₂[0, -3] + (8 : ℝ) • p) ∘ signedBasisVector = referencePoint := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [signedBasisVector, referencePoint, hi, hl]
  have hLabeledTransform := hG (mkLabeled D signedBasisVector)
  rw [TensorValuation.comap_val, hpos] at hLabeledTransform
  have := hq₀ Q hQ G (hTransformBound _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem subst_aux (F : Flat) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (hIndexJ : (J : ℝ) ≤ Real.exp (η * l))
    (h : SignedDyadicApprox (1 / 2) acc J (tensorPow l (push e (oppositeSideDelta Q))) (tensorPow l (tensor2 x b)))
    (ha : ∀ θ, F.ControlledApprox (tensorPow l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.ControlledApprox (oppositeSideDelta (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (mkLabeled b pos) + F.g pos * η) * l) := by
  have hcard := TensorPowerBounds.card_paired_power_le_exp hX hY l
  have hLogJLe : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | hJPos
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 hJPos)).2 hIndexJ
  have hExpProductBound : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := TensorValuation.ControlledApprox.of_signedDyadicApprox h fun θ => (ha θ).tensorPow_tensor hb hb'
  have h2 := h1.pullback (S := push e (oppositeSideDelta (Fin l → Q))) (fun _ w i index => w index i) fun z => by
    rw [← tensorPow_oppositeSideDelta]
    rfl
  refine (h2.of_push e fun _ _ => Classical.arbitrary Q).mono ?_ (hExpProductBound H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (hExpProductBound (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left hLogJLe (F.g_nonneg2 pos)]

theorem Flat.subst (F : Flat) (hF : F.asympMonotoneAll) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (he : ∀ l, pos (e l) = referencePoint l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : AsympRestricts GrowthClass.allFunctions (push e (oppositeSideDelta Q)) (tensor2 x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.Approximable x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (mkLabeled b pos) := by
  have hTwoLeCardQ : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos hTwoLeCardQ
  have hg := F.g_nonneg2 pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (mkLabeled b pos) + F.g pos * η := fun η hη hEtaBound => by
    obtain ⟨q₀, hq₀⟩ := large_alphabet_lower_bound (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, hTwoLeL, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, hIndexJ, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have hTwoLeLCast : (2 : ℝ) ≤ l := by exact_mod_cast hTwoLeL
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have hApprox23 := subst_aux F pos e hb hX hY hb' hη.le hIndexJ hrel hl
    rw [show pos ∘ e = referencePoint from funext he] at hApprox23
    have hFunctionSpaceBound := hq₀ (Fin l → Q) ?_ F hF _ (hApprox23.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at hFunctionSpaceBound
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have hExpLeInvCardPow : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [hExpLeInvCardPow (-(7 * B + 1)) (by linarith), hExpLeInvCardPow (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ hLogTwoPos, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem eventually_le_mul (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.ModularTensorApproximation.to_approximable {F : Flat} {x : LabeledTensor EuclideanPlane} {S : Finset ℕ} {s H c : ℝ}
    (h : F.ModularTensorApproximation x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.Approximable x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((eventually_le_mul (Real.log #S) hε).and
    (eventually_le_mul (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, hWitnessBound⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := TensorValuation.ControlledApprox.of_coprime_family (F := F.toTensorValuation) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' hPrimesNe => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') hPrimesNe) (hx.tensorPow m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using hWitnessBound z

theorem TensorValuation.Approximable.restrict2 {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.Approximable x y s H c) (A : ∀ v, Finset (X v)) :
    F.Approximable (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => TensorValuation.ControlledApprox.pullback (hl θ) (fun _ w i => w i) fun _ => rfl

theorem TensorValuation.Approximable.move {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.Approximable x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.Approximable x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (TensorValuation.ControlledApprox.move (hl θ) (TensorPowerBounds.sum_log_card_power_le hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem TensorValuation.Approximable.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : TensorValuation P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.Approximable x (y ∘ f) s H c) :
    F.Approximable (AuxiliaryTheory.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => TensorValuation.ControlledApprox.reindex_pullback f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem TensorValuation.Approximable.tensorPow {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.Approximable x y s H c) {ϱ : ℕ} (hRhoPos5 : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.Approximable (AuxiliaryTheory.tensorPow ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := TensorPowerBounds.exists_exp_entry_bound x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (mkLabeled x y)) with hK
  obtain ⟨L₀, hLargeL⟩ := eventually_atTop.1 (eventually_le_mul K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, hApprox23⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, hEq16⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m hRhoPos5
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro hEq16)) hRhoPos5
  have hEstimateAtL := hLargeL l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast hEq16)
  have hF := F.nonneg2 (mkLabeled x y)
  have hRProductLeK : r * (|s| + |H| + |c| + A + F.val (mkLabeled x y)) ≤ K := by
    rw [hK]
    gcongr
  have hRMulLeEpsL : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (mkLabeled x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (hRProductLeK.trans hEstimateAtL)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (TensorValuation.ControlledApprox.tensorPow_regroup (hApprox23 θ) hx hxA hEq16).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hRMulLeEpsL (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hRMulLeEpsL (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [hRMulLeEpsL (-s + F.val (mkLabeled x y)) (by linarith [neg_le_abs s])]

end AuxiliaryTheory
