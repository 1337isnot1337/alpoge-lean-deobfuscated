/- Reading edition
Proves a cardinality-preserving nondegeneracy transfer lemma and shows that the unshifted
cascade variables uniquely recover all underlying inputs, deducing joint nondegeneracy of
every partially coupled frame.
-/

module

public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade.Frame

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D] (L : Construction3 S D)

theorem nondegenerate_of_eq_iff_and_card {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : Uniform2 Z' := by
  choose g hg using hDataZ.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact DigitPartitions.nondegenerate_comp_bijective hDataZ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

theorem baseVal_succ {i : ℕ} (hi : i < S.r) (ω : SampleDomain) (c : D) : L.baseVal3 (i + 1) ω c = ((L.A ω ⟨i, hi⟩ c).val : ℤ) := by
  unfold Construction3.baseVal3
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem baseVal_congr_of_V_A {ω ω' : SampleDomain} (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) : L.baseVal3 j ω = L.baseVal3 j ω' := by
  funext c
  simp only [Construction3.baseVal3, hV, hA]

theorem T_congr_of_digits_V_A {ω ω' : SampleDomain} (hU10 : L.baseCoord7 ω = L.baseCoord7 ω') (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) :
    L.T j ω = L.T j ω' := by
  induction j with
  | zero => funext c; simp only [Construction3.T, hU10]
  | succ j ih => funext c; simp only [Construction3.T, ih, baseVal_congr_of_V_A L hV hA j]

theorem baseVal_mod_eq_of_X_T {i : ℕ} {ω ω' : SampleDomain} (hX : L.X i ω = L.X i ω') (hT : L.T i ω = L.T i ω') (c : D) :
    ((L.baseVal3 i ω c : ℤ) : ZMod (S.N i)) = ((L.baseVal3 i ω' c : ℤ) : ZMod (S.N i)) := by
  have h := congrFun hX c
  simp only [Construction3.X, hT] at h
  push_cast at h
  exact add_right_cancel h

theorem A_eq_of_baseVal_mod_eq {i : ℕ} (hi : i < S.r) {ω ω' : SampleDomain}
    (h : ∀ c, ((L.baseVal3 (i + 1) ω c : ℤ) : ZMod (S.N (i + 1))) = ((L.baseVal3 (i + 1) ω' c : ℤ) : ZMod (S.N (i + 1)))) :
    L.A ω ⟨i, hi⟩ = L.A ω' ⟨i, hi⟩ := by
  funext c
  have e := h c
  rw [baseVal_succ L hi, baseVal_succ L hi] at e
  simpa using e

theorem X_zero_eq_cast (ω : SampleDomain) (c : D) :
    L.X 0 ω c = ((S.Ω * (L.V ω c).val + (L.baseCoord7 ω c).val : ℕ) : ZMod (S.N 0)) := by
  simp [Construction3.X, Construction3.baseVal3, Construction3.T, alternatingSign]

theorem Omega_mul_V_add_digits_lt_N_zero (ω : SampleDomain) (c : D) : S.Ω * (L.V ω c).val + (L.baseCoord7 ω c).val < S.N 0 := by
  rw [DigitParameters.level_zero_eq]
  have h1 : (L.V ω c).val + 1 ≤ S.totalVGram := ZMod.val_lt (L.V ω c)
  have h2 := ZMod.val_lt (L.baseCoord7 ω c)
  have h3 := Nat.mul_le_mul_left S.Ω h1
  rw [mul_add, mul_one] at h3
  linarith

theorem digits_and_V_eq_of_X_zero {ω ω' : SampleDomain} (h0 : L.X 0 ω = L.X 0 ω') : L.baseCoord7 ω = L.baseCoord7 ω' ∧ L.V ω = L.V ω' := by
  have hOmegaPos : 0 < S.Ω := Nat.pos_of_ne_zero (NeZero.ne _)
  have key : ∀ c, S.Ω * (L.V ω c).val + (L.baseCoord7 ω c).val = S.Ω * (L.V ω' c).val + (L.baseCoord7 ω' c).val := by
    intro c
    have h := congrFun h0 c
    rw [X_zero_eq_cast, X_zero_eq_cast] at h
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Omega_mul_V_add_digits_lt_N_zero L ω c),
      Nat.mod_eq_of_lt (Omega_mul_V_add_digits_lt_N_zero L ω' c)] at e
  have hVc : ∀ c, (L.V ω c).val = (L.V ω' c).val := fun c => by
    have e := congrArg (· / S.Ω) (key c)
    rwa [Nat.mul_add_div hOmegaPos, Nat.mul_add_div hOmegaPos, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at e
  refine ⟨funext fun c => ZMod.val_injective _ ?_, funext fun c => ZMod.val_injective _ (hVc c)⟩
  have e := key c
  rw [hVc c] at e
  exact Nat.add_left_cancel e

theorem inputs_eq_of_X_eq {ω ω' : SampleDomain} (hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω') :
    L.baseCoord7 ω = L.baseCoord7 ω' ∧ L.V ω = L.V ω' ∧ L.A ω = L.A ω' := by
  obtain ⟨hU10, hV⟩ := digits_and_V_eq_of_X_zero L (hX 0 (Nat.zero_le _))
  have hCoordsAndTEq : ∀ i, i ≤ S.r → L.baseVal3 i ω = L.baseVal3 i ω' ∧ L.T i ω = L.T i ω' := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨funext fun c => by simp [Construction3.baseVal3, hV], funext fun c => by simp [Construction3.T, hU10]⟩
    | succ i ih =>
      intro hi
      obtain ⟨ha, ht⟩ := ih (by omega)
      have ht' : L.T (i + 1) ω = L.T (i + 1) ω' := funext fun c => by simp only [Construction3.T, ha, ht]
      refine ⟨funext fun c => ?_, ht'⟩
      have hPrevStepEq := A_eq_of_baseVal_mod_eq L (by omega : i < S.r) (baseVal_mod_eq_of_X_T L (hX (i + 1) hi) ht')
      rw [baseVal_succ L (by omega), baseVal_succ L (by omega), hPrevStepEq]
  refine ⟨hU10, hV, funext fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  exact A_eq_of_baseVal_mod_eq L hi (baseVal_mod_eq_of_X_T L (hX (i + 1) (by omega)) (hCoordsAndTEq (i + 1) (by omega)).2)

theorem nondegenerate_prefix_suffix (j : ℕ) (hj : j ≤ S.r) :
    Uniform2 fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) := by
  have hc : Fintype.card (ResidueVector D S.Ω × ResidueVector D S.totalVGram × ((k : Fin S.r) → ResidueVector D (S.N (k + 1))) ×
      (Fin S.r → ResidueVector D S.sizeBound3)) = Fintype.card (((i : Fin j) → ResidueVector D (S.N i)) ×
      ((i : Fin (S.r + 1 - j)) → ResidueVector D (S.N (j + i))) × (Fin S.r → ResidueVector D S.sizeBound3)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    have e1 : ∏ i : Fin j, S.N i ^ Fintype.card D = ∏ i ∈ Finset.range j, S.N i ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N i ^ Fintype.card D) j
    have e2 : ∏ i : Fin (S.r + 1 - j), S.N (j + i) ^ Fintype.card D =
        ∏ i ∈ Finset.range (S.r + 1 - j), S.N (j + i) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (j + i) ^ Fintype.card D) (S.r + 1 - j)
    have hShiftedProdEq : ∏ i : Fin S.r, S.N (i + 1) ^ Fintype.card D =
        ∏ i ∈ Finset.range S.r, S.N (i + 1) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (i + 1) ^ Fintype.card D) S.r
    have hProdRangeSplit := Finset.prod_range_add (fun i => S.N i ^ Fintype.card D) j (S.r + 1 - j)
    have hProdRangeSucc := Finset.prod_range_succ' (fun i => S.N i ^ Fintype.card D) S.r
    rw [Nat.add_sub_cancel' (by omega : j ≤ S.r + 1)] at hProdRangeSplit
    rw [e1, e2, hShiftedProdEq, ← mul_assoc (∏ i ∈ Finset.range j, S.N i ^ Fintype.card D), ← hProdRangeSplit, hProdRangeSucc, DigitParameters.level_zero_eq,
      mul_pow]
    ring
  refine nondegenerate_of_eq_iff_and_card L.exists_uniform_multiplier_of_lifts (fun ω ω' => ?_) hc
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hU10, hV, hA, hU⟩
    have hX : ∀ k, L.X k ω = L.X k ω' := fun k => funext fun c => by
      simp only [Construction3.X, baseVal_congr_of_V_A L hV hA, T_congr_of_digits_V_A L hU10 hV hA]
    refine ⟨funext fun i => funext fun c => ?_, funext fun i => hX _, hU⟩
    simp only [Construction3.X', hX]
  · rintro ⟨h1, h2, hU⟩
    have hXEqFromJ : ∀ i, j ≤ i → i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hji hir
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      exact congrFun h2 ⟨d, by omega⟩
    have hXEqBackwards : ∀ k, k ≤ j → L.X (j - k) ω = L.X (j - k) ω' := by
      intro k
      induction k with
      | zero => intro _; simpa using hXEqFromJ j le_rfl hj
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        have hxp : L.X' (j - (k + 1)) ω = L.X' (j - (k + 1)) ω' := congrFun h1 ⟨j - (k + 1), by omega⟩
        rw [show j - k = j - (k + 1) + 1 by omega] at h'
        funext c
        have e := congrFun hxp c
        simp only [Construction3.X', h'] at e
        exact add_right_cancel e
    have hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hi
      by_cases hji : j ≤ i
      · exact hXEqFromJ i hji hi
      · have e := hXEqBackwards (j - i) (by omega)
        rwa [show j - (j - i) = i by omega] at e
    obtain ⟨hU10, hV, hA⟩ := inputs_eq_of_X_eq L hX
    exact ⟨hU10, hV, hA, hU⟩

end ZetaTheory.Local2.ModularCascade.Frame
