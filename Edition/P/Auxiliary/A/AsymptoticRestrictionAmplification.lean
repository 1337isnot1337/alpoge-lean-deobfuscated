/- Reading edition
Derives asymptotic restrictions from tensor-power splittings with height-bounded
evaluation restrictions. Applies this to profile-grouped expansions so that a restriction
to a sum yields one from a tensor power to an embedded block tensor.
-/

module

public import P.Auxiliary.T.TensorPowerExpansionCombinatorics
import P.Auxiliary.A.AsymptoticRestrictionTensorSums

@[expose] public section

open Finset Filter

namespace AuxiliaryTheory.ExtensionClass

theorem eq_zero_of_asympRestricts_zero {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (Y v)] {O : GrowthClass}
    {S : (∀ v, X v) → ℚ} (h : AsympRestricts O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.eq_zero_of_restricts_zero

theorem eventually_exp_growth_bounds (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  obtain ⟨h1, hk, hl⟩ := by simpa only [max_le_iff] using hn
  refine ⟨by exact_mod_cast (by linarith : (0 : ℝ) < n), ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at hk
    exact (mul_comm (n : ℝ) _ ▸ hk).trans (AuxiliaryResults10.self_le_exp _)
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    exact AuxiliaryResults10.linear_le_exp_of_large hη hl

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
    {O : GrowthClass}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)]
      [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def EvalHeightRestricts (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ)
    (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    HeightRestricts H (fun x => localApply (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem asympRestricts_eval_of_bounded_split {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ}
    (hU : Integral U)
    (h : AsympRestricts O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ}
        (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ splitMap : β → (∀ v, Fin n → Y v) → ℚ, scale2 n T = ∑ b, splitMap b ∧ ∀ b,
        (∀ y, |(splitMap b y : ℝ)| ≤ H ^ n) ∧ EvalHeightRestricts (fun p => Fin n → A p) (fun v => Fin n → A' v)
        (H ^ n) (splitMap b) (scale2 n U)) :
    AsympRestricts O (fun x => B' (ev a₀ e x)) U := by
  refine AsympRestricts.of_double_exp_approx hU fun η hη => ?_
  have hP : 1 ≤ ∏ v, ((Fintype.card (Y v) : ℝ) + 1) :=
    Finset.one_le_prod₀ fun v _ => le_add_of_nonneg_left (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_exp_growth_bounds (Fintype.card β) _ (one_le_mul_of_one_le_of_one_le hP hH) hη
  refine GrowthClass.HoldsAbove.mono (GrowthClass.HoldsAbove.conj2 (h (η / 2) (by positivity)) (O.holdsAbove_const_le n₁)) ?_
  rintro C - n ⟨hB, hn⟩ θ
  obtain ⟨hNCond, hβ, hNProp⟩ := hn₁ n hn
  obtain ⟨J, hJCond, M, hh, hMProp, hM⟩ := hB θ
  obtain ⟨splitMap, hsum, hSplitProp⟩ := split n (by exact_mod_cast hNCond)
  let ε := ev (fun v (_ : Fin n) => a₀ v) fun p (a : Fin n → A p) i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun i x => signedLocalApply (M i.1) (splitMap i.2) (ε x),
      fun i => 1 / 2 ^ hh i.1, fun x => hMProp (ε x), ?_, fun i => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) :=
          mul_le_mul hJCond hβ (by positivity) (by positivity)
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf
  · have := (hSplitProp i.2).2 (fun v a y => ((M i.1 v a y : ℤ))) (fun v _ => a₀ v)
      (fun p a i => e p (a i))
    simp only [SignType.intCast_cast] at this
    exact this.mono
        ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hP) n).trans hNProp)
  · refine (abs_localApply_le (a := fun _ => 1) (fun v a y => ?_) (hSplitProp i.2).1 (ε x)).trans ?_
    · rcases M i.1 v a y with _ | _ | _ <;> simp
    refine le_trans ?_ hNProp
    simp only [one_mul, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, mul_pow, ← Finset.prod_pow]
    gcongr with v
    linarith
  · have h1 : scale2 n (fun x => B' (ev a₀ e x)) x = scale2 n B' (ε x) :=
      Finset.prod_congr rfl fun i _ => congrArg B' (funext fun v => by cases v <;> rfl)
    have hS : ∑ i : Fin J × β, 1 / 2 ^ hh i.1 * (signedLocalApply (M i.1) (splitMap i.2) (ε x) : ℝ) =
        ∑ j, (signedLocalApply (M j) (scale2 n T) (ε x) : ℝ) / 2 ^ hh j := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [signedLocalApply, hsum, localApply_sum, Finset.sum_apply]
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hS]
    exact hM (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem evalHeightRestricts_sum_of_scaled {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q)
        {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, IntRestricts ((q : ℚ) • T u) U) (s : Z → P) :
    EvalHeightRestricts A A' H (∑ u, T u) (tensor2 (diagonalIndicator (A := κ) univ) (push (Sum.elim id s) U)) := by
  intro C a₀ e
  refine ⟨q, hq, hH, ?_⟩
  have key : ((q : ℚ) • fun x => localApply (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => localApply (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp [localApply_sum, localApply_smul, Finset.sum_apply, Finset.mul_sum]
  rw [key]
  exact IntRestricts.sum2 fun u => (intRestricts_eval_push a₀ e s _).trans ((IntRestricts.trans ⟨C, fun _ => rfl⟩ (h u)).push _)

abbrev embedInterval {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) :=
  sigmaTensor fun b => tensor2 (diagonalIndicator (A := Fin (N b)) (univ : Finset P))
      (push (Sum.elim id (s b)) (glue2 S b))

omit [Nonempty P] in
theorem integral_profile_block_sum {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j))
    (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (embedInterval S N s) :=
  Integral.sigmaTensor fun _ => (integral_diagonal _).tensor2 ((Integral.bigTensor fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem evalHeightRestricts_profile_sum {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (hTNeZero3 : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ}
        (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // multiplicityProfile u = b} ≤ N b ^ n)
        {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    EvalHeightRestricts A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // multiplicityProfile u = b}, term S u.1)
        (scale2 n (embedInterval S N s)) := by
  have hProdNatAbsPos : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs :=
    Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun m _ => hTNeZero3 _)
  have hOneLeH : (1 : ℝ) ≤ H ^ n := one_le_pow₀ (le_trans (by exact_mod_cast hProdNatAbsPos) hH)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // multiplicityProfile u = b} with hκ | hκ
  · intro C a₀ e
    refine ⟨1, one_pos, by simpa using hOneLeH, ?_⟩
    rw [Finset.sum_of_isEmpty, localApply_zero]
    simp only [Pi.zero_apply, Nat.cast_one, one_smul]
    exact (funext fun _ => rfl : (fun _ => (0 : ℚ)) = 0) ▸ intRestricts_zero _
  have hNBPos : 0 < N b :=
    Nat.pos_of_ne_zero fun h0 => by simpa [h0, hn.ne'] using Fintype.card_pos.trans_le hN
  haveI : Nonempty (Fin (N b)) := ⟨⟨0, hNBPos⟩⟩
  intro C a₀ e
  refine (evalHeightRestricts_sum_of_scaled (U := scale2 n (glue2 S b)) (q := (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs ^ n)
      (pow_pos hProdNatAbsPos n) (by push_cast; exact pow_le_pow_left₀ (by positivity) hH n)
      (fun u => by obtain ⟨u, rfl⟩ := u; exact intRestricts_scaled_term_glue_pow ht hn u) (s b) C a₀ e).trans_intRestricts
    ((((diagonal_le_of_card_le univ (by simpa using hN)).trans (tensorPow_diagonal _ n).2).tensor2
        (IntRestricts.sub' (fun _ (x : ∀ v, Fin n → _) i v => x v i) fun _ => rfl)).trans
        ((tensorPow_tensor _ _ n).2.trans
        ((IntRestricts.le_sigma_component
        (fun b => tensor2 (diagonalIndicator (A := Fin (N b)) univ)
        (push (Sum.elim id (s b)) (glue2 S b))) b).scale2 n)))

theorem asympRestricts_pow_profile_block_sum {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0)
    {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : AsympRestricts O (push Sum.inl B) (∑ j, S j)) (L : ℕ)
        {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // multiplicityProfile u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : AsympRestricts O (scale2 L B) (embedInterval S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : Σ j, ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) =>
      (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs
  set H : ℝ := max (((Fintype.card ι : ℝ) * max r 0) ^ L) (max (r' : ℝ) 1)
  have hOneLeH : 1 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have key := asympRestricts_eval_of_bounded_split (integral_profile_block_sum (fun j => (hS j).1) N s) (h.scale2 L) (fun _ _ => x₀)
    (fun p (a : Fin L → X p) i => Function.update x₀ p (a i)) (β := ι → Fin (L + 1)) hOneLeH fun n hn =>
    ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // multiplicityProfile u = b}, term S u.1, ?_, fun b =>
        ⟨fun z => ?_, evalHeightRestricts_profile_sum hn ht (fun j h0 => hy j (by simp [ht, h0])) s b (hN n hn b)
        ((Nat.cast_le.2 (hr' b)).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩⟩
  · convert key using 1
    funext x
    simp [scale2, push, ev]
  · rw [tensorPow_tensorPow_sum_eq_sum_terms]
    exact (Fintype.sum_fiberwise multiplicityProfile (term S)).symm
  · dsimp only
    rw [Finset.sum_apply, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun u _ => abs_term_le
        (fun j y => (hr ⟨j, y⟩).trans (le_max_left r 0)) u.1 z).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right (?_ : _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n)
        (by positivity)).trans ?_
    · exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [← pow_mul, mul_comm])
    rw [← mul_pow, ← mul_pow]
    gcongr
    exact le_max_left _ _

end AuxiliaryTheory.ExtensionClass
