/- Reading edition
For finite nonempty V, if T ≠ 0 and φ(S) ≤ φ(T) for every normalized multiplicative
functional, some tensor power S^⊗m with m > 0 is a sum of at most 2^m restrictions of T^⊗m.
-/

module
public import Q.AdditionalResults.T.TensorFunctionalExtensionsByAveraging
public import Q.AdditionalResults.T.TensorRestrictionsAndBinaryCharacters
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Q.AdditionalResults.C.ComparatorLayersAndKeyConsistency

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X] [Fintype Y]
  {φ : FiniteTensor K V → ℝ}

lemma NormMultFunctional.pointwise_mul_le_two_rpow (h : NormMultFunctional φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (ofFunction F) ≤ 2 ^ a)
    (hb : φ (ofFunction G) ≤ 2 ^ b) : φ (ofFunction fun x => F x * G x) ≤ 2 ^ (a + b) := by
  refine (h.mono_of_subst (T := tensor2 F G) (fun _ s => (s, s)) fun _ => rfl).trans ?_
  rw [h.mul', Real.rpow_add two_pos]; exact mul_le_mul ha hb (h.nonneg2 _) (by positivity)
lemma NormMultFunctional.equality_indicator_le_two_rpow (h : NormMultFunctional φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (ofFunction fun x => indicator2 (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa only [sum_indicator_eq_mul] using h.sum_mul_le_two_rpow hr u v (fun s i => indicator2 (f s = i)) fun s i => indicator2 (i = g s)

open Classical in
lemma nonneg_of_cut_nonneg_min_transitive (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hGNonneg hGSymm gt
  rcases ({p : V × V | g p.1 p.2 ≠ 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]; exact (map_zero L).ge
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have hGabPos : 0 < g a b := (hGNonneg ..).lt_of_ne' h1
  have tr : ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gt ..)
  have ge : ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (hGSymm .. ▸ p) q).ne'
  have := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => by split_ifs with q; exacts [sub_nonneg.2 (ge q.1 q.2), by simp [hGNonneg]])
    (fun u v => by simp only [hGSymm u v, and_comm]) fun u v w => by
      have := gt u v w; have := hGNonneg u v; have := hGNonneg v w; have := hGNonneg u w
      have := @tr a u v; have := @ge u w
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  · refine (add_nonneg this (mul_nonneg hGabPos.le (hL fun u => 0 < g a u))).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  · rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      rw [e, if_neg fun q => (hGabPos.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · simpa [hGabPos, tr hGabPos (hGSymm .. ▸ hGabPos)] using q (x := (a, b)) (by simpa using h1)

noncomputable def ν' (T : (V → Y) → K) (U : FiniteTensor K V) : ℝ :=
  (sInf {J | IsSumOf (fun S => TensorRestricts S T) J U.f} : ℕ)
lemma exists_min_restriction_decomposition {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : FiniteTensor K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ IsSumOf (fun S => TensorRestricts S T) J U.f := by
  classical
  refine ⟨_, rfl, Nat.sInf_mem (s := {J | IsSumOf (fun S => TensorRestricts S T) J U.f})
    ⟨_, IsSumOf.of_fintype_sum (P := fun S => TensorRestricts S T) (fun y x => if x = y then U.f y else 0) (fun y => ?_) rfl
      (by ext x; simp)⟩⟩
  convert point_mass_restricts_of_ne_zero U.f y T t ht
lemma min_restriction_count_le {T : (V → Y) → K} {J} {U : FiniteTensor K V} (h : IsSumOf (fun S => TensorRestricts S T) J U.f) :
    ν' T U ≤ J := Nat.cast_le.2 (Nat.sInf_le h)
lemma min_count_subaddFunctional {T : (V → Y) → K} {t} (ht : T t ≠ 0) : SubaddFunctional (ν' T) where
  mono S U := by
    rintro ⟨A, hA⟩
    obtain ⟨J, e, t, h, hT⟩ := exists_min_restriction_decomposition ht U
    rw [e]
    refine min_restriction_count_le ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * t i y,
      fun i => TensorRestricts.trans ⟨A, fun _ => rfl⟩ (h i), funext fun x => ?_⟩
    simp only [hA, hT, Finset.sum_apply, mul_sum]; exact sum_comm
  add X _ F G := by
    obtain ⟨J, e, h⟩ := exists_min_restriction_decomposition ht (ofFunction F); obtain ⟨J', e', h'⟩ := exists_min_restriction_decomposition ht (ofFunction G)
    rw [e, e', ← Nat.cast_add]; exact min_restriction_count_le (h.add h')
  zero X _ := le_antisymm (by simpa using min_restriction_count_le (J := 0) ⟨default, fun i => i.elim0, by simp⟩)
    (Nat.cast_nonneg _)

theorem exists_power_restriction_decomp (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, NormMultFunctional φ → φ (ofFunction S) ≤ φ (ofFunction T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ IsSumOf (fun R => TensorRestricts R (tensorPow m T)) J (tensorPow m S) := by
  by_contra h
  have ne : ∀ m, tensorPow m T (fun v _ => t v) ≠ 0 := fun m => by simp [tensorPow, ht]
  let p : ℕ → FiniteTensor K V → ℝ := fun m => ((2:ℝ) ^ m)⁻¹ • fun W => ν' (tensorPow m T) (ofFunction (tensorPow m S) * W)
  have hp : ∀ m, p m ∈ {ψ | SubaddFunctional ψ} := fun m =>
    subaddFunctional_cone.smul _ (subaddFunctional_cone.tr _ (min_count_subaddFunctional (ne m)) _) _ (by positivity)
  have h1 : ∀ m, 1 ≤ p (m + 1) 1 := fun m => by
    obtain ⟨J, e, hW⟩ := exists_min_restriction_decomposition (ne (m + 1)) (ofFunction (tensorPow (m + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [subaddFunctional_cone.one _ (min_count_subaddFunctional (ne _)), e, le_inv_mul_iff₀ (by positivity), mul_one]
    exact le_of_not_ge fun hc => h ⟨m + 1, J, by omega, by exact_mod_cast hc, hW⟩
  have step : ∀ m (W : FiniteTensor K V), ν' (tensorPow (m + 1) T) (ofFunction (tensorPow (m + 1) S) * (ofFunction T * W)) ≤
      ν' (tensorPow m T) (ofFunction (tensorPow m S) * (ofFunction S * W)) := fun m W => by
    refine ((min_count_subaddFunctional (ne _)).mono_of_subst (S := tensor2 _ (tensor2 T W.f)) (T := tensor2 T (tensor2 (tensorPow m S) (tensor2 S W.f)))
      (fun _ s => (s.2.1, Fin.tail s.1, s.1 0, s.2.2)) fun x => by
        simp only [tensor2, tensorPow, Fin.prod_univ_succ, Fin.tail]; ring).trans ?_
    obtain ⟨J, e, t, ht, hW⟩ := exists_min_restriction_decomposition (ne m) (ofFunction (tensorPow m S) * (ofFunction S * W))
    rw [e]
    refine min_restriction_count_le ⟨fun i => tensor2 T (t i), fun i => ((TensorRestricts.refl2 _).mul (ht i)).trans (TensorRestricts.sub'
      (fun _ z => Fin.cons z.1 z.2) fun x => by simp [tensorPow, tensor2, Fin.prod_univ_succ]),
      funext fun x => ?_⟩
    have := congrFun hW fun v => (x v).2
    simp only [Finset.sum_apply, tensor2, ← mul_sum] at this ⊢
    rw [← this]; rfl
  obtain ⟨f, hf, f1, hR⟩ := subaddFunctional_cone.exists_exact_of_approx {r | ∃ W, r = (2, ofFunction T * W, 1, ofFunction S * W)}
      (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [(hp 0).nonneg2 1]
    refine ⟨_, subaddFunctional_cone.sum2 p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have a1 : ∀ m ∈ range N, 2 * p (m + 1) (ofFunction T * W) ≤ p m (ofFunction S * W) := fun m _ => by
      simp only [p, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show (2:ℝ) * (2 ^ (m + 1))⁻¹ = (2 ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (step m W) (by positivity)
    have a2 := sum_le_sum a1
    have a3 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN; nlinarith
    have hScaledBound := mul_le_mul_of_nonneg_left a3 ((hp 0).nonneg2 (ofFunction T * W))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [(hp N).nonneg2 (ofFunction S * W)]
  obtain ⟨φ, hφ, G⟩ := SubaddFunctional.exists_normMultFunctional hf f1 {(2, ofFunction T, 1, ofFunction S)} (by rintro _ rfl W; exact hR _ ⟨W, rfl⟩)
  have := G _ rfl
  simp only at this
  linarith [H φ hφ, hφ.one_le_of_ne_zero T t ht]

omit [Fintype X] in
lemma TensorRestricts.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, TensorRestricts (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    TensorRestricts (∑ t, S t) T := by
  choose A hA using h
  refine TensorRestricts.trans ⟨fun v x z => A z.1 v x z.2, fun x => ?_⟩ (TensorRestricts.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma' fun t (y : V → Z t) => (∏ v, A t v (x v) (y v)) * T fun v => g v ⟨t, y v⟩]
  refine Fintype.sum_of_injective (fun q v => ⟨q.1, q.2 v⟩) ?_ _ _
    (fun z hz => by_contra fun hc => hz ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl : t = t' := congrArg Sigma.fst (congrFun e default)
    exact congrArg _ (funext fun v => by simpa using congrFun e v)
  · have := H z (right_ne_zero_of_mul hc)
    exact ⟨⟨_, fun v => cast (congrArg Z (this v)) (z v).2⟩,
      funext fun v => Sigma.ext (this v).symm (cast_heq ..)⟩

end TensorRestrictions
