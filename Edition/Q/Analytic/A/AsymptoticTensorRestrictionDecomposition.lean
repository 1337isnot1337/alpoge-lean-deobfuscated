/- Reading edition
Uses minimal restriction counts to show that comparison by all admissible multiplicative
functionals yields a tensor power decomposition into at most 2ᵐ restrictions.
-/

module
public import Q.Analytic.T.TensorFunctionalExtensionByRetractions
public import Q.AdditionalResults.T.TensorRestrictionsAndBinaryCharacters
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Q.Analytic.C.ComparatorLayersAndKeyConsistency

@[expose] public section

namespace TensorRestrictions
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X]
  [Fintype Y] {φ : FiniteTensor K V → ℝ}

lemma SubFamily.pointwise_mul_le_two_rpow (h : SubFamily φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (ofFunction F) ≤ 2 ^ a)
    (hb : φ (ofFunction G) ≤ 2 ^ b) : φ (ofFunction fun x => F x * G x) ≤ 2 ^ (a + b) := by
  rw [Real.rpow_add two_pos]
  exact (h.sub2 (fun _ x => (x, x)) fun _ => rfl).trans
    ((h.mul' F G).trans_le (mul_le_mul ha hb (h.nonneg2 _) (by positivity)))
lemma SubFamily.equality_indicator_le_two_rpow (h : SubFamily φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (ofFunction fun x => indicator2 (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa using h.exists_basis_rank_le_card_sq hr u v (fun y i => indicator2 (f y = i)) fun y i => indicator2 (i = g y)

open Classical in
lemma nonneg_of_cut_nonneg_min_transitive (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) →
    (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn h0 hs ht
  by_cases hE : (univ.filter fun p : V × V => g p.1 p.2 ≠ 0).Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hE
    rw [show (fun u v => g u u + g v v - 2 * g u v) = 0 by ext; simp [hE], map_zero]
  obtain ⟨⟨a, b⟩, hab, hm⟩ := Finset.exists_min_image _ (fun p => g p.1 p.2) hE
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hab hm
  have hθ : 0 < g a b := (h0 a b).lt_of_ne' hab
  have hC : ∀ u v, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun u v hu hAvPos =>
    (le_min (hm _ _ hu.ne') (hm _ _ hAvPos.ne')).trans (by rw [hs a u]; exact ht u a v)
  have key := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => sub_nonneg.2 (by split_ifs with h; exacts [hC u v h.1 h.2, h0 u v]))
    (fun u v => by rw [hs u v, if_congr and_comm rfl rfl]) fun u v w => by
    by_cases huw : 0 < g a u ∧ 0 < g a w
    · by_cases hAvPos : 0 < g a v
      · rw [if_pos ⟨huw.1, hAvPos⟩, if_pos ⟨hAvPos, huw.2⟩, if_pos huw, min_sub_sub_right]
        linarith [ht u v w]
      · rw [if_pos huw, if_neg fun h => hAvPos h.2, le_antisymm (not_lt.1 fun hc =>
          hAvPos ((lt_min huw.1 hc).trans_le (ht a u v))) (h0 u v)]
        exact (min_le_left _ _).trans (by linarith [hC u w huw.1 huw.2])
    · rw [if_neg huw, sub_zero]
      refine (min_le_min ?_ ?_).trans (ht u v w) <;> split_ifs <;> linarith
  · convert add_nonneg key (smul_nonneg hθ.le (hL fun u => 0 < g a u)) using 1
    rw [← map_smul, ← map_add]
    congr 1
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : 0 < g a u <;> by_cases hAvPos : 0 < g a v <;> simp [hu, hAvPos] <;> ring
  rw [← hn]
  refine card_lt_card ((ssubset_iff_of_subset fun p => ?_).2 ⟨(a, b), by simpa using hab, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun hp h => hp (by rw [h, if_neg fun c => by linarith [hC _ _ c.1 c.2]]; simp)
  · have hAASelfPos : 0 < g a a := (lt_min hθ (hs a b ▸ hθ : 0 < g b a)).trans_le (ht a b a)
    simp [hAASelfPos, hθ]

noncomputable def ν' (T : (V → Y) → K) (U : FiniteTensor K V) : ℝ :=
  (sInf {J | IsSumOf (fun S => TensorRestricts S T) J U.f} : ℕ)
lemma exists_min_restriction_decomposition {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : FiniteTensor K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ IsSumOf (fun S => TensorRestricts S T) J U.f := by
  classical
  exact ⟨_, rfl, Nat.sInf_mem (s := {J | IsSumOf (fun S => TensorRestricts S T) J U.f}) ⟨_,
    IsSumOf.of_dist_le2 (P := (TensorRestricts · T)) _ (fun y => point_mass_restricts_of_ne_zero U.f y T t ht) rfl
      (funext fun x => by simp [Finset.sum_apply])⟩⟩
lemma min_restriction_count_le {T : (V → Y) → K} {J} {U : FiniteTensor K V} (h : IsSumOf (fun S => TensorRestricts S T) J U.f) :
    ν' T U ≤ J := by
  unfold ν'
  exact_mod_cast Nat.sInf_le (s := {J | IsSumOf (fun S => TensorRestricts S T) J U.f}) h
lemma asymp_restriction_of_ne_zero {T : (V → Y) → K} {t} (ht : T t ≠ 0) : AsympRestriction (ν' T) := by
  refine ⟨fun S U h => ?_, fun X _ F G => ?_, fun X _ => ?_⟩
  · obtain ⟨A, hA⟩ := h
    obtain ⟨J, e, s, hs, hU⟩ := exists_min_restriction_decomposition ht U
    rw [e]
    refine min_restriction_count_le ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * s i y,
      fun i => TensorRestricts.trans ⟨A, fun _ => rfl⟩ (hs i), funext fun x => ?_⟩
    simp only [hA, hU, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  · obtain ⟨J, e, hIndexJ⟩ := exists_min_restriction_decomposition ht (ofFunction F)
    obtain ⟨J', e', hJ'⟩ := exists_min_restriction_decomposition ht (ofFunction G)
    rw [e, e']
    exact_mod_cast min_restriction_count_le (hIndexJ.add hJ')
  · simp only [ν', Nat.cast_eq_zero, Nat.sInf_eq_zero]
    exact .inl ⟨Fin.elim0, fun i => i.elim0, by simp⟩

theorem dualValuation (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, SubFamily φ → φ (ofFunction S) ≤ φ (ofFunction T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ IsSumOf (fun R => TensorRestricts R (scale2 m T)) J (scale2 m S) := by
  by_contra! hNonzero
  have hTensorPowNonzero : ∀ m, scale2 m T (fun v _ => t v) ≠ 0 := fun m => by simp [scale2, ht]
  let p : ℕ → FiniteTensor K V → ℝ := fun m => ((2 : ℝ) ^ m)⁻¹ • fun W => ν' (scale2 m T) (ofFunction (scale2 m S) * W)
  have hAsympRestriction : ∀ m, AsympRestriction (p m) := fun m =>
    card_cone_asymp_restriction.smul _ (card_cone_asymp_restriction.tr _ (asymp_restriction_of_ne_zero (hTensorPowNonzero m)) _) _ (by positivity)
  have hp1 : ∀ n, 1 ≤ p (n + 1) 1 := fun n => by
    obtain ⟨J, e, hIndexJ⟩ := exists_min_restriction_decomposition (hTensorPowNonzero (n + 1)) (ofFunction (scale2 (n + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul, card_cone_asymp_restriction.one _ (asymp_restriction_of_ne_zero (hTensorPowNonzero _)), e]
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast (not_le.1 fun h => hNonzero _ _ n.succ_pos h hIndexJ).le
  have hst : ∀ n W, 2 * p (n + 1) (ofFunction T * W) ≤ p n (ofFunction S * W) := fun n W => by
    obtain ⟨J, e, s, hs, hG⟩ := exists_min_restriction_decomposition (hTensorPowNonzero n) (ofFunction (scale2 n S) * (ofFunction S * W))
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (((asymp_restriction_of_ne_zero (hTensorPowNonzero (n + 1))).mono
      (ofFunction (scale2 (n + 1) S) * (ofFunction T * W)) (ofFunction (tensor2 (tensor2 (scale2 n S) (tensor2 S W.f)) T))
      (TensorRestricts.sub' (S := tensor2 (scale2 (n + 1) S) (tensor2 T W.f))
        (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun z => by
        simp [tensor2, scale2, Fin.prod_univ_succ, Fin.tail]; ring)).trans
      (e ▸ min_restriction_count_le ⟨fun i => tensor2 (s i) T, fun i => (TensorRestricts.mul (hs i) (TensorRestricts.refl2 T)).trans
        (TensorRestricts.sub' (fun _ q => Fin.cons q.2 q.1) fun z => by
          simp [tensor2, scale2, Fin.prod_univ_succ, mul_comm]), funext fun z => ?_⟩)) (by positivity)
    have := congrFun hG fun v => (z v).1
    simp only [tensor2, Finset.sum_apply, ← Finset.sum_mul] at this ⊢
    rw [← this]
    rfl
  obtain ⟨f, hf, f1, hR⟩ := card_cone_asymp_restriction.ultralimitFiltration
    (Set.range fun W : FiniteTensor K V => ((2 : ℝ), ofFunction T * W, (1 : ℝ), ofFunction S * W))
    (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have e1 : 1 ≤ ε * ∑ n ∈ range (N + 1), p n 1 := by
      have := Finset.sum_le_sum fun n (_ : n ∈ range N) => hp1 n
      rw [sum_range_succ', ← mul_inv_cancel₀ hε.ne']
      simp at this
      gcongr
      linarith [(hAsympRestriction 0).nonneg2 1]
    refine ⟨_, card_cone_asymp_restriction.sum2 p hAsympRestriction (N + 1), ?_, ?_⟩
    · rw [Finset.sum_apply]
      exact pos_of_mul_pos_right (one_pos.trans_le e1) hε.le
    rintro _ ⟨W, rfl⟩
    have e2 := Finset.sum_le_sum fun n (_ : n ∈ range N) => hst n W
    have hScaledIneq := mul_le_mul_of_nonneg_left e1 ((hAsympRestriction 0).nonneg2 (ofFunction T * W))
    dsimp only
    simp only [Finset.sum_apply, ← Finset.mul_sum] at e2 ⊢
    rw [sum_range_succ' (fun n => p n (ofFunction T * W)), sum_range_succ (fun n => p n (ofFunction S * W))]
    linarith [(hAsympRestriction N).nonneg2 (ofFunction S * W)]
  obtain ⟨φ, hφ, hPhiConstraint⟩ := AsympRestriction.toFamily2 hf f1 {((2 : ℝ), ofFunction T, (1 : ℝ), ofFunction S)} (by
    rintro _ rfl U
    exact hR _ ⟨U, rfl⟩)
  have h1 : 2 * φ (ofFunction T) ≤ 1 * φ (ofFunction S) := hPhiConstraint _ rfl
  linarith [H φ hφ, hφ.one_le_height T t ht]

omit [Fintype X] in
lemma TensorRestricts.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, TensorRestricts (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    TensorRestricts (∑ t, S t) T := by
  choose A hA using h
  refine .trans (T := fun z : V → Σ t, Z t => T fun v => g v (z v))
    ⟨fun v x s => A s.1 v x s.2, fun x => ?_⟩ (TensorRestricts.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_of_injective (fun s v => ⟨s.1, s.2 v⟩) ?_ _ _ (fun z hz => ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl := congrArg Sigma.fst (congrFun e default)
    simp_all [funext_iff]
  · exact mul_eq_zero_of_right _ (Classical.byContradiction fun hT =>
      hz ⟨⟨_, fun v => cast (congrArg Z (H z hT v)) (z v).2⟩,
        funext fun v => Sigma.ext (H z hT v).symm (cast_heq _ _)⟩)

end TensorRestrictions
