/- Reading edition
Uses reduced polynomial traces to approximate successive filtered modules, then combines
residue independence and finite generation to promote approximation to submodule
containment.
-/

import P.Arithmetic.T.TracePolynomialFiltration

noncomputable section
namespace ArithmeticCore.Pipeline.PolynomialTraceGeneration
open coordinateData.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem exists_valuation_ring_polynomial_lift {W : ValuationSubring K} {q : K[X]} (hq : ∀ n, q.coeff n ∈ W) :
    ∃ P : W[X], P.map (algebraMap W K) = q :=
  (mem_lifts q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩)

theorem has_polynomial_trace_sub (f : L) {x y : L} {p q : K[X]} (hp : HasPolynomialTrace f x p) (hq : HasPolynomialTrace f y q) :
    HasPolynomialTrace f (x - y) (p - q) := by
  rw [HasPolynomialTrace, map_sub, AddSubgroupClass.coe_sub, hp, hq, map_sub]

def mulLinearMap2 (W : ValuationSubring K) (f : L) : L →ₗ[W] L where
  toFun x := f * x
  map_add' := mul_add f
  map_smul' c x := by change f * ((c : K) • x) = (c : K) • (f * x); rw [mul_smul_comm]

theorem mul_linear_map_apply (W : ValuationSubring K) (f x : L) : mulLinearMap2 W f x = f * x := rfl

theorem valuation_subring_smul_eq {W : ValuationSubring K} {a : K} (ha : a ∈ W) (x : L) : (⟨a, ha⟩ : W) • x = a • x := rfl

theorem weightedSpanBound_self (W : ValuationSubring K) {r : ℕ} (e : Fin r → L) (j : Fin r) : InSubringSpan W.toSubring e (e j) := by
  classical
  exact ⟨Pi.single j 1, fun i => by by_cases hij : i = j <;> simp [hij], by simp [Pi.single_apply]⟩

theorem fg_of_finite_span_description {W : ValuationSubring K} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, InSubringSpan W.toSubring e x ↔ x ∈ S) : S.FG := by
  have hSpanEq : S = Submodule.span W (Set.range e) := by
    refine le_antisymm (fun x hx => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (he _).1 (weightedSpanBound_self W e j)))
    obtain ⟨a, ha, hx⟩ := (he x).2 hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← valuation_subring_smul_eq (W := W) (ha j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hSpanEq]
  exact Submodule.fg_span (Set.finite_range e)

theorem mem_maximal_ideal_smul_of_residue_zero {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, InSubringSpan W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : residualTranscendenceLocus W f) => V.1.reduce2 (e i)))
    {w : L} (hw : w ∈ S) (h0 : ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 w = 0) : w ∈ maximalIdeal W • S := by
  have hEMem : ∀ j, e j ∈ S := fun j => (he _).1 (weightedSpanBound_self W e j)
  obtain ⟨a, ha, hwa⟩ := (he w).2 hw
  have ha' : ∀ j, a j ∈ W := ha
  have ha0 : ∀ j, residue W ⟨a j, ha' j⟩ = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun j => residue W ⟨a j, ha' j⟩) ?_
    funext V
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 V.1 V.2, hwa]
    have hmem : ∀ j ∈ Finset.univ, a j • e j ∈ V.1.V := fun j _ => by
      rw [Algebra.smul_def]; exact mul_mem ((V.1.above (a j)).2 (ha' j)) (hS _ (hEMem j) V.1 V.2)
    rw [(sum_mem_and_residue_sum2 V.1 _ _ hmem).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hAbove := hS _ (hEMem j) V.1 V.2
    rw [Pi.smul_apply, Algebra.smul_def (a j), V.1.residue_mul2 ((V.1.above (a j)).2 (ha' j)) hAbove]
    rw [show algebraMap K L (a j) = algebraMap K L ((⟨a j, ha' j⟩ : W) : K) from rfl, V.1.reduce_algebraMap3,
      ← Algebra.smul_def]
  rw [hwa]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← valuation_subring_smul_eq (W := W) (ha' j)]
  exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (ha0 j)) (hEMem j)

theorem le_of_residue_approximation {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S N : Submodule W L}
    (he : ∀ x, InSubringSpan W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : residualTranscendenceLocus W f) => V.1.reduce2 (e i)))
    (hN : ∀ x ∈ S, ∃ y ∈ N, x - y ∈ S ∧ ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 (x - y) = 0) : S ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal W) (fg_of_finite_span_description he)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun x hx => ?_
  obtain ⟨y, hy, h1, h2⟩ := hN x hx
  have ex : x = y + (x - y) := by ring
  rw [ex]
  exact Submodule.add_mem_sup hy (mem_maximal_ideal_smul_of_residue_zero he hS hli h1 h2)

theorem exists_trace_remainder_reducing_zero {W : ValuationSubring K} {f : L} {d : ℕ} (β : Fin d → L) {x y z : L} {P coordinateData highPart2 : Fin d → W[X]}
    (hP : ∀ a, HasPolynomialTrace f (x * β a) ((P a).map (algebraMap W K)))
    (hPa : ∀ a, HasPolynomialTrace f (y * β a) ((coordinateData a).map (algebraMap W K)))
    (hPb : ∀ a, HasPolynomialTrace f (z * β a) ((highPart2 a).map (algebraMap W K)))
    (hResidue18 : ∀ a, (P a).map (residue W) = (coordinateData a).map (residue W) + X * (highPart2 a).map (residue W)) :
    ∃ q : Fin d → W[X], (∀ a, HasPolynomialTrace f ((x - (y + f * z)) * β a) ((q a).map (algebraMap W K))) ∧
      ∀ a, (q a).map (residue W) = 0 := by
  refine ⟨fun a => P a - (coordinateData a + X * highPart2 a), fun a => ?_, fun a => ?_⟩
  · have e : (x - (y + f * z)) * β a = x * β a - (y * β a + f * (z * β a)) := by ring
    rw [e]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    exact has_polynomial_trace_sub f (hP a) (has_trace_add f (hPa a) (has_trace_mul_generator f (hPb a)))
  · simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [hResidue18 a, sub_self]

theorem mem_reduced_trace_space_iff {W : ValuationSubring K} {f : L} {d : ℕ} {β : Basis (Fin d) K⟮f⟯ L} {n : ℕ} {v} :
    v ∈ T W f β n ↔ ∃ x ∈ integralRiemannRochSpace W f n, ∃ P : Fin d → W[X],
      (∀ a, HasPolynomialTrace f (x * β a) ((P a).map (algebraMap W K))) ∧ v = fun a => (P a).map (residue W) := Iff.rfl

theorem approx [IsAlgClosed K] [hasGraphSizeBound K L] {W : ValuationSubring K} {f : L} {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (hfNeZero3 : f ≠ 0) (hfc : ∀ V ∈ residualTranscendenceLocus W f, f ∈ V.V) {n : ℕ}
    (hz : ∀ w, (∀ V ∈ residualTranscendenceLocus W f, w ∈ V.V) → ∀ q : Fin d → W[X],
      (∀ a, HasPolynomialTrace f (w * β a) ((q a).map (algebraMap W K))) → (∀ a, (q a).map (residue W) = 0) →
        ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 w = 0)
    (hT : ∀ v ∈ T W f β (n + 1), ∃ a ∈ T W f β n, ∃ b ∈ T W f β n, v = a + (X : (ResidueField W)[X]) • b)
    {x : L} (hx : x ∈ integralRiemannRochSpace W f (n + 1)) (hl : ∀ a, ∃ P : W[X], HasPolynomialTrace f (x * β a) (P.map (algebraMap W K))) :
    ∃ y ∈ integralRiemannRochSpace W f n ⊔ (integralRiemannRochSpace W f n).map (mulLinearMap2 W f), x - y ∈ integralRiemannRochSpace W f (n + 1) ∧ ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 (x - y) = 0 := by
  choose P hP using hl
  obtain ⟨u, hu, v, hvMem, hResidue18⟩ := hT _ (mem_reduced_trace_space_iff.2 ⟨x, hx, P, hP, rfl⟩)
  obtain ⟨y, hy, coordinateData, hPa, hEval⟩ := mem_reduced_trace_space_iff.1 hu
  obtain ⟨z, hz', highPart2, hPb, ev⟩ := mem_reduced_trace_space_iff.1 hvMem
  have hResidueEq : ∀ a, (P a).map (residue W) = (coordinateData a).map (residue W) + X * (highPart2 a).map (residue W) := fun a => by
    have := congrFun hResidue18 a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hEval, ev] at this
    exact this
  obtain ⟨q, hq, hqSpec⟩ := exists_trace_remainder_reducing_zero β hP hPa hPb hResidueEq
  have hw : x - (y + f * z) ∈ integralRiemannRochSpace W f (n + 1) :=
    sub_mem hx (add_mem (stable_coords_mono W f hfNeZero3 hy) (generator_mul_mem_succ W f hfNeZero3 hfc hz'))
  refine ⟨y + f * z, Submodule.add_mem_sup hy ?_, hw, hz _ ((mem_stable_coords_iff W f).1 hw).2 q hq hqSpec⟩
  exact Submodule.mem_map.2 ⟨z, hz', mul_linear_map_apply W f z⟩

theorem mul_mem_submodule_of_mem_subring {A : Subring L} (G : Submodule A L) {c x : L} (hc : c ∈ A) (hx : x ∈ G) : c * x ∈ G :=
  G.smul_mem ⟨c, hc⟩ hx

theorem filtered_le_of_mul_recurrence {W : ValuationSubring K} {f : L} (S : ℕ → Submodule W L) (mono : ∀ n, S n ≤ S (n + 1)) {n₀ : ℕ}
    (step : ∀ n, n₀ ≤ n → S (n + 1) ≤ S n ⊔ (S n).map (mulLinearMap2 W f)) {r : ℕ} {e : Fin r → L}
    (he : ∀ x ∈ S n₀, InSubringSpan W.toSubring e x) (G : Submodule (gen W.toSubring {f}) L) (hG : ∀ j, e j ∈ G) :
    ∀ m, ∀ x ∈ S m, x ∈ G := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun hmn => monotone_nat_of_le_succ mono hmn
  have base : ∀ x ∈ S n₀, x ∈ G := fun x hx => by
    obtain ⟨a, ha, hx⟩ := he x hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem_submodule_of_mem_subring G (algebraMap_mem_gen (ha j)) (hG j)
  intro m
  induction m with
  | zero => exact fun x hx => base x (hmono (Nat.zero_le _) hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m + 1 ≤ n₀
    · exact base x (hmono hm hx)
    · obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (step m (by omega) hx)
      obtain ⟨z', hz', e2⟩ := Submodule.mem_map.1 hz
      rw [← e1, ← e2, mul_linear_map_apply]
      exact G.add_mem (ih y hy) (mul_mem_submodule_of_mem_subring G (mem_gen_of_mem (Set.mem_singleton f)) (ih z' hz'))

end ArithmeticCore.Pipeline.PolynomialTraceGeneration
