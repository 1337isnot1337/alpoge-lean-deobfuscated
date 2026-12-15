/- Reading edition
Computes degrees of zero and pole divisors, establishes dimension bounds and principal
divisor invariance for Riemann–Roch spaces, and parametrizes places of a rational function
field.
-/

module
public import P.AdditionalResults.D.DivisorDegreesAndRiemannRochDimensions

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]
open DivisorTheory WithZero

theorem exists_transcendental_parameter : ∃ t : F, IsTranscendentalParameter k t := (hasGraphSizeBound.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem principal_divisor_apply (f : F) (P : Place2 k F) : principalDivisorOfFunction k f P = P.ord2 f := by
  have : (Function.support fun P : Place2 k F => P.ord2 f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [Place2.ord2]
    obtain ⟨t, h⟩ := exists_transcendental_parameter (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.exists_divisor hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [Place2.ord2, hD P, e])
  rw [principalDivisorOfFunction, dif_pos this]
  rfl

theorem principal_divisor_spec {f : F} (hf : f ≠ 0) : hasDivisor f (principalDivisorOfFunction k f) := fun P => by rw [principal_divisor_apply, P.v_eq_sum_V hf]

theorem principal_divisor_zero : principalDivisorOfFunction k (0 : F) = 0 := Finsupp.ext fun P => by simp [principal_divisor_apply, Place2.ord2]

theorem pole_divisor_spec {f : F} (hf : f ≠ 0) : IsPoleDivisor f (principalDivisorOfFunction k f)⁻ := pole_divisor_of_has_divisor (principal_divisor_spec hf)

theorem eq_of_le_of_degree_ge2 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := DivisorTheory.effective_eq_sum_single (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (degree_nonneg2 (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem principal_divisor_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : principalDivisorOfFunction k (f * g) = principalDivisorOfFunction k f + principalDivisorOfFunction k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, principal_divisor_apply, P.order_mul3 hf hg]

theorem principal_divisor_zpow (f : F) (n : ℤ) : principalDivisorOfFunction k (f ^ n) = n • principalDivisorOfFunction k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, principal_divisor_apply, P.order_zpow2, smul_eq_mul]

theorem principal_divisor_eq_zero_iff {f : F} : principalDivisorOfFunction k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [principal_divisor_apply, P.order_algebraMap]⟩
  obtain ⟨P, hP⟩ := exists_place_valuation_sub_constant_lt_one (transcendental_iff_not_constant.2 c) 0
  rw [map_zero, sub_zero, principal_divisor_spec (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem degree_zero_divisor_eq_finrank {t : F} (ht : Transcendental k t) : (principalDivisorOfFunction k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (IsTranscendentalParameter.mk ht).inv2
  rw [finrank_adjoin_eq_of_mutual_mem (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.degree_pole_divisor_eq_finrank (pole_divisor_of_has_divisor (has_divisor_inv
      (principal_divisor_spec fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem degree_pole_divisor_eq_finrank {t : F} (ht : Transcendental k t) : (principalDivisorOfFunction k t)⁻.degree = finrank k⟮t⟯ F := (IsTranscendentalParameter.mk ht).degree_pole_divisor_eq_finrank (pole_divisor_spec fun e => ht (e ▸ isAlgebraic_zero))

theorem degree_principal_divisor (f : F) : (principalDivisorOfFunction k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [principal_divisor_zero, map_zero]
  · exact exists_transcendental_parameter.elim fun _ h => h.degree_eq_zero_of_has_divisor (principal_divisor_spec hf)

theorem mem_principal_divisors_iff {D : Divisor3 k F} : D ∈ principalDivisors k F ↔ ∃ f : F, f ≠ 0 ∧ principalDivisorOfFunction k f = D := by
  have one : principalDivisorOfFunction k (1 : F) = 0 := principal_divisor_eq_zero_iff.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans principal_divisor_zero.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, hfNeZero3, rfl⟩ := h
    obtain ⟨g, hGNeZero, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero hfNeZero3 hGNeZero, principal_divisor_mul hfNeZero3 hGNeZero⟩
  | smul n D _ h =>
    obtain ⟨f, hfNeZero3, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ hfNeZero3, principal_divisor_zpow f n⟩

theorem mem_riemann_roch_iff_effective {D : Divisor3 k F} {f : F} (hf : f ≠ 0) : f ∈ combinedStageValue D ↔ 0 ≤ principalDivisorOfFunction k f + D := by
  rw [mem_riemann_roch_iff_neg_le_order hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, principal_divisor_apply, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance finiteDimensionalRiemannRoch (D : Divisor3 k F) : FiniteDimensional k (combinedStageValue D) := exists_transcendental_parameter.elim fun _ h => h.finite_dimensional D

theorem riemann_roch_eq_bot_of_degree_neg {D : Divisor3 k F} (hD : D.degree < 0) : combinedStageValue D = ⊥ := exists_transcendental_parameter.elim fun _ h => h.riemann_roch_eq_bot_of_degree_neg hD

theorem riemann_roch_dim_zero : divisorSpaceDimension (0 : Divisor3 k F) = 1 := by
  obtain ⟨t, h⟩ := exists_transcendental_parameter (k := k) (F := F)
  have a := h.riemann_roch_dim_le_degree_add_one (D := 0) (by simp)
  have b := card_le_bound (D := (0 : Divisor3 k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => mem_riemann_roch_iff_valuation_le.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem riemann_roch_dim_le_degree_add_one {D : Divisor3 k F} (hD : -1 ≤ D.degree) : (divisorSpaceDimension D : ℤ) ≤ D.degree + 1 := exists_transcendental_parameter.elim fun _ h => h.riemann_roch_dim_le_degree_add_one hD

theorem dim_bounds_sub_place (D : Divisor3 k F) (P : Place2 k F) :
    divisorSpaceDimension (D - point2 P) ≤ divisorSpaceDimension D ∧ divisorSpaceDimension D ≤ divisorSpaceDimension (D - point2 P) + 1 := exists_transcendental_parameter.elim fun _ h => h.dim_bounds_sub_place D P

theorem dim_le_sub_effective_add_degree (D : Divisor3 k F) {E : Divisor3 k F} (hE : 0 ≤ E) :
    (divisorSpaceDimension D : ℤ) ≤ divisorSpaceDimension (D - E) + E.degree := exists_transcendental_parameter.elim fun _ h => h.dim_le_sub_effective_add_degree D hE

theorem dim_add_principal {D : Divisor3 k F} (hD : D ∈ principalDivisors k F) (E : Divisor3 k F) : divisorSpaceDimension (E + D) = divisorSpaceDimension E := by
  obtain ⟨f, hfNeZero3, rfl⟩ := mem_principal_divisors_iff.1 hD
  rw [← sub_neg_eq_add, divisorSpaceDimension, riemann_roch_sub_divisor_eq_map_mul (inv_ne_zero hfNeZero3) (has_divisor_inv (principal_divisor_spec hfNeZero3))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero hfNeZero3)) _).finrank_eq.symm

theorem principal_of_degree_zero_dim_pos {D : Divisor3 k F} (hD : D.degree = 0) (h : 0 < divisorSpaceDimension D) : D ∈ principalDivisors k F := by
  obtain ⟨f, hf, hfNeZero3⟩ := (Submodule.ne_bot_iff (combinedStageValue D)).1 fun e => by
    rw [divisorSpaceDimension, e, finrank_bot] at h; exact h.false
  have := eq_of_le_of_degree_ge2 ((mem_riemann_roch_iff_effective hfNeZero3).1 hf) (by rw [map_add, degree_principal_divisor, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem effective_eq_sum_single {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := DivisorTheory.effective_eq_sum_single hD hN

theorem divisor_eq_of_le_of_degree_ge {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := eq_of_le_of_degree_ge2 h hd

theorem finite_evaluation_fibers {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : Place2 k F | P.ev t ∈ S}.Finite := (IsTranscendentalParameter.mk ht).finite_evaluation_fibers hS

theorem finite_valuation_ne_one3 {f : F} (hf : f ≠ 0) : {P : Place2 k F | P.1 f ≠ 1}.Finite := (principalDivisorOfFunction k f).hasFiniteSupport.subset fun P hP e => hP (by rw [principal_divisor_spec hf P, e]; rfl)

theorem exists_equiv_places_of_generator {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ Place2 k F, (e none).ord2 t = -1 ∧
    ∀ a, principalDivisorOfFunction k (t - algebraMap k F a) = point2 (e (some a)) - point2 (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := hasGraphSizeBound.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [finrank_adjoin_eq_of_mutual_mem (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : Divisor3 k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = point2 P := fun D h1 h2 =>
    (effective_eq_sum_single h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (sub_constant ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((degree_zero_divisor_eq_finrank (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((degree_pole_divisor_eq_finrank (ta a)).trans (congrArg _ (one a)))
  have hEqZIff : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.order_pos_iff_valuation_lt_one (n0 a), ← principal_divisor_apply]
    change max (principalDivisorOfFunction k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have hEqWIff : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((valuation_algebra_map_le_one P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (valuation_algebra_map_le_one P a))⟩, ← not_le, ← P.order_nonneg_iff_valuation_le_one2, ← principal_divisor_apply, not_le]
    change max (-principalDivisorOfFunction k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((hEqZIff a _).1 rfl).le (valuation_algebra_map_le_one _ a)
  have hSubPointModelEq : ∀ a, principalDivisorOfFunction k (t - algebraMap k F a) = point2 (z a) - point2 (w 0) := fun a => by
    rw [(hEqWIff a _).2 ((hEqWIff 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, hSubPointModelEq⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((hEqWIff 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((hEqWIff 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).ev_eq_of_residue ((hEqZIff a _).1 e.symm)).symm.trans ((z b).ev_eq_of_residue ((hEqZIff b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((hEqZIff _ P).2 (P.valuation_sub_ev_lt_one c)).symm⟩, ⟨none, ((hEqWIff 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (hSubPointModelEq 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((hEqWIff 0 _).1 e)
    change (w 0).ord2 t = -1
    simpa [principal_divisor_apply, ne] using this

end coordinateData.V

end
