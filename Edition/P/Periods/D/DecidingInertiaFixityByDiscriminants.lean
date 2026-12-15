/- Reading edition
Characterizes inertia fixity above a prime threshold using discriminants and constructs
computable tests from finite witnesses for both outcomes.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.AdditionalResults.D.DiscriminantBoundsFromRamification
import P.AdditionalResults.D.DecidableGaloisConjugacyOfLists

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField IntermediateField AbelianVarietyArithmetic.ArithmeticAuxiliaries

variable {L : ComplexSubfield} [NumberField L] {p n : ℕ}

private theorem exists_moved_basis_norm_ge_one [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L) (ι : AlgNumbers →+* PadicAlgCl p) {γ : RingAut AlgNumbers}
    {z : AlgNumbers} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ := unit_separation_of_unramified (unramified_bound_of_not_dvd_discr h) (ι.comp ((γ : AlgNumbers →+* AlgNumbers).comp (algebraMap L AlgNumbers)))
    (ι.comp (algebraMap L AlgNumbers)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) AlgNumbers
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (norm_le_of_integer_basis_bound ((ι.comp ((γ : AlgNumbers →+* AlgNumbers).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem inertia_discriminant_criterion : InertiaDiscriminantCriterion := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : ComplexSubfield) := {}
    refine FieldOfDefinitionBounds.not_dvd_discr_of_unramified2 (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz => h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((Hypotheses.CoordinateRankEmbedding.place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ AlgNumbers), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := exists_moved_basis_norm_ge_one (h p hp.out hn) ι hz ne
  exact hi.not_gt (by simpa using f _ (hStepLe3 (ι.comp (algebraMap L AlgNumbers)) _))

private theorem exists_large_norm_of_dvd_discr [hp : Fact p.Prime] (h : (p : ℤ) ∣ discr L) : ∃ (x y : 𝓞 L) (k : ℕ)
    (ι : L →+* PadicAlgCl p), y * p = x ^ (k + 1) ∧ ‖(p : PadicAlgCl p)‖ < ‖ι x‖ := by
  by_contra! c
  have hu : AbelianVarietyArithmetic.InertiaFixesTorsion L p := fun ι z hz => by
    have le : (Ideal.span {(p : 𝓞 L)}).radical ≤ (embeddingPrime ι).asIdeal := (embeddingPrime ι).isPrime.isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ((nat_cast_mem_embedding_prime_iff ι).2 dvd_rfl))
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := SetLike.not_le_iff_exists.1 fun s : (Ideal.span {(p : 𝓞 L)}).radical ≤
        (embeddingPrime ι).asIdeal ^ 2 => by
      obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 s
      have I₀ : I ≠ 0 := by
        rintro rfl
        simpa [hp.out.ne_zero] using Ideal.le_radical.trans hI.le
      have : (embeddingPrime ι).asIdeal * I ≤ (embeddingPrime ι).asIdeal ^ 2 * I := hI ▸ fun a ha => Ideal.mem_radical_of_pow_mem
        (hI ▸ Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (mul_pow _ I 2 ▸ Ideal.pow_mem_pow ha 2))
      rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right I₀, sq] at this
      exact (embeddingPrime ι).irreducible.not_isUnit ((embeddingPrime ι).irreducible.squarefree _ this)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.pow_mem_of_pow_mem _ hk k.le_succ)
    have hIotaBound := valuation_of_mem_not_mem_sq (le ⟨k, hk⟩) hx
    have lt : ‖ι x‖ < 1 := le ⟨k, hk⟩
    have pos : 0 < ‖ι x‖ := norm_pos_iff.2 fun e => hx (by
      rw [map_eq_zero, RingOfIntegers.coe_eq_zero_iff] at e
      exact e ▸ zero_mem _)
    have e := norm_eq_uniformizer_norm_zpow ι hIotaBound (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : L) ≠ 0)
    rw [map_natCast] at e
    have up : ‖(p : PadicAlgCl p)‖ ≤ ‖ι x‖ := e.trans_le ((zpow_le_zpow_right_of_le_one₀ pos lt.le
      ((zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 (e ▸ norm_nat_cast_lt_one_iff_dvd.2 dvd_rfl))).trans_eq (zpow_one _))
    exact ⟨_, by rw [norm_eq_uniformizer_norm_zpow ι hIotaBound hz, le_antisymm (c x y k ι hy) up, norm_prime_cast, inv_zpow']⟩
  have h2 := discr_lower_bound_of_separation le_rfl (unit_separation_of_unramified hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_nat_cast_lt_one_iff_dvd.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

private theorem inertia_fixed_iff_adjoin_discr {z : AlgNumbers} [NumberField ℚ⟮z⟯] :
    IsFixedByLargePrimeInertia n z ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr ℚ⟮z⟯ :=
  Iff.trans ⟨fun h x hx p hp ι γ hn f => Computable2.tailComplementSum.mem_fixingGroup_gen_iff.2 (@h p hp ι γ hn f) x hx,
    fun h => h z (mem_adjoin_simple_self ℚ z)⟩ (inertia_discriminant_criterion _ n)

private theorem numberField_adjoin_algebraic (z : AlgNumbers) : NumberField ℚ⟮z⟯ :=
  have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  {}

private theorem inertia_fixed_iff_list_witness {z : AlgNumbers} : IsFixedByLargePrimeInertia n z ↔ ∃ l : List AlgNumbers,
    (∀ x ∈ l, HasLargePadicNormWitness n x {w | w ∈ [1]}) ∧
      ∀ γ : RingAut AlgNumbers, γ z = z ∨ HasLargePadicNormWitness n 1 {w | w ∈ l.map fun x => γ x - x} := by
  have := numberField_adjoin_algebraic z
  refine ⟨fun h => ⟨Finset.univ.toList.map fun i => (RingOfIntegers.basis ℚ⟮z⟯ i : ℚ⟮z⟯), fun x hx p _ ι _ => ?_,
    fun γ => or_iff_not_imp_left.2 fun ne p hp ι hn => ?_⟩, fun ⟨l, int, h⟩ p _ ι γ hn f =>
      (h γ).resolve_right fun d => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨1, by simp, one_ne_zero, by simpa using hStepLe3 (ι.comp (algebraMap ℚ⟮z⟯ AlgNumbers)) _⟩
  · obtain ⟨i, hi⟩ := exists_moved_basis_norm_ge_one (inertia_fixed_iff_adjoin_discr.1 h p hp.out hn) ι (mem_adjoin_simple_self ℚ z) ne
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))),
      fun e => hi.not_gt (by simp [e]), by rwa [map_one, norm_one]⟩
  obtain ⟨_, m, -, le⟩ := d p ι hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact le.not_gt (by simpa using f x (by simpa using int x hx p ι hn))

private theorem not_inertia_fixed_iff_power_witness {z : AlgNumbers} : ¬ IsFixedByLargePrimeInertia n z ↔ ∃ w : AlgNumbers × ℕ × ℕ, w.2.1.Prime ∧
    w.1 ∈ ℚ⟮z⟯ ∧ HasLargePadicNormWitness n (w.1 ^ (w.2.2 + 1)) {v | v ∈ [(w.2.1 : AlgNumbers)]} ∧
      ¬ HasLargePadicNormWitness n w.1 {v | v ∈ [(w.2.1 : AlgNumbers)]} := by
  have := numberField_adjoin_algebraic z
  rw [inertia_fixed_iff_adjoin_discr]
  refine ⟨fun h => ?_, fun ⟨⟨x, p, k⟩, hp, hx, d, d'⟩ h => d' fun q hq ι hn =>
    ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩⟩
  · push Not at h
    obtain ⟨p, hp, hn, h⟩ := h
    have := Fact.mk hp
    obtain ⟨x, y, k, ι, e, lt⟩ := exists_large_norm_of_dvd_discr h
    refine ⟨⟨(x : ℚ⟮z⟯), p, k⟩, hp, Subtype.prop _, fun q _ τ _ =>
      ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩, fun d => ?_⟩
    · have := congrArg (algebraMap _ AlgNumbers) e
      rw [map_mul, map_pow, map_natCast] at this
      refine (congrArg (‖τ ·‖) this).ge.trans ?_
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hStepLe3 (τ.comp (algebraMap ℚ⟮z⟯ AlgNumbers)) y)
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic ℚ⟮z⟯ AlgNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let τ : AlgNumbers →ₐ[ℚ⟮z⟯] PadicAlgCl p := IsAlgClosed.lift
    obtain ⟨_, m, -, le⟩ := d p τ.toRingHom hn
    rw [List.mem_singleton.1 m, map_natCast] at le
    exact lt.not_ge ((congrArg norm (τ.commutes _)).ge.trans le)
  obtain ⟨_, m, -, le⟩ := d q ι hn
  rw [List.mem_singleton.1 m, map_pow, norm_pow, map_natCast] at le
  rw [map_natCast]
  by_cases c : q ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.out hp).1 c
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    obtain ⟨a, ha⟩ := unramified_bound_of_not_dvd_discr (h q hp hn) (ι.comp (algebraMap ℚ⟮z⟯ AlgNumbers)) ⟨x, hx⟩ (mt Subtype.ext_iff.1 x₀)
    have lt := (pow_lt_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1 (le.trans_lt (norm_nat_cast_lt_one_iff_dvd.2 c))
    rw [show ‖ι x‖ = _ from ha] at lt ⊢
    rw [norm_prime_cast, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ one_lt_prime_cast2.le (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ one_lt_prime_cast2).1 lt))
  exact ((pow_le_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1
    (le.trans (IsUltrametricDist.norm_natCast_le_one _ _))).trans (not_lt.1 (mt norm_nat_cast_lt_one_iff_dvd.1 c))

open Computable2.tailComplementSum

attribute [local irreducible] Computable ComputablePred REPred HasLargePadicNormWitness IsFixedByLargePrimeInertia assocLookup

variable [Primcodable AlgNumbers]
  (hComputable16 : ComputablePred fun x : ℕ × AlgNumbers × List AlgNumbers => HasLargePadicNormWitness x.1 x.2.1 {z | z ∈ x.2.2})
include hComputable16

private theorem computable_padic_list_bound {α : Type} [Primcodable α] {f : α → ℕ} {u : α → AlgNumbers} {l : α → List AlgNumbers}
    (hf : Computable f) (hu : Computable u) (hl : Computable l) :
    ComputablePred fun a => HasLargePadicNormWitness (f a) (u a) {z | z ∈ l a} :=
  (pred_comp hComputable16 (hf.pair (hu.pair hl))).of_eq fun _ => Iff.rfl

section
variable [ComputableArith]

private theorem computable_inertia_list_witness {I : List AlgNumbers × List AlgNumbers → List (List AlgNumbers)} (hI : Computable I) :
    ComputablePred fun a : (ℕ × AlgNumbers) × List AlgNumbers => (∀ x ∈ a.2, HasLargePadicNormWitness a.1.1 x {w | w ∈ [1]}) ∧
    ∀ t ∈ I ([], a.1.2 :: a.2), assocLookup (a.1.2 :: a.2) t a.1.2 = a.1.2 ∨
      HasLargePadicNormWitness a.1.1 1 {w | w ∈ a.2.map fun x => assocLookup (a.1.2 :: a.2) t x - x} := by
  refine pred_and ?_ ?_
  · refine pred_forall_mem_list ?_ (by fun_prop)
    exact computable_padic_list_bound hComputable16 (by fun_prop) .snd (.const _)
  refine pred_forall_mem_list ?_ (by fun_prop)
  exact pred_or (pred_eq (by fun_prop) (by fun_prop)) (computable_padic_list_bound hComputable16 (by fun_prop) (.const _) (by fun_prop))

private theorem computable_ramification_witness : ComputablePred fun b : (ℕ × AlgNumbers) × AlgNumbers × ℕ × ℕ => b.2.2.1.Prime ∧ b.2.1 ∈ ℚ⟮b.1.2⟯ ∧
    HasLargePadicNormWitness b.1.1 (b.2.1 ^ (b.2.2.2 + 1)) {v | v ∈ [(b.2.2.1 : AlgNumbers)]} ∧
      ¬ HasLargePadicNormWitness b.1.1 b.2.1 {v | v ∈ [(b.2.2.1 : AlgNumbers)]} := by
  have h₁ : Computable fun b : (ℕ × AlgNumbers) × AlgNumbers × ℕ × ℕ => b.1.1 := by fun_prop
  have h₂ : Computable fun b : (ℕ × AlgNumbers) × AlgNumbers × ℕ × ℕ => b.2.1 := by fun_prop
  have h₃ : Computable fun b : (ℕ × AlgNumbers) × AlgNumbers × ℕ × ℕ => b.2.2.1 := by fun_prop
  have h₄ : Computable fun b : (ℕ × AlgNumbers) × AlgNumbers × ℕ × ℕ => [(b.2.2.1 : AlgNumbers)] := by fun_prop
  have h₅ : Computable fun b : (ℕ × AlgNumbers) × AlgNumbers × ℕ × ℕ => b.2.2.2 + 1 := by fun_prop
  have h₆ := pred_comp (Computable2.GaloisConjugacy.computable_mem_gen Computable2.listConjugacy_decidable) ((Computable.snd.comp (Computable.fst)).pair h₂)
  exact pred_and (pred_nat_prime h₃) (pred_and h₆ (pred_and
    (computable_padic_list_bound hComputable16 h₁ (computable_pow7 h₂ h₅) h₄)
    (computable_padic_list_bound hComputable16 h₁ h₂ h₄).not))

end

theorem computable_inertia_fixed (field : fieldOpsComputable) :
    ComputablePred fun x : ℕ × AlgNumbers => IsFixedByLargePrimeInertia x.1 x.2 := by
  have : ComputableArith := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := Computable2.GaloisConjugacy.exists_computable_fixing_conjugates Computable2.listConjugacy_decidable
  have yes := Computable2.ComputableAlg.rePred_exists_of_computablePred (computable_inertia_list_witness hComputable16 hI)
  have no := Computable2.ComputableAlg.rePred_exists_of_computablePred (computable_ramification_witness hComputable16)
  simp only [← not_inertia_fixed_iff_power_witness] at no
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.of_eq fun a => ?_, no⟩
  rw [inertia_fixed_iff_list_witness]
  dsimp only
  refine exists_congr fun l => and_congr_right' ?_
  have key (γ : RingAut AlgNumbers) : assocLookup (a.2 :: l) ((a.2 :: l).map γ) a.2 = γ a.2 ∧
      (l.map fun x => assocLookup (a.2 :: l) ((a.2 :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨keyedLookup_map_eq γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [keyedLookup_map_eq γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, nofun, rfl⟩)
  obtain ⟨γ, -, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ

end PeriodLatticeRealization
