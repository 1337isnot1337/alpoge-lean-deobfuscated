/- Reading edition
Characterizes inertia fixedness through norm domination of conjugate differences over an
integral basis, and computes primitive elements and integral bases to show the inertia
condition is decidable.
-/

import P.Periods.D.DecidableNormDomination
import P.Periods.P.PadicEmbeddingAndIntegralBasisSeparation
import P.AdditionalResults.S.SmallIntegralBasisOfBoundedDiscriminant
import P.AdditionalResults.N.NumberFieldDiscriminantBounds
import P.AdditionalResults.S.SizeBoundsVersusNumberFieldHeights
import P.AdditionalResults.D.DecidableGaloisConjugacyOfLists

namespace PeriodLatticeRealization

open AbelianVarietyGalois IntermediateField NumberField Computable2.tailComplementSum

theorem inertia_fixed_iff_norm_dominated {α δ z : AlgNumbers} {l : List AlgNumbers} (int : ∀ x ∈ l, HasLargePadicNormWitness 0 x {v | v ∈ [1]}) {κ : Type}
    [NumberField ℚ⟮α, z⟯] (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)) (mem : ∀ i, ((b i : ℚ⟮α, z⟯) : AlgNumbers) ∈ l) :
    FixedByInertia ℚ⟮α⟯ δ z ↔ ∀ γ : RingAut AlgNumbers, γ α = α → γ z = z ∨ DominatedAtUnitPlaces δ 1 {w | w ∈ l.map fun x => γ x - x} := by
  have fix (γ : RingAut AlgNumbers) {s : Set AlgNumbers} (h : ∀ x ∈ s, γ x = x) : ∀ x ∈ adjoin ℚ s, γ x = x := fun x hx => by
    induction hx using adjoin_induction <;> simp_all
  refine ⟨fun h γ hγ => or_iff_not_imp_left.2 fun ne p _ ι u => ?_, fun h p _ ι γ u f => ?_⟩
  · obtain ⟨i, hi⟩ := exists_basis_norm_ge_one_of_not_fixed (ι := ι) (adjoin.mono ℚ {α} {α, z} (by simp)) (fun s f => fix s.1 (by
      rintro _ (rfl | rfl)
      exacts [s.2 _ (mem_adjoin_simple_self ℚ _), h p ι s u f])) b (γ := ⟨γ, fix γ (by simpa using hγ)⟩)
      (subset_adjoin ℚ _ (by simp)) ne
    exact ⟨_, List.mem_map_of_mem (mem i), fun o => by norm_num [show γ _ - _ = 0 from o] at hi, by simpa using hi⟩
  refine (h γ.1 (γ.2 _ (mem_adjoin_simple_self ℚ α))).resolve_right fun d => ?_
  obtain ⟨_, m, -, le⟩ := d p ι u
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, m, -, le'⟩ := int x hx p ι (Fact.out : p.Prime).pos
  rw [List.mem_singleton.1 m] at le'
  rw [map_one, norm_one] at le le'
  exact le.not_gt (by simpa using f x le')

theorem exists_computable_integral_basis_bound : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (L : ComplexSubfield) [NumberField L] β n, L ≤ ℚ⟮β⟯ → β ∈ Computable2.boundedAlgebraics2 n →
    ∃ (κ : Type) (b : Module.Basis κ ℤ (𝓞 L)), ∀ i,
      ((b i : L) : AlgNumbers) ∈ Computable2.boundedAlgebraics2 (H n) ∧ HasLargePadicNormWitness 0 (b i : L) {v | v ∈ [1]} := by
  obtain ⟨Φ, ⟨hΦ, -⟩, additional_joint_input_proof⟩ := Computable2.degree_discr_bound_of_small_generator
  obtain ⟨Ψ, ⟨hΨ, -⟩, basis⟩ := Computable2.exists_small_integral_basis2
  refine ⟨fun n => Ψ (n + Φ n), by fun_prop, fun L _ β n le ⟨P, p₁, p₂, p₃, p₄⟩ => ?_⟩
  obtain ⟨d₁, d₂⟩ := additional_joint_input_proof ℚ⟮β⟯ n (AdjoinSimple.gen ℚ β) (lift_injective _ ((lift_adjoin_simple ℚ _ _).trans
    (lift_top ℚ _).symm)) ⟨P, p₁, p₂, p₃, Subtype.ext ((Polynomial.aeval_algHom_apply
      (algebraMap ℚ⟮β⟯ AlgNumbers).toIntAlgHom _ P).symm.trans p₄)⟩
  let _ := (inclusion le).toRingHom.toAlgebra
  obtain ⟨b, hb⟩ := basis L (n + Φ n) (le_add_right ((finrank_le_of_le_right le).trans d₁)) (le_add_left
    ((Int.natAbs_le_of_dvd_ne_zero (discr_dvd_discr L ℚ⟮β⟯) (discr_ne_zero _)).trans d₂))
  exact ⟨_, b, fun i => ⟨(hb i).imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
    (Polynomial.aeval_algHom_apply (algebraMap L AlgNumbers).toIntAlgHom _ P).trans (by rw [k.2.2.2, map_zero])⟩,
    fun p _ ι _ => ⟨1, List.mem_cons_self, one_ne_zero, by simpa using Computable2.norm_mul_le_one_of_integral (m := 1) (z := ι (b i : L)) (by
      rw [Nat.cast_one, one_mul]
      exact map_isIntegral_int (ι.comp (algebraMap L AlgNumbers)) (b i).2)⟩⟩⟩

attribute [local irreducible] Computable HasLargePadicNormWitness DominatedAtUnitPlaces

attribute [local irreducible] adjoin in
theorem exists_computable_primitive_element [Primcodable AlgNumbers] [ComputableArith] :
    ∃ G : AlgNumbers × AlgNumbers → AlgNumbers, Computable G ∧ ∀ x, x.1 ∈ ℚ⟮G x⟯ ∧ x.2 ∈ ℚ⟮G x⟯ := by
  have final_consequence := Computable2.GaloisConjugacy.computable_mem_gen Computable2.listConjugacy_decidable
  have h₁ := pred_comp final_consequence (g := fun x : (AlgNumbers × AlgNumbers) × AlgNumbers => (x.2, x.1.1)) (by fun_prop)
  have h₂ := pred_comp final_consequence (g := fun x : (AlgNumbers × AlgNumbers) × AlgNumbers => (x.2, x.1.2)) (by fun_prop)
  refine exists_computable_choice (r := fun (x : AlgNumbers × AlgNumbers) (β : AlgNumbers) => x.1 ∈ ℚ⟮β⟯ ∧ x.2 ∈ ℚ⟮β⟯) (pred_and h₁ h₂) fun x => ?_
  have : FiniteDimensional ℚ ℚ⟮x.1, x.2⟯ := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  obtain ⟨β, e⟩ := Field.exists_primitive_element ℚ ℚ⟮x.1, x.2⟯
  have := (lift_top ℚ _).symm.trans ((congrArg lift e.symm).trans (lift_adjoin_simple ℚ _ β))
  exact ⟨β, this.le (subset_adjoin ℚ _ (by simp)), this.le (subset_adjoin ℚ _ (by simp))⟩

theorem exists_computable_integral_basis_list [Primcodable AlgNumbers] [ComputableArith] : ∃ l : AlgNumbers × AlgNumbers → List AlgNumbers, Computable l ∧ ∀ α z,
    (∀ x ∈ l (α, z), HasLargePadicNormWitness 0 x {v | v ∈ [1]}) ∧ ∃ (κ : Type) (_ : NumberField ℚ⟮α, z⟯)
      (b : Module.Basis κ ℤ (𝓞 ℚ⟮α, z⟯)), ∀ i, ((b i : ℚ⟮α, z⟯) : AlgNumbers) ∈ l (α, z) := by
  classical
  have field (α z : AlgNumbers) : NumberField ℚ⟮α, z⟯ := { to_finiteDimensional := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral }
  obtain ⟨G, hG, gen⟩ := exists_computable_primitive_element
  obtain ⟨S, hS, short⟩ := Computable2.GaloisConjugacy.exists_computable_conjugate_closure
  obtain ⟨R, hR, list⟩ := Computable2.GaloisConjugacy.exists_computable_bounded_root_enum
  obtain ⟨H, hH, basis⟩ := exists_computable_integral_basis_bound
  have int := pred_comp computable_weighted_tuple_bound (g := fun x : (AlgNumbers × AlgNumbers) × AlgNumbers => (0, x.2, [1])) (by fun_prop)
  have all : Computable fun x => R (H (S [G x]).2) := by fun_prop
  refine ⟨_, list_filter all (h := fun _ w => decide (HasLargePadicNormWitness 0 w {v | v ∈ [1]})) int.decide,
    fun α z => ⟨fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2, ?_⟩⟩
  obtain ⟨κ, b, hb⟩ := basis ℚ⟮α, z⟯ _ _ (adjoin_le_iff.2 (Set.pair_subset (gen (α, z)).1 (gen (α, z)).2))
    (((short [G (α, z)]).2 _).1 ((short _).1 _ List.mem_cons_self))
  exact ⟨κ, field α z, b, fun i => List.mem_filter.2 ⟨(list _ _).2 (hb i).1, decide_eq_true (hb i).2⟩⟩

theorem computablePred_inertia_fixed [Primcodable AlgNumbers] (field : fieldOpsComputable) :
    ComputablePred fun x : AlgNumbers × AlgNumbers × AlgNumbers => FixedByInertia ℚ⟮x.1⟯ x.2.1 x.2.2 := by
  have : ComputableArith := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := Computable2.GaloisConjugacy.exists_computable_fixing_conjugates Computable2.listConjugacy_decidable
  obtain ⟨l, hl, h⟩ := exists_computable_integral_basis_list
  have test : ComputablePred fun x : AlgNumbers × AlgNumbers × AlgNumbers => ∀ t ∈ I ([x.1], x.2.2 :: l (x.1, x.2.2)),
      assocLookup (x.2.2 :: l (x.1, x.2.2)) t x.2.2 = x.2.2 ∨ DominatedAtUnitPlaces x.2.1 1
        {w | w ∈ (l (x.1, x.2.2)).map fun y => assocLookup (x.2.2 :: l (x.1, x.2.2)) t y - y} := by
    refine pred_forall_mem_list ?_ (by fun_prop)
    exact pred_or (pred_eq (by fun_prop) (by fun_prop)) (pred_comp computable_norm_dominated
      (g := fun x : (AlgNumbers × AlgNumbers × AlgNumbers) × List AlgNumbers => (x.1.2.1, 1, (l (x.1.1, x.1.2.2)).map fun y =>
        assocLookup (x.1.2.2 :: l (x.1.1, x.1.2.2)) x.2 y - y)) (by fun_prop))
  refine test.of_eq fun ⟨α, δ, z⟩ => ?_
  obtain ⟨int, κ, _, b, mem⟩ := h α z
  rw [inertia_fixed_iff_norm_dominated int b mem]
  dsimp only
  generalize l (α, z) = l
  have key (γ : RingAut AlgNumbers) : assocLookup (z :: l) ((z :: l).map γ) z = γ z ∧
      (l.map fun x => assocLookup (z :: l) ((z :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨keyedLookup_map_eq γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [keyedLookup_map_eq γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ hγ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, by simpa using hγ, rfl⟩)
  obtain ⟨γ, hγ, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ (hγ α List.mem_cons_self)

end PeriodLatticeRealization
