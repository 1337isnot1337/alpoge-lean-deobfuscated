/- Reading edition
Rewrites level and defining matrix conditions using bounded indices and encoded lists to
establish computability of their conjunction for algebraic coordinates.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.A.AnalyticThetaArithmeticModel
import P.AdditionalResults.T.ThetaRelationsUnderFieldEmbeddings
import P.AdditionalResults.C.ComputableThetaRowEnumeration
import P.AdditionalResults.E.EncodedTupleSumEnumeration
import P.AdditionalResults.C.ComputableQuarterLatticeCongruence
import P.AdditionalResults.U.UniformPadicDefinabilityClosure

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.K
noncomputable section
namespace ListEncoding

theorem level_condition_iff_bounded_indices {g r : ℕ} (P : ℕ → Prop) : HoldsOnEveryCoset (fun b => P (clampIndex g r b)) ↔
    ∀ a < r ^ g * r ^ g, ∃ b < r ^ g * r ^ g, encodedQuarterCongr g r a b ∧ P b := by
  refine ⟨fun h a u => ?_, fun h a => ?_⟩
  · obtain ⟨b, v, w⟩ := h ((clampIndex g r).symm ⟨a, u⟩)
    exact ⟨_, (clampIndex g r b).2, (four_smul_torsion_sub_mem_iff ⟨a, u⟩ _).1 (by rwa [Equiv.symm_apply_apply]), w⟩
  · obtain ⟨b, u, v, w⟩ := h _ (clampIndex g r a).2
    refine ⟨(clampIndex g r).symm ⟨b, u⟩, ?_, by simpa using w⟩
    have := (four_smul_torsion_sub_mem_iff (clampIndex g r a) ⟨b, u⟩).2 v
    rwa [Equiv.symm_apply_apply] at this

theorem encoded_rows_iff_defining_matrices {Ω : Type} [Field Ω] (e : AlgNumbers →+* Ω)
    {A : (AlgNumbers × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × AlgNumbers))} (ζ : AlgNumbers) (g r D N : ℕ)
    (hA : ∀ (l : ℕ) (x : List ℕ → Ω),
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → LayeredIndex (Fin g) r, x (List.ofFn fun j => clampIndex g r (m j)) * row m (e ζ) M = 0)
    (Y : ℕ → Ω) (n : ℕ) (hn : n = r ^ g * r ^ g) :
    (∀ l < D + 1, ∀ x : ℕ → Ω,
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x (Encodable.encode t.1) * e t.2).sum = 0) →
      ((List.range (n ^ l)).map fun j =>
        x (Encodable.encode ((List.range l).map fun i => j / n ^ i % n)) *
        (((List.range l).map fun i => j / n ^ i % n).map Y).prod).sum = 0) ↔
      SatisfiesThetaRelations (e ζ) D N fun b => Y (clampIndex g r b) := by
  subst hn
  refine forall_congr' fun l => imp_congr Nat.lt_succ_iff ?_
  have j : Function.Injective fun m : Fin l → LayeredIndex (Fin g) r =>
      Encodable.encode (List.ofFn fun j => (clampIndex g r (m j) : ℕ)) := fun m m' h =>
    _root_.funext fun j => (clampIndex g r).injective
      (Fin.ext (congrFun (List.ofFn_injective (Encodable.encode_injective h)) j))
  rw [j.surjective_comp_right.forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa only [Nat.cast_le, Function.comp_apply] using hA l fun s => x (Encodable.encode s)
  · rw [← sum_index_tuples_eq_list_sum g r l fun s => x (Encodable.encode s) * (s.map Y).prod]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

attribute [local irreducible] Computable

open DefinableSets.U in
theorem level_and_matrices_section_defect [Primcodable AlgNumbers] {e : PadicEmbeddings} (he : EffectiveEmbedding e) :
    DefinableSets.U.IsComputablePredicate e fun (a : (AlgNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V =>
      HoldsOnEveryCoset (fun b => V 0 (clampIndex a.1.2.1 a.1.2.2 b) ≠ 0) ∧
        SatisfiesThetaRelations (e l a.1.1) a.2.1 a.2.2 fun b => V 0 (clampIndex a.1.2.1 a.1.2.2 b) := by
  have := he.toComputableArith2
  obtain ⟨A, hA, h⟩ := exists_computable_row_equations
  obtain ⟨n, en⟩ : ∃ n : (AlgNumbers × ℕ × ℕ) × ℕ × ℕ → ℕ,
    n = fun a => a.1.2.2 ^ a.1.2.1 * a.1.2.2 ^ a.1.2.1 := ⟨_, rfl⟩
  have hn : Computable n := by rw [en]; fun_prop
  have r : ComputablePred fun z : (((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      encodedQuarterCongr z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2 :=
    tailComplementSum.pred_comp computable_encodedQuarterCongr (g := fun z : (((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => (z.1.1.1.2, z.1.2, z.2))
      (by fun_prop)
  have a₁ : IsComputablePredicate e fun (a : (AlgNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ i < n a, ∃ j < n a,
      encodedQuarterCongr a.1.2.1 a.1.2.2 i j ∧ ¬ V 0 j = 0 :=
    .forall_lt2 hn (.exists_lt2 (hn.comp .fst) (.conj2 (.const r) ((IsUniformlyComputable.coord3 0 Computable.snd).eq .computable_zero).not2))
  have h₁ : Computable fun x : ((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ => A (x.1.1, x.2, x.1.2.2) :=
    hA.comp (by fun_prop)
  have a₃ : IsComputablePredicate e fun (x : ((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V => ∀ w ∈ A (x.1.1, x.2, x.1.2.2),
      (w.map fun t => V 0 (Encodable.encode t.1) * e l t.2).sum = 0 :=
    .forall_mem_list2 h₁ ((IsUniformlyComputable.list_sum ((IsUniformlyComputable.coord3 0 (tailComplementSum.encode2 (Computable.fst.comp .snd))).mul
      (.const (Computable.snd.comp .snd))) .snd).eq .computable_zero)
  have h₂ : Computable fun z : (((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range z.1.2).map fun i => z.2 / n z.1.1 ^ i % n z.1.1 := by fun_prop
  have h₃ : Computable fun x : ((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range (n x.1 ^ x.2) := by
    fun_prop
  have a₄ : IsComputablePredicate e fun (x : ((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V =>
      ((List.range (n x.1 ^ x.2)).map fun j =>
        V 0 (Encodable.encode ((List.range x.2).map fun i => j / n x.1 ^ i % n x.1)) *
        (((List.range x.2).map fun i => j / n x.1 ^ i % n x.1).map (V 1)).prod).sum = 0 :=
    (IsUniformlyComputable.list_sum ((IsUniformlyComputable.coord3 0 (tailComplementSum.encode2 h₂)).mul (IsUniformlyComputable.computable_list_prod (IsUniformlyComputable.coord3 1 Computable.snd) h₂)) h₃).eq
      .computable_zero
  have a₅ : IsComputablePredicate e fun (a : (AlgNumbers × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ k < a.2.1 + 1, ∀ x : ℕ → PadicAlgCl l,
      (∀ w ∈ A (a.1, k, a.2.2), (w.map fun t => x (Encodable.encode t.1) * e l t.2).sum = 0) →
      ((List.range (n a ^ k)).map fun j =>
        x (Encodable.encode ((List.range k).map fun i => j / n a ^ i % n a)) *
        (((List.range k).map fun i => j / n a ^ i % n a).map (V 0)).prod).sum = 0 :=
    .forall_lt2 (by fun_prop) (.all (a₃.imp3 a₄))
  refine (a₁.conj2 a₅).of_iff ?_
  rintro ⟨⟨ζ, g, r⟩, D, N⟩ l _ V
  subst en
  exact and_congr (level_condition_iff_bounded_indices fun j => V 0 j ≠ 0).symm
    (encoded_rows_iff_defining_matrices _ ζ g r D N (fun k x => h ζ g r k N _ _ x) (V 0) _ rfl)

open DefinableSets.U in
theorem computable_level_and_matrices [Primcodable AlgNumbers] {e : PadicEmbeddings} (he : EffectiveEmbedding e) :
    ComputablePred fun a : ((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgNumbers =>
      HoldsOnEveryCoset (fun b => a.2.getD (clampIndex a.1.1.2.1 a.1.1.2.2 b) 0 ≠ 0) ∧
        SatisfiesThetaRelations a.1.1.1 a.1.2.1 a.1.2.2 fun b => a.2.getD (clampIndex a.1.1.2.1 a.1.1.2.2 b) 0 := by
  have := he.toComputableArith2
  have hn : Computable fun a : ((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgNumbers =>
      a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1 := by fun_prop
  have hc : Computable fun x : (((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgNumbers) × ℕ => x.1.2.getD x.2 0 := by
    fun_prop
  have d : IsComputablePredicate e fun (a : ((AlgNumbers × ℕ × ℕ) × ℕ × ℕ) × List AlgNumbers) l _ _ => ∀ w : ℕ → PadicAlgCl l,
      (∀ i < a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1, w i = e l (a.2.getD i 0)) →
      HoldsOnEveryCoset (fun b => w (clampIndex a.1.1.2.1 a.1.1.2.2 b) ≠ 0) ∧
        SatisfiesThetaRelations (e l a.1.1.1) a.1.2.1 a.1.2.2 fun b => w (clampIndex a.1.1.2.1 a.1.1.2.2 b) :=
    .all ((IsComputablePredicate.forall_lt2 hn ((IsUniformlyComputable.coord3 0 Computable.snd).eq (.const hc))).imp3 ((level_and_matrices_section_defect he).comp .fst))
  refine (tailComplementSum.pred_comp (d.computablePred_of_effective he) (g := fun a => (a, 2)) (by fun_prop)).of_eq ?_
  rintro ⟨⟨⟨ζ, g, r⟩, D, N⟩, L⟩
  have k : (HoldsOnEveryCoset (fun b => e 2 (L.getD (clampIndex g r b) 0) ≠ 0) ∧
      SatisfiesThetaRelations (e 2 ζ) D N fun b => e 2 (L.getD (clampIndex g r b) 0)) ↔
      HoldsOnEveryCoset (fun b => L.getD (clampIndex g r b) 0 ≠ 0) ∧ SatisfiesThetaRelations ζ D N fun b => L.getD (clampIndex g r b) 0 := by
    rw [satisfiesRelations_map_iff]
    simp only [_root_.map_ne_zero, ← map_prod, ← map_mul, ← map_sum, _root_.map_eq_zero, K.SatisfiesThetaRelations]
  refine ⟨fun ⟨_, h⟩ => k.1 (h _ fun _ _ => rfl), fun h => ⟨inferInstance, fun w hw => ?_⟩⟩
  simp only [fun b : LayeredIndex (Fin g) r => hw _ (clampIndex g r b).2]
  exact k.2 h

end ListEncoding

end
