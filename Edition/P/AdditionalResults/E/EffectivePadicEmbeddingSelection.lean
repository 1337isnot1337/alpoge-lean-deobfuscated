/- Reading edition
Combines finite automorphism orbits and decision hypotheses to select p-adic embeddings of
algebraic numbers for which formula truth on finite lists is computable.
-/

import P.AdditionalResults.C.ComputableSelectionAndRingCoding
import P.AdditionalResults.C.ComputabilityOfPadicFormulaTruth

namespace Computable2.PadicFormulaComputability

open tailComplementSum Filter

theorem eventually_formula_iff_of_pointwise_eq {ι : Type} {F : Filter ι} {p : ℕ} [Fact p.Prime] {w : ι → AlgNumbers → PadicAlgCl p}
    {e : AlgNumbers → PadicAlgCl p} (h : ∀ z, ∀ᶠ i in F, w i z = e z) (φ : ValuedFieldFormula) (s : ℕ → AlgNumbers) :
    ∀ᶠ i in F, (φ.realizePadic p fun k => w i (s k)) ↔ φ.realizePadic p fun k => e (s k) := by
  filter_upwards [eventually_all.2 fun k : Fin (φ.centeredMatrixOfCode + 1) => h (s k)] with i hi
  exact satisfies_congr φ fun k hk => hi ⟨k, Nat.lt_succ_of_le hk⟩

theorem finite_list_aut_orbit (xs : List AlgNumbers) : {imageList | ∃ g : RingAut AlgNumbers, xs.map g = imageList}.Finite := by
  induction xs with
  | nil => exact (Set.finite_singleton []).subset fun _ ⟨_, h⟩ => h.symm
  | cons x xs ih =>
    obtain ⟨P, h0, hP⟩ : IsAlgebraic ℚ x := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ((P.rootSet_finite AlgNumbers).image2 List.cons ih).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨g x, Polynomial.mem_rootSet.2 ⟨h0, ?_⟩, _, ⟨g, rfl⟩, rfl⟩
    have := Polynomial.aeval_algHom_apply (g : AlgNumbers →+* AlgNumbers).toRatAlgHom x P
    rwa [hP, map_zero] at this

theorem getD_map_of_map_zero {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]

variable [Primcodable AlgNumbers] {A : Type} [Primcodable A]

theorem exists_computable_code_map_zero : ∃ (c : AlgNumbers → ℕ) (s : ℕ → AlgNumbers), Computable c ∧ c 0 = 0 ∧ ∀ z, s (c z) = z := by
  classical
  refine ⟨fun z => if z = 0 then 0 else Encodable.encode z + 1,
    fun n => if n = 0 then 0 else (Encodable.decode (n - 1)).getD 0,
    ite_guard (pred_eq id' (const 0)) (const 0) (by fun_prop), by simp, fun z => ?_⟩
  by_cases h : z = 0 <;> simp [h]

variable [ComputableArith]

theorem re_pred_no_ring_embedding (h : PadicSentencesDecidable) {c : AlgNumbers → ℕ} {s : ℕ → AlgNumbers} (hc : Computable c)
    (hs : ∀ z, s (c z) = z) {R : A → ∀ (p : ℕ) [Fact p.Prime], (AlgNumbers → PadicAlgCl p) → Prop}
    (hR : IsPadicDefinable fun a p _ v => R a p fun z => v (c z)) :
    REPred fun x : ℕ × A => ¬ ∃ _ : Fact x.1.Prime, ∃ e : AlgNumbers →+* PadicAlgCl x.1, R x.2 x.1 e := by
  classical
  have v1 : IsPadicTermComputable fun (x : (A × List (AlgNumbers × AlgNumbers)) × AlgNumbers × AlgNumbers) _ _ v => v (c x.2.1) :=
    IsPadicTermComputable.coord3 (by fun_prop)
  have v2 : IsPadicTermComputable fun (x : (A × List (AlgNumbers × AlgNumbers)) × AlgNumbers × AlgNumbers) _ _ v => v (c x.2.2) :=
    IsPadicTermComputable.coord3 (by fun_prop)
  have v3 : IsPadicTermComputable fun (x : (A × List (AlgNumbers × AlgNumbers)) × AlgNumbers × AlgNumbers) _ _ v => v (c (x.2.1 + x.2.2)) :=
    IsPadicTermComputable.coord3 (by fun_prop)
  have hComputable : IsPadicTermComputable fun (x : (A × List (AlgNumbers × AlgNumbers)) × AlgNumbers × AlgNumbers) _ _ v => v (c (x.2.1 * x.2.2)) :=
    IsPadicTermComputable.coord3 (by fun_prop)
  have h1 := computablePred_prime_exists_of_diophantine h ((((IsPadicTermComputable.coord3 (const (c 1))).eq IsPadicTermComputable.one2).conj2
    (((v3.eq (v1.add v2)).conj2 (hComputable.eq (v1.mul v2))).forall_mem_list2 Computable.snd)).conj2
    (hR.index Computable.fst))
  refine (ComputableAlg.rePred_exists_of_computablePred (pred_comp h1.not (g := fun y : (ℕ × A) × List (AlgNumbers × AlgNumbers) => (y.1.1, y.1.2, y.2))
    (by fun_prop))).of_eq fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨l, hl⟩ ⟨hp, e, he⟩
    exact hl ⟨hp, fun k => e (s k), by simp [hs], by simpa only [hs] using he⟩
  · by_contra hh
    push Not at hh
    have hp : Fact x.1.Prime := (hh []).1
    have hh' : ∀ S : Finset (AlgNumbers × AlgNumbers), ∃ v : ℕ → PadicAlgCl x.1, (v (c 1) = 1 ∧ ∀ y ∈ S.toList,
        v (c (y.1 + y.2)) = v (c y.1) + v (c y.2) ∧ v (c (y.1 * y.2)) = v (c y.1) * v (c y.2)) ∧
        R x.2 x.1 fun z => v (c z) := fun S => (hh S.toList).2
    choose v hWitness using hh'
    have encode_nat3 : ∀ y : AlgNumbers × AlgNumbers, ∀ᶠ S : Finset (AlgNumbers × AlgNumbers) in
        (Ultrafilter.of (atTop : Filter (Finset (AlgNumbers × AlgNumbers))) : Filter _), y ∈ S.toList :=
      fun y => Eventually.filter_mono (Ultrafilter.of_le _)
        ((eventually_ge_atTop {y}).mono fun S hS => by simpa using hS)
    obtain ⟨e, he⟩ := exists_ringHom_eventually_eq (Ω := PadicAlgCl x.1) (Ultrafilter.of atTop)
      (fun S z => v S (c z))
      (Eventually.of_forall fun S => (hWitness S).1.1)
      (fun a b => (encode_nat3 (a, b)).mono fun S hS => ((hWitness S).1.2 _ hS).1)
      (fun a b => (encode_nat3 (a, b)).mono fun S hS => ((hWitness S).1.2 _ hS).2)
    obtain ⟨φ, -, hφ⟩ := hR
    obtain ⟨S, hS⟩ := (eventually_formula_iff_of_pointwise_eq (p := x.1) (w := fun S z => v S (c z)) (e := e) he (φ x.2) s).exists
    simp only [← hφ, hs] at hS
    exact hx ⟨hp, e, hS.1 (hWitness S).2⟩

theorem computable_pred_exists_embedding (h : PadicSentencesDecidable) (hc : ConjugacyDecidable) {P : PadicPredicate2 A} (hP : IsPadicDefinable P)
    {xs : A → List AlgNumbers} (hxs : Computable xs) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ e : AlgNumbers →+* PadicAlgCl x.1,
      P x.2 x.1 fun i => e ((xs x.2).getD i 0) := by
  obtain ⟨c, s, h1, h2, h3⟩ := exists_computable_code_map_zero
  have encode_nat3 : IsPadicDefinable fun (y : A × List AlgNumbers) p _ v => P y.1 p fun i => v (c (y.2.getD i 0)) :=
    (hP.comp Computable.fst (l := fun y : A × List AlgNumbers => y.2.map c) (by fun_prop)).of_iff
      fun y p _ v => by simp only [getD_map_of_map_zero h2]
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, re_pred_no_ring_embedding h h1 h3
    (R := fun a p _ w => P a p fun i => w ((xs a).getD i 0)) (encode_nat3.index (id'.pair hxs))⟩
  have hRePred := re_pred_no_ring_embedding h h1 h3
    (R := fun (y : A × List (List AlgNumbers)) p _ w => ∀ imageList ∈ y.2, ¬ P y.1 p fun i => w (imageList.getD i 0))
    ((encode_nat3.index (g := fun y : (A × List (List AlgNumbers)) × List AlgNumbers => (y.1.1, y.2))
      (by fun_prop)).negation.forall_mem_list2 Computable.snd)
  have hDecPred : ComputablePred fun y : (ℕ × A) × List (List AlgNumbers) =>
      y.1.1.Prime ∧ ∀ imageList ∈ y.2, ∃ g : RingAut AlgNumbers, (xs y.1.2).map g = imageList :=
    pred_and (pred_nat_prime (by fun_prop))
      (pred_forall_mem_list (r := fun (y : (ℕ × A) × List (List AlgNumbers)) imageList => ∃ g : RingAut AlgNumbers, (xs y.1.2).map g = imageList)
        (pred_comp hc (g := fun z : ((ℕ × A) × List (List AlgNumbers)) × List AlgNumbers => (xs z.1.1.2, z.2))
          (by fun_prop)) Computable.snd)
  refine (ComputableAlg.re_pred_exists (ComputableAlg.rePred_and hDecPred.to_re (ComputableAlg.rePred_comp hRePred
    (g := fun y : (ℕ × A) × List (List AlgNumbers) => (y.1.1, y.1.2, y.2)) (by fun_prop)))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨hp, hY⟩, hn⟩
    have hp' : Fact x.1.Prime := ⟨hp⟩
    by_contra hh
    refine hn ⟨hp', padicEmbedding x.1, fun imageList hy hP => ?_⟩
    obtain ⟨g, rfl⟩ := hY imageList hy
    refine hh ⟨hp', (padicEmbedding x.1).comp (g : AlgNumbers →+* AlgNumbers), ?_⟩
    simp only [getD_map_of_map_zero (map_zero g)] at hP
    exact hP
  · rintro ⟨hp, e, he⟩
    refine ⟨(finite_list_aut_orbit (xs x.2)).toFinset.toList, ⟨hp.out, fun imageList hy => by simpa using hy⟩, ?_⟩
    rintro ⟨_, e', hMem⟩
    obtain ⟨g, rfl⟩ := exists_complex_aut_of_embeddings e' e
    refine hMem ((xs x.2).map g) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨g, rfl⟩)) ?_
    simp only [getD_map_of_map_zero (map_zero g)]
    exact he

theorem exists_effective_form (h : PadicSentencesDecidable) (hc : ConjugacyDecidable) : ∃ e : PadicEmbeddings, PadicFormulasDecidable e := by
  classical
  obtain ⟨xs, hxs, x0, x1⟩ : ∃ xs : List ((ℕ × List AlgNumbers) × Bool) → List AlgNumbers, Computable xs ∧
      (∀ L, (xs L).idxOf 0 = 0) ∧ ∀ L, ∀ q ∈ L, ∀ i, q.1.2.getD i 0 ∈ xs L := by
    refine ⟨fun L => 0 :: L.flatMap fun q => q.1.2, by fun_prop, by simp, fun L q hq i => ?_⟩
    by_cases hi : i < q.1.2.length
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by simp [hi]⟩)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact List.mem_cons_self
  have hComputableF : Computable fun y : List ((ℕ × List AlgNumbers) × Bool) × (ℕ × List AlgNumbers) × Bool =>
      y.2.1.2.map fun z => (xs y.1).idxOf z :=
    map (by fun_prop) (computable_idxOf (hxs.comp (toPaired Computable.fst)) Computable.snd)
  have encode_nat3 := computable_pred_exists_embedding h hc ((((isDiophantineRel_formula_satisfiable h).comp (toPaired (toPaired Computable.snd)) hComputableF).iff
    (IsPadicDefinable.const (pred_eq (snd Computable.snd) (const true)))).forall_mem_list2 id') hxs
  obtain ⟨e, he⟩ := exists_decidable_selection_of_consistency (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => AlgNumbers →+* PadicAlgCl p)
    (fun p _ (q : ℕ × List AlgNumbers) e => ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = q.1 ∧ φ.realizePadic p fun i => e (q.2.getD i 0))
    (fun p _ => ⟨padicEmbedding p⟩)
    (encode_nat3.of_eq fun z => exists_congr fun _ => exists_congr fun e => forall₂_congr fun q hq => by
      have : ∀ i, (xs z.2).getD ((q.1.2.map fun w => (xs z.2).idxOf w).getD i 0) 0 =
          q.1.2.getD i 0 := fun i => by
        rw [getD_map_of_map_zero (f := fun w => (xs z.2).idxOf w) (x0 z.2),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (x1 _ q hq i)),
          List.getElem_idxOf]
      simp only [this])
    fun p _ x => by
      obtain ⟨e, he⟩ := exists_ringHom_eventually_eq (Ultrafilter.of (atTop : Filter ℕ)) (fun n => x n)
        (by simp) (by simp) (by simp)
      refine ⟨e, fun q => Frequently.filter_mono (Eventually.frequently ?_)
        (Ultrafilter.of_le atTop)⟩
      by_cases hq : ∃ φ : ValuedFieldFormula, φ.centeredMatrixOfCode = q.1
      · obtain ⟨φ, hφ⟩ := hq
        filter_upwards [eventually_formula_iff_of_pointwise_eq he φ fun i => q.2.getD i 0] with n hn
        refine exists_congr fun ψ => and_congr_right fun h1 => ?_
        rwa [ValuedFieldFormula.eq_of_encode_eq (h1.trans hφ.symm)]
      · exact Eventually.of_forall fun n => iff_of_false (fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩)
          fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩
  exact ⟨fun p hp => e p hp,
    pred_comp he (g := fun x : (ℕ × ℕ) × List AlgNumbers => (x.1.1, x.1.2, x.2)) (by fun_prop)⟩

end Computable2.PadicFormulaComputability

namespace Computable2

theorem exists_effective_form [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] (h : PadicSentencesDecidable) (hc : ConjugacyDecidable) :
    ∃ e : PadicEmbeddings, PadicFormulasDecidable e :=
  PadicFormulaComputability.exists_effective_form h hc

end Computable2
