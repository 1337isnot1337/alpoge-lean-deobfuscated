/- Reading edition
Uses an effective enumeration of integer polynomials and compatible root listings to
construct a coding of algebraic numbers with computable addition and multiplication under
a decision hypothesis.
-/

import P.AdditionalResults.C.ComputableSelectionAndRingCoding
import P.AdditionalResults.C.ComputabilityOfPadicFormulaTruth

namespace Computable2.PadicFormulaComputability

open tailComplementSum Filter Polynomial

theorem exists_computable_poly_enumeration : ∃ (g : ℕ → ℤ[X]) (d : ℕ → ℕ), Function.Surjective g ∧ Computable d ∧
    (Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) ∧ ∀ n, (g n).natDegree ≤ d n := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ → List ℤ, Computable f ∧ ∀ q, f (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  have hc : ∀ (l : List ℤ) i,
      (∑ i ∈ Finset.range l.length, monomial i (l.getD i 0)).coeff i = l.getD i 0 := by
    intro l i
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
  refine ⟨fun n => ∑ i ∈ Finset.range (f n).length, monomial i ((f n).getD i 0),
    fun n => (f n).length, fun P => ⟨Encodable.encode ((List.range (P.natDegree + 1)).map P.coeff), ?_⟩,
    by fun_prop, by simp only [hc]; fun_prop, fun n => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_⟩
  · ext i
    rw [hc, hf']
    by_cases h : i < P.natDegree + 1
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hc, List.getD_eq_default _ _ hi.le]

section
variable {Ω : Type} [Field Ω] (g : ℕ → ℤ[X]) (d : ℕ → ℕ)

def rootsWithZero (n : ℕ) : Set Ω := {z | z = 0 ∨ g n ≠ 0 ∧ ((g n).map (Int.castRingHom Ω)).IsRoot z}

def EnumeratesRoots (n : ℕ) (v : ℕ → Ω) : Prop := ∀ z, (∃ i < d n + 1, z = v (Nat.pair n i)) ↔ z ∈ rootsWithZero g n

def clampIndex (k : ℕ) : ℕ := Nat.pair k.unpair.1 (min k.unpair.2 (d k.unpair.1))

def IsMulAddRelation (q : Fin 4 → ℕ) (v : ℕ → Ω) : Prop :=
  v (clampIndex d (q 0)) * v (clampIndex d (q 1)) + v (clampIndex d (q 2)) = v (clampIndex d (q 3))

variable {g d}

theorem EnumeratesRoots.congr {n : ℕ} {v w : ℕ → Ω} (h : EnumeratesRoots g d n v)
    (e : ∀ i < d n + 1, v (Nat.pair n i) = w (Nat.pair n i)) : EnumeratesRoots g d n w := fun z =>
  (exists_congr fun i => and_congr_right fun hi => by rw [e i hi]).trans (h z)

theorem EnumeratesRoots.mem_hom_iff_intertwines {k : ℕ} {v : ℕ → Ω} (h : EnumeratesRoots g d k.unpair.1 v) :
    v (clampIndex d k) ∈ rootsWithZero g k.unpair.1 := (h _).1 ⟨_, by omega, rfl⟩

theorem clamp_pair_eq_of_lt_succ {n i : ℕ} (h : i < d n + 1) : clampIndex d (Nat.pair n i) = Nat.pair n i := by
  rw [clampIndex, Nat.unpair_pair, min_eq_left (Nat.le_of_lt_succ h)]

variable [CharZero Ω]

theorem exists_root_enumeration (hd : ∀ n, (g n).natDegree ≤ d n) : ∃ v : ℕ → Ω, ∀ n, EnumeratesRoots g d n v := by
  refine ⟨fun k => ((g k.unpair.1).map (Int.castRingHom Ω)).roots.toList.getD k.unpair.2 0,
    fun n z => ?_⟩
  have h1 : ((g n).map (Int.castRingHom Ω)).roots.toList.length ≤ d n := by
    rw [Multiset.length_toList]
    exact (card_roots' _).trans (natDegree_map_le.trans (hd n))
  have h2 : z ∈ rootsWithZero g n ↔ z = 0 ∨ z ∈ ((g n).map (Int.castRingHom Ω)).roots.toList := by
    rw [Multiset.mem_toList, mem_roots',
      Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int]
    rfl
  simp only [Nat.unpair_pair, h2]
  generalize ((g n).map (Int.castRingHom Ω)).roots.toList = l at h1
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases h : i < l.length
    · right; simp [h]
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.1 h))
  · rintro (rfl | h)
    · exact ⟨d n, by omega, (List.getD_eq_default _ _ h1).symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, by omega, by simp [hi]⟩

omit [CharZero Ω] in
theorem exists_root_listing_frequent_agreement (x : ℕ → {v : ℕ → Ω // ∀ n, EnumeratesRoots g d n v}) :
    ∃ y : {v : ℕ → Ω // ∀ n, EnumeratesRoots g d n v}, ∀ q, ∃ᶠ n in atTop, (IsMulAddRelation d q (x n).1 ↔ IsMulAddRelation d q y.1) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : ∀ k, ∃ c, ∀ᶠ m in U, (x m).1 (clampIndex d k) = c := by
    intro k
    have hf : (rootsWithZero g k.unpair.1 : Set Ω).Finite :=
      (Set.finite_range fun i : Fin (d k.unpair.1 + 1) => (x 0).1 (Nat.pair k.unpair.1 i)).subset
        fun z hz => by
          obtain ⟨i, hi, rfl⟩ := ((x 0).2 _ z).2 hz
          exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun c m => (x m).1 (clampIndex d k) = c) hf).1
      (Eventually.of_forall fun m => ⟨_, ((x m).2 _).mem_hom_iff_intertwines, rfl⟩)
    exact ⟨c, hc⟩
  choose y hy using this
  have hy' : ∀ k, ∀ᶠ m in U, (x m).1 (clampIndex d k) = y (clampIndex d k) := fun k => by
    have := hy (clampIndex d k)
    rwa [show clampIndex d (clampIndex d k) = clampIndex d k from clamp_pair_eq_of_lt_succ (by omega)] at this
  refine ⟨⟨y, fun n => ?_⟩, fun q => Frequently.filter_mono (Eventually.frequently ?_)
    (Ultrafilter.of_le atTop)⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun i : Fin (d n + 1) => hy (Nat.pair n i)).exists
    exact ((x m).2 n).congr fun i hi => by rw [← hm ⟨i, hi⟩, clamp_pair_eq_of_lt_succ hi]
  · filter_upwards [eventually_all.2 fun j => hy' (q j)] with m hm
    simp only [IsMulAddRelation, hm]

end

theorem definable_root_listing {g : ℕ → ℤ[X]} {d : ℕ → ℕ} (h1 : Computable d)
    (h2 : Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) (hd : ∀ n, (g n).natDegree ≤ d n) :
    IsPadicDefinable fun n _ _ v => EnumeratesRoots g d n v := by
  have a0 : ComputablePred fun n => g n ≠ 0 :=
    (pred_forall_mem_list (r := fun n i => (g n).coeff i = 0) (pred_eq h2 (const 0))
      (l := fun n => List.range (d n + 1)) (by fun_prop)).not.of_eq fun n => not_congr
      ⟨fun h => Polynomial.ext fun i => by
        by_cases hi : i < d n + 1
        · exact h i (List.mem_range.2 hi)
        · exact coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), fun h => by simp [h]⟩
  have a1 := ((IsPadicTermComputable.coord3 (A := ℕ × ℕ) (const 0)).eq (IsPadicTermComputable.coord3 (i := fun x => 1 + Nat.pair x.1 x.2)
    (by fun_prop))).exists_lt2 (n := fun n => d n + 1) (by fun_prop)
  have a2 := (IsPadicTermComputable.range_sum ((IsPadicTermComputable.int h2).mul ((IsPadicTermComputable.coord3 (const 0)).pow Computable.snd))
    (n := fun n => d n + 1) (by fun_prop)).eq IsPadicTermComputable.zero28
  refine ((a1.iff (((IsPadicTermComputable.coord3 (const 0)).eq IsPadicTermComputable.zero28).disjunction ((IsPadicDefinable.const a0).conj2 a2))).forall_list
    (const 1)).of_iff fun n p _ v => ?_
  have e : ∀ z : PadicAlgCl p, ((g n).map (Int.castRingHom _)).IsRoot z ↔
      ∑ i ∈ Finset.range (d n + 1), ((g n).coeff i : PadicAlgCl p) * z ^ i = 0 := fun z => by
    rw [IsRoot, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hd n))]
    rfl
  simp only [EnumeratesRoots, rootsWithZero, Set.mem_ofPred_eq, e]
  constructor
  · intro h z
    have := h [z] rfl
    simp only [prepend_length_add (w := [z]) (n := 1) rfl] at this
    exact this
  · intro h w hw
    simpa only [prepend_length_add hw] using h (extendSeqByList w v 0)

theorem exists_computable_algebraic_numbers (h : PadicSentencesDecidable) : ∃ _ : Primcodable AlgNumbers, ComputableArith := by
  classical
  obtain ⟨g, d, hg, h1, h2, hd⟩ := exists_computable_poly_enumeration
  have hix : Computable (clampIndex d) := by unfold clampIndex; fun_prop
  have hWitness : ∀ j, IsPadicTermComputable fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v (clampIndex d (x.2.1 j)) := fun j => IsPadicTermComputable.coord3 (by fun_prop)
  have hb : ∀ j, IsPadicDefinable fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      EnumeratesRoots g d (x.2.1 j).unpair.1 v := fun j => (definable_root_listing h1 h2 hd).index (by fun_prop)
  have h3 := computablePred_prime_exists_of_diophantine h (((IsPadicDefinable.forall_finite3 hb).conj2 (((((hWitness 0).mul (hWitness 1)).add (hWitness 2)).eq (hWitness 3)).iff
    (IsPadicDefinable.const (pred_eq (snd Computable.snd) (const true))))).forall_mem_list2 id')
  obtain ⟨x, hx⟩ := exists_decidable_selection_of_consistency (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => {v : ℕ → PadicAlgCl p // ∀ n, EnumeratesRoots g d n v}) (fun p _ q v => IsMulAddRelation d q v.1)
    (fun p _ => nonempty_subtype.2 (exists_root_enumeration hd))
    (h3.of_eq fun z => exists_congr fun hp => ⟨fun ⟨v, hWitness⟩ => by
      obtain ⟨u, hu⟩ := exists_root_enumeration (Ω := PadicAlgCl z.1) hd
      refine ⟨⟨fun k => if EnumeratesRoots g d k.unpair.1 v then v k else u k, fun n => ?_⟩, fun q hq => ?_⟩
      · by_cases hn : EnumeratesRoots g d n v
        · exact hn.congr fun i _ => by simp [hn]
        · exact (hu n).congr fun i _ => by simp [hn]
      · have hJ : ∀ j, EnumeratesRoots g d (clampIndex d (q.1 j)).unpair.1 v := fun j => by
          rw [clampIndex, Nat.unpair_pair]; exact (hWitness q hq).1 j
        simp only [IsMulAddRelation, hJ, if_true]
        exact (hWitness q hq).2,
      fun ⟨v, hWitness⟩ => ⟨v.1, fun q hq => ⟨fun j => v.2 _, hWitness q hq⟩⟩⟩)
    fun p _ => exists_root_listing_frequent_agreement
  obtain ⟨v, hWitness, h4⟩ : ∃ v : ℕ → PadicAlgCl 2, (∀ n, EnumeratesRoots g d n v) ∧
      ComputablePred fun q => IsMulAddRelation d q v :=
    ⟨_, (x 2 inferInstance).2, (pred_comp hx (g := fun q => (2, q)) (by fun_prop)).of_eq fun q =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩⟩
  have hm : ∀ P : ℤ[X], P.map (Int.castRingHom (PadicAlgCl 2)) =
      (P.map (Int.castRingHom AlgNumbers)).map (padicEmbedding 2) := fun P => by
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have : ∀ k, ∃ z, padicEmbedding 2 z = v (clampIndex d k) := by
    intro k
    rcases (hWitness k.unpair.1).mem_hom_iff_intertwines with h5 | ⟨h5, hRoot27⟩
    · exact ⟨0, by rw [h5, map_zero]⟩
    · rw [hm] at hRoot27
      exact (IsAlgClosed.splits _).mem_range_of_isRoot
        ((Polynomial.map_ne_zero_iff (Int.castRingHom AlgNumbers).injective_int).2 h5) hRoot27
  choose ν hν using this
  refine exists_computable_ring_of_mul_add (ν := ν) (fun z => ?_) (h4.of_eq fun q => ?_)
  · obtain ⟨P, hPNe, hP⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    obtain ⟨n, rfl⟩ := hg P
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ AlgNumbers) (Int.castRingHom AlgNumbers), ← eval_map] at hP
    obtain ⟨i, hi, h5⟩ := (hWitness n (padicEmbedding 2 z)).2 (Or.inr ⟨hPNe, by rw [hm]; exact IsRoot.map hP⟩)
    exact ⟨Nat.pair n i, (padicEmbedding 2).injective (by rw [hν, clamp_pair_eq_of_lt_succ hi, h5])⟩
  · simp only [IsMulAddRelation, ← hν, ← map_mul, ← map_add, (padicEmbedding 2).injective.eq_iff]

end Computable2.PadicFormulaComputability

namespace Computable2

theorem exists_computable_algebraic_numbers (h : PadicSentencesDecidable) : ∃ _ : Primcodable AlgNumbers, tailComplementSum.ComputableArith :=
  PadicFormulaComputability.exists_computable_algebraic_numbers h

end Computable2
