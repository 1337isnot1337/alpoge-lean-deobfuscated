/- Reading edition
Defines spans of initial segments of a sequence, proves their monotonicity and dimension,
constructs nearly greedy bases, and bounds successive degree increments to assemble the
basis approximation step.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BasisNearDegreeBound

open Module ValuedFunctionFields
open scoped NNReal

theorem sum_pos_part_le_of_prefix (s : ℕ → ℝ) (n : ℕ) (k c : ℝ) (hc : 0 ≤ c)
    (hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + c)
    (hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k) :
    ∑ i ∈ Finset.range n, max 0 (s i) ≤ k + n * n * c := by
  classical
  by_cases h : ∃ j, j < n ∧ s j < 0
  · have hj : Nat.find h < n ∧ s (Nat.find h) < 0 := Nat.find_spec h
    set j := Nat.find h
    have hlt : ∀ i < j, 0 ≤ s i := fun i hi => by
      have := Nat.find_min h hi
      push Not at this
      exact this (hi.trans hj.1)
    have hSubadd : ∀ i, j ≤ i → i < n → s i ≤ s j + ((i - j : ℕ) : ℝ) * c := by
      intro i hji
      induction i, hji using Nat.le_induction with
      | base => intro _; simp
      | succ i hji ih =>
        intro hiLt10
        have h1 := hmono i hiLt10
        have h2 := ih (by omega)
        have h3 : ((i + 1 - j : ℕ) : ℝ) = ((i - j : ℕ) : ℝ) + 1 := by
          rw [show i + 1 - j = (i - j) + 1 by omega]; push_cast; ring
        rw [h3]; linarith
    rw [← Finset.sum_range_add_sum_Ico _ hj.1.le]
    have h1 : ∑ i ∈ Finset.range j, max 0 (s i) = ∑ i ∈ Finset.range j, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (hlt i (Finset.mem_range.1 hi))
    have h2 : ∑ i ∈ Finset.Ico j n, max 0 (s i) ≤ ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hji, hiLt10⟩ := Finset.mem_Ico.1 hi
      have hg := hSubadd i hji hiLt10
      have hb : ((i - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i - j ≤ n)
      have hb' := mul_le_mul_of_nonneg_right hb hc
      exact max_le (by positivity) (by linarith [hj.2])
    have h3 : ∑ _i ∈ Finset.Ico j n, (n * c : ℝ) ≤ n * (n * c) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 := hpre j hj.1.le
    rw [h1]
    nlinarith
  · push Not at h
    have h1 : ∑ i ∈ Finset.range n, max 0 (s i) = ∑ i ∈ Finset.range n, s i :=
      Finset.sum_congr rfl fun i hi => max_eq_right (h i (Finset.mem_range.1 hi))
    rw [h1]
    have h2 := hpre n le_rfl
    have h3 : 0 ≤ (n : ℝ) * n * c := by positivity
    linarith

theorem range_fin_eq_image_lt {V : Type} (e : ℕ → V) (i : ℕ) : Set.range (fun j : Fin i => e j) = e '' {j | j < i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j, j.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

variable (Ω) in
def prefixSpan (e : ℕ → V) (i : ℕ) : Submodule Ω V := Submodule.span Ω (e '' {j | j < i})

theorem prefixSpan_zero (e : ℕ → V) : prefixSpan Ω e 0 = ⊥ := by simp [prefixSpan]

theorem prefixSpan_succ (e : ℕ → V) (i : ℕ) : prefixSpan Ω e (i + 1) = prefixSpan Ω e i ⊔ Ω ∙ e i := by
  have : e '' {j | j < i + 1} = insert (e i) (e '' {j | j < i}) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact Or.inr ⟨j, h, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  rw [prefixSpan, prefixSpan, this, Submodule.span_insert, sup_comm]

theorem prefixSpan_mono (e : ℕ → V) {i j : ℕ} (h : i ≤ j) : prefixSpan Ω e i ≤ prefixSpan Ω e j :=
  Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

theorem prefixSpan_congr {e e' : ℕ → V} {i : ℕ} (h : ∀ j < i, e j = e' j) : prefixSpan Ω e i = prefixSpan Ω e' i := by
  simp only [prefixSpan]
  congr 1
  exact Set.image_congr fun j hj => h j hj

theorem prefixSpan_le {e : ℕ → V} {i : ℕ} {W : Submodule Ω V} (h : ∀ j < i, e j ∈ W) : prefixSpan Ω e i ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)

theorem finrank_prefixSpan {e : ℕ → V} {i : ℕ} (h : LinearIndependent Ω (fun j : Fin i => e j)) :
    finrank Ω (prefixSpan Ω e i) = i := by
  rw [prefixSpan, ← range_fin_eq_image_lt, finrank_span_eq_card h, Fintype.card_fin]

theorem linearIndependent_prefix {e : ℕ → V} {i m : ℕ} (h : LinearIndependent Ω (fun j : Fin m => e j)) (hi : i ≤ m) :
    LinearIndependent Ω (fun j : Fin i => e j) :=
  h.comp (Fin.castLE hi) (Fin.castLE_injective hi)

theorem exists_near_greedy_basis (W : Submodule Ω V) [FiniteDimensional Ω W] (d : Submodule Ω V → ℝ) (k δ : ℝ)
    (hk : ∀ U ≤ W, d U ≤ k) (hδ : 0 < δ) : ∀ m ≤ finrank Ω W, ∃ e : ℕ → V, (∀ i < m, e i ∈ W) ∧
      LinearIndependent Ω (fun i : Fin m => e i) ∧
      ∀ i < m, ∀ v ∈ W, v ∉ prefixSpan Ω e i → d (prefixSpan Ω e i ⊔ Ω ∙ v) ≤ d (prefixSpan Ω e (i + 1)) + δ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨0, by simp, linearIndependent_empty_type, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, hW, hli, hmax⟩ := ih (by omega)
    have hLeW : prefixSpan Ω e m ≤ W := prefixSpan_le hW
    have hlt : prefixSpan Ω e m < W := by
      refine lt_of_le_of_ne hLeW fun h => ?_
      have := finrank_prefixSpan hli
      rw [h] at this
      omega
    obtain ⟨v₀, hvMem4, hvNotMem2⟩ := SetLike.exists_of_lt hlt
    let S : Set ℝ := {x | ∃ v ∈ W, v ∉ prefixSpan Ω e m ∧ x = d (prefixSpan Ω e m ⊔ Ω ∙ v)}
    have hS : S.Nonempty := ⟨_, v₀, hvMem4, hvNotMem2, rfl⟩
    have hBdd : BddAbove S := ⟨k, by
      rintro _ ⟨v, hWitness, -, rfl⟩
      exact hk _ (sup_le hLeW ((Submodule.span_singleton_le_iff_mem _ _).2 hWitness))⟩
    obtain ⟨_, ⟨v, hvMem18, hvNotMem3, rfl⟩, hWitness⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ)
    have hUpdateEq : ∀ i < m, Function.update e m v i = e i := fun i hi =>
      Function.update_of_ne (Nat.ne_of_lt hi) _ _
    have hnew : Function.update e m v m = v := Function.update_self _ _ _
    have hpre : ∀ i ≤ m, prefixSpan Ω (Function.update e m v) i = prefixSpan Ω e i := fun i hi =>
      prefixSpan_congr fun j hj => hUpdateEq j (by omega)
    refine ⟨Function.update e m v, fun i hi => ?_, ?_, fun i hi u hu hnot => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hUpdateEq i hi]; exact hW i hi
      · rw [hnew]; exact hvMem18
    · have hUpdateFun : (fun i : Fin (m + 1) => Function.update e m v i) =
          Fin.snoc (fun i : Fin m => e i) v := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact hUpdateEq i i.2
      rw [hUpdateFun]
      refine linearIndependent_finSnoc.2 ⟨hli, ?_⟩
      rw [range_fin_eq_image_lt]
      exact hvNotMem3
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hpre i hi.le] at hnot ⊢
        rw [hpre (i + 1) hi]
        exact hmax i hi u hu hnot
      · rw [hpre i le_rfl] at hnot ⊢
        rw [prefixSpan_succ, hpre i le_rfl, hnew]
        have := le_csSup hBdd ⟨u, hu, hnot, rfl⟩
        linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BasisNearDegreeBound

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BasisNearDegreeBound

open Module ValuedFunctionFields
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem basis_vector_mem (U : Submodule Ω V) (j : Fin (finrank Ω U)) : base_proof U j ∈ U := by
  unfold base_proof
  split_ifs <;> simp

theorem degree_congr {ν ν' : NormalizedPlace L t → V → ℝ≥0} {U : Submodule Ω V}
    (h : ∀ b, ∀ x ∈ U, ν b x = ν' b x) : avgLogCovolume ν U = avgLogCovolume ν' U := by
  unfold avgLogCovolume determinantNorm
  congr 1
  funext b
  congr 2
  funext g
  exact Finset.prod_congr rfl fun i _ =>
    h b _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (basis_vector_mem U j))

theorem height_bot3 (hMean3 : MeanValueAxioms L t) (ν : NormalizedPlace L t → V → ℝ≥0) : avgLogCovolume ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V) (b : NormalizedPlace L t), r = 0 → determinantNorm Ω (ν b) e = 1 := by
    rintro r e b rfl
    simp [determinantNorm]
  calc avgLogCovolume ν (⊥ : Submodule Ω V) = mean2 (fun b : NormalizedPlace L t => size2 (b.1 1)) := by
        unfold avgLogCovolume
        congr 1
        funext b
        rw [h _ _ b (finrank_bot Ω V), map_one]
    _ = 0 := (hMean3.product 1 one_ne_zero).2

theorem quotient_norm_eq_of_ker_le {V' : Type} [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0) (f : V →ₗ[Ω] V')
    {W₁ W₂ : Submodule Ω V} (h12 : W₁ ≤ W₂) (hk : W₂ ⊓ LinearMap.ker f ≤ W₁) {y : V'}
    (hy : y ∈ W₁.map f) : quotientNorm2 ν f W₁ y = quotientNorm2 ν f W₂ y := by
  obtain ⟨w, hw, rfl⟩ := hy
  unfold quotientNorm2
  congr 1
  ext s
  constructor
  · rintro ⟨v, hWitness, hfv, rfl⟩
    exact ⟨v, h12 hWitness, hfv, rfl⟩
  · rintro ⟨v, hWitness, hfv, rfl⟩
    refine ⟨v, ?_, hfv, rfl⟩
    have : v - w ∈ W₂ ⊓ LinearMap.ker f :=
      Submodule.mem_inf.2 ⟨W₂.sub_mem hWitness (h12 hw), LinearMap.mem_ker.2 (by rw [map_sub, hfv, sub_self])⟩
    simpa using W₁.add_mem (hk this) hw

theorem height_increment_le_succ (la : NormMeanDegreeAxioms) (hb : FunctionFieldBase L t) {ν : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V}
    (hA : HasGaloisOrthonormalBasis ν W) {δ : ℝ} (hδ : 0 < δ) {e : ℕ → V} {i : ℕ} (hW : prefixSpan Ω e (i + 1 + 1) ≤ W)
    (hli : LinearIndependent Ω (fun j : Fin (i + 1 + 1) => e j))
    (hmax : ∀ v ∈ W, v ∉ prefixSpan Ω e i → avgLogCovolume ν (prefixSpan Ω e i ⊔ Ω ∙ v) ≤ avgLogCovolume ν (prefixSpan Ω e (i + 1)) + δ) :
    avgLogCovolume ν (prefixSpan Ω e (i + 1 + 1)) - avgLogCovolume ν (prefixSpan Ω e (i + 1)) ≤
      avgLogCovolume ν (prefixSpan Ω e (i + 1)) - avgLogCovolume ν (prefixSpan Ω e i) + 4 * δ := by
  set A := prefixSpan Ω e i
  set A₂ := prefixSpan Ω e (i + 1 + 1)
  have hAA2 : A ≤ A₂ := prefixSpan_mono e (by omega)
  have D := la.degree L Ω t hb V (V ⧸ A) V
  have D' := la.degree L Ω t hb (V ⧸ A) V V
  have hA₂ : HasGaloisOrthonormalBasis ν A₂ := D.sub ν W A₂ hA hW
  have hInfEq : A₂ ⊓ LinearMap.ker A.mkQ = A := by rw [Submodule.ker_mkQ]; exact inf_eq_right.2 hAA2
  obtain ⟨hq, hMapProp⟩ := D.shift_div_gen_eq ν A.mkQ A₂ hA₂
  rw [hInfEq] at hMapProp
  have : FiniteDimensional Ω A₂ := FiniteDimensional.span_of_finite Ω ((Set.finite_lt_nat _).image e)
  have hfin : finrank Ω (A₂.map A.mkQ) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (A.mkQ.domRestrict A₂)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hAA2).finrank_eq, finrank_prefixSpan hli,
      finrank_prefixSpan (linearIndependent_prefix hli (by omega))] at h
    omega
  have hMapNe : A₂.map A.mkQ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    omega
  obtain ⟨y, hy, hy0, hyProp⟩ := D'.small _ _ δ hq hMapNe hδ
  obtain ⟨v, hvA2, rfl⟩ := hy
  have hvNotMem3 : v ∉ A := fun h => hy0 (by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h)
  have hvMem18 : v ∈ W := hW hvA2
  have hSupLe : A ⊔ Ω ∙ v ≤ W := sup_le (hAA2.trans hW) ((Submodule.span_singleton_le_iff_mem _ _).2 hvMem18)
  have hSupLe3 : A ⊔ Ω ∙ v ≤ A₂ := sup_le hAA2 ((Submodule.span_singleton_le_iff_mem _ _).2 hvA2)
  have hB : HasGaloisOrthonormalBasis ν (A ⊔ Ω ∙ v) := D.sub ν W _ hA hSupLe
  obtain ⟨-, hSupProp⟩ := D.shift_div_gen_eq ν A.mkQ _ hB
  have hSupInf : (A ⊔ Ω ∙ v) ⊓ LinearMap.ker A.mkQ = A := by
    rw [Submodule.ker_mkQ]; exact inf_eq_right.2 le_sup_left
  rw [hSupInf] at hSupProp
  have hSupMap : (A ⊔ Ω ∙ v).map A.mkQ = Ω ∙ A.mkQ v := by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hcong : avgLogCovolume (fun b => quotientNorm2 (ν b) A.mkQ (A ⊔ Ω ∙ v)) ((A ⊔ Ω ∙ v).map A.mkQ) =
      avgLogCovolume (fun b => quotientNorm2 (ν b) A.mkQ A₂) ((A ⊔ Ω ∙ v).map A.mkQ) :=
    degree_congr fun b y hy => quotient_norm_eq_of_ker_le (ν b) A.mkQ hSupLe3 (by rw [hInfEq]; exact le_sup_left) hy
  rw [hSupMap] at hcong
  obtain ⟨-, hLine⟩ := D'.line _ _ (A.mkQ v) hq (Submodule.mem_map_of_mem hvA2) hy0
  rw [hSupMap] at hSupProp
  have h2 : ((finrank Ω (A₂.map A.mkQ) : ℕ) : ℝ) = 2 := by rw [hfin]; norm_num
  rw [h2, hMapProp] at hyProp
  have hm := hmax v hvMem18 hvNotMem3
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BasisNearDegreeBound

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields BasisNearDegreeBound
open scoped NNReal

theorem basis_approx_step_holds : BasisApproxStep := by
  intro inputs L Ω _ _ _ t hb V _ _ ν W k ε hA hk hε
  have la := inputs.degreeSub
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, he, -⟩ := hA
    rw [← he]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  set n := finrank Ω W
  set δ := ε / (4 * ((n : ℝ) * n + 1)) with hDeltaDef
  have hδ : 0 < δ := by positivity
  obtain ⟨e, heMem, hli, hmax⟩ := exists_near_greedy_basis W (avgLogCovolume ν) k δ hk hδ n le_rfl
  have hSpanLe8 : ∀ j ≤ n, prefixSpan Ω e j ≤ W := fun j hj => prefixSpan_le fun i hi => heMem i (by omega)
  refine ⟨n, fun i => e i, hli, ?_, ?_⟩
  · rw [range_fin_eq_image_lt]
    exact Submodule.eq_of_le_of_finrank_eq (hSpanLe8 n le_rfl) (finrank_prefixSpan hli)
  · have hImageEq : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j ≤ i} = e '' {j | j < (i : ℕ) + 1} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hj), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) + 1 := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.le_iff_val_le_val.2 (show j ≤ (i : ℕ) by omega), rfl⟩
    have hImage12 : ∀ i : Fin n, (fun j : Fin n => e j) '' {j | j < i} = e '' {j | j < (i : ℕ)} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, Fin.lt_def.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        have hj' : j < (i : ℕ) := hj
        have hi := i.2
        exact ⟨⟨j, by omega⟩, Fin.lt_def.2 (show j < (i : ℕ) by omega), rfl⟩
    have hFlagEq : ∀ i : Fin n, flagDegreeIncrement (Ω := Ω) ν (fun j : Fin n => e j) i =
        avgLogCovolume ν (prefixSpan Ω e ((i : ℕ) + 1)) - avgLogCovolume ν (prefixSpan Ω e i) := by
      intro i
      simp only [flagDegreeIncrement]
      rw [hImageEq, hImage12]
      rfl
    let s : ℕ → ℝ := fun i => avgLogCovolume ν (prefixSpan Ω e (i + 1)) - avgLogCovolume ν (prefixSpan Ω e i)
    have hsum : ∑ i, max 0 (flagDegreeIncrement (Ω := Ω) ν (fun j : Fin n => e j) i) =
        ∑ i ∈ Finset.range n, max 0 (s i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => max 0 (s i)) n]
      exact Finset.sum_congr rfl fun i _ => by rw [hFlagEq i]
    have hmono : ∀ i, i + 1 < n → s (i + 1) ≤ s i + 4 * δ := fun i hi =>
      height_increment_le_succ la hb hA hδ (hSpanLe8 _ (by omega)) (linearIndependent_prefix hli (by omega)) (hmax i (by omega))
    have hpre : ∀ j ≤ n, ∑ i ∈ Finset.range j, s i ≤ k := by
      intro j hj
      rw [Finset.sum_range_sub (fun i => avgLogCovolume ν (prefixSpan Ω e i)) j, prefixSpan_zero,
        height_bot3 (la.mean L Ω t hb) ν, sub_zero]
      exact hk _ (hSpanLe8 j hj)
    have hbound := sum_pos_part_le_of_prefix s n k (4 * δ) (by positivity) hmono hpre
    have h4 : 4 * δ * ((n : ℝ) * n + 1) = ε := by
      rw [hDeltaDef]
      field_simp
    have h5 : (n : ℝ) * n * (4 * δ) = ε - 4 * δ := by rw [← h4]; ring
    rw [hsum]
    linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
