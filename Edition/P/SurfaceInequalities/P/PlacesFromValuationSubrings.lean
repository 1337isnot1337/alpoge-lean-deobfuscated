/- Reading edition
Adjoins finite sets to a rational function field, shows places with the same integers
coincide, and produces a place matching any valuation subring over the base.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace place_correspondence_holds

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def level2 (h : FunctionFieldBase L t) (s : Finset Ω) : FiniteIntermediateField L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ (s : Set Ω), by
    have := h.alg
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩

theorem mem_adjoinField (h : FunctionFieldBase L t) {s : Finset Ω} {x : Ω} (hx : x ∈ s) : x ∈ (level2 h s).1 :=
  IntermediateField.subset_adjoin _ _ hx

theorem field_of_finset_le_of_mem (h : FunctionFieldBase L t) {s : Finset Ω} {N : FiniteIntermediateField L t} (hs : ∀ x ∈ s, x ∈ N.1) :
    (level2 h s).1 ≤ N.1 :=
  IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx

theorem mem_place_ring_iff_valuation_le_one (k : GaloisBasis) (h : FunctionFieldBase L t) (N : FiniteIntermediateField L t) (π : NormalizedPlace L t → Place5 L N.1)
    (hFactor44 : ∀ b (a : N.1), size2 (b.1 a) = (π b).order3 a * b.positiveOrderInf N) [IsCurveFunctionField L N.1] (b : NormalizedPlace L t)
    (x : N.1) : x ∈ (π b).R ↔ b.1 x ≤ 1 := by
  rw [k.saturated_of_lift_base.hMemIff L N.1 (π b) x]
  unfold Place5.OrderAtLeast3
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hb : 0 < b.1 (x : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hx'
  have hu := ((k.hMoment3 h).exists_local_uniformizer_pow_factorization N b).1
  have hl := hFactor44 b x
  unfold size2 at hl
  simp only [hx, false_or]
  have hb' : (0 : ℝ) < (b.1 (x : Ω) : ℝ) := by exact_mod_cast hb
  constructor
  · intro ho
    have h1 : (0 : ℝ) ≤ ((π b).order3 x : ℝ) * b.positiveOrderInf N :=
      mul_nonneg (by exact_mod_cast ho) hu.le
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := by linarith
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := (Real.log_nonpos_iff hb'.le).mp h2
    exact_mod_cast h3
  · intro hle
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := (Real.log_nonpos_iff hb'.le).mpr h3
    have h1 : (0 : ℝ) ≤ ((π b).order3 x : ℝ) * b.positiveOrderInf N := by linarith
    have h4 : (0 : ℝ) ≤ ((π b).order3 x : ℝ) := nonneg_of_mul_nonneg_left h1 hu
    exact_mod_cast h4

theorem eq_of_valuation_subring_eq {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : Place5 k F)
    (hPQ : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases hPQ
  rfl

theorem equiv_of_same_integers (k : GaloisBasis) (h : FunctionFieldBase L t) (N : FiniteIntermediateField L t) (b b' : NormalizedPlace L t)
    (hEquiv8 : ∀ x ∈ N.1, b.1 x ≤ 1 ↔ b'.1 x ≤ 1) : NormalizedPlace.MutuallyComparable N b b' := by
  obtain ⟨hc, π, -, hiff, hFactor44, -⟩ := (k.hMoment3 h).slot_optional_label_card_le N
  have := hc
  rw [← hiff]
  apply eq_of_valuation_subring_eq
  ext x
  rw [mem_place_ring_iff_valuation_le_one k h N π hFactor44, mem_place_ring_iff_valuation_le_one k h N π hFactor44]
  exact hEquiv8 x x.2

theorem nonempty_scaled_point (k : GaloisBasis) (h : FunctionFieldBase L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (N : FiniteIntermediateField L t) (a : Ω) (ha : a ∈ N.1)
    (haNotMem : algebraMap Ω K a ∉ V) : ∃ b : NormalizedPlace L t, ∀ x ∈ N.1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  obtain ⟨hc, π, hsurj, -, hFactor44, -⟩ := (k.hMoment3 h).slot_optional_label_card_le N
  have := hc
  let R : ValuationSubring N.1 := V.comap ((algebraMap Ω K).comp (algebraMap N.1 Ω))
  have hR : ∀ x : N.1, x ∈ R ↔ algebraMap Ω K x ∈ V := fun x => Iff.rfl
  let P : Place5 L N.1 :=
    { R := R
      algebraMapMem := fun c => by
        rw [hR]
        exact hV c
      ne_top := fun htop => haNotMem (by
        have : (⟨a, ha⟩ : N.1) ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        exact (hR _).mp this) }
  obtain ⟨b, hb⟩ := hsurj P
  refine ⟨b, fun x hx => ?_⟩
  have := mem_place_ring_iff_valuation_le_one k h N π hFactor44 b ⟨x, hx⟩
  rw [hb] at this
  exact this.symm.trans (hR ⟨x, hx⟩)

end place_correspondence_holds

namespace place_correspondence_holds

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem exists_place_of_not_mem (k : GaloisBasis) (h : FunctionFieldBase L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (a : Ω) (haNotMem : algebraMap Ω K a ∉ V) :
    ∃ b : NormalizedPlace L t, ∀ x, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  have hD : ∀ s : Finset Ω, ∃ b : NormalizedPlace L t,
      ∀ x ∈ (level2 h (insert a s)).1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := fun s =>
    nonempty_scaled_point k h V hV _ a (mem_adjoinField h (Finset.mem_insert_self a s)) haNotMem
  choose B hB using hD
  let f : Ω → ℝ≥0 := fun x => (B {x}).1 x
  have hf : ∀ s x, x ∈ (level2 h (insert a s)).1 → f x = (B s).1 x := by
    intro s x hx
    have hle : (level2 h (insert a {x})).1 ≤ (level2 h (insert a s)).1 := by
      apply field_of_finset_le_of_mem
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact mem_adjoinField h (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hy]
        exact hx
    have hs := equiv_of_same_integers k h (level2 h (insert a {x})) (B {x}) (B s) fun y hy =>
      (hB {x} y hy).trans (hB s y (hle hy)).symm
    exact hs x (mem_adjoinField h (by simp))
  have hMemInsert : ∀ s x, x ∈ s → x ∈ (level2 h (insert a s)).1 := fun s x hx =>
    mem_adjoinField h (Finset.mem_insert_of_mem hx)
  let v : Valuation Ω ℝ≥0 :=
    { toFun := f
      map_zero' := by
        show (B {0}).1 0 = 0
        exact map_zero _
      map_one' := by
        show (B {1}).1 1 = 1
        exact map_one _
      map_mul' := fun x y => by
        have hx := hMemInsert {x, y} x (by simp)
        have hy := hMemInsert {x, y} y (by simp)
        show f (x * y) = f x * f y
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x * y) (mul_mem hx hy), map_mul]
      map_add_le_max' := fun x y => by
        have hx := hMemInsert {x, y} x (by simp)
        have hy := hMemInsert {x, y} y (by simp)
        show f (x + y) ≤ max (f x) (f y)
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x + y) (add_mem hx hy)]
        exact Valuation.map_add _ _ _ }
  have hvEq : ∀ x, v x = f x := fun _ => rfl
  have hcst : ∀ (N : FiniteIntermediateField L t) (c : L), algebraMap L Ω c ∈ N.1 := fun N c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩
  have ht : ∀ N : FiniteIntermediateField L t, t ∈ N.1 := fun N =>
    N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hValConst : (∀ c : L, c ≠ 0 → v (algebraMap L Ω c) = 1) ∧
      (size2 (v t) = -1 ∨ ∃ c : L, size2 (v (t - algebraMap L Ω c)) = 1) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [hvEq, hf ∅ _ (hcst _ c)]
      exact (B ∅).2.1 c hc
    · have h2 := (B ∅).2.2
      rw [hvEq, hf ∅ t (ht _)]
      simp only [hvEq]
      rcases h2 with h2 | ⟨c, hc⟩
      · exact Or.inl h2
      · refine Or.inr ⟨c, ?_⟩
        rw [hf ∅ _ (sub_mem (ht _) (hcst _ c))]
        exact hc
  refine ⟨⟨v, hValConst⟩, fun x => ?_⟩
  show f x ≤ 1 ↔ _
  exact hB {x} x (hMemInsert {x} x (by simp))

end place_correspondence_holds

theorem place_correspondence_holds : ValuationClassReduction := by
  intro k L Ω _ _ _ t h K _ _ V
  refine ⟨⟨fun hV => ?_, fun ⟨b, hb⟩ c => ?_⟩, fun b hb => ?_⟩
  · by_cases hAllMem4 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · obtain ⟨b⟩ := k.nonempty_scaled_point h
      exact ⟨b, fun a _ => hAllMem4 a⟩
    · push Not at hAllMem4
      obtain ⟨a, haNotMem⟩ := hAllMem4
      obtain ⟨b, hb⟩ := place_correspondence_holds.exists_place_of_not_mem k h V hV a haNotMem
      exact ⟨b, fun x hx => (hb x).mp hx⟩
  · show algebraMap Ω K (algebraMap L Ω c) ∈ V
    apply hb
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  · by_cases hAllMem4 : ∀ a : Ω, algebraMap Ω K a ∈ V
    · exact Or.inl hAllMem4
    refine Or.inr fun c => ⟨fun hc => ?_, hb c⟩
    by_contra hbc
    push Not at hbc
    apply hAllMem4
    intro d
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hbc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.1 d) hbc
    have hpos : 0 < b.1 c ^ n := pow_pos (lt_trans zero_lt_one hbc) n
    have hq : b.1 (d / c ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ hpos).mpr hn.le
    have hd : d = c ^ n * (d / c ^ n) := by
      field_simp
    rw [hd, map_mul, map_pow]
    exact V.mul_mem _ _ (V.pow_mem hc n) (hb _ hq)

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
