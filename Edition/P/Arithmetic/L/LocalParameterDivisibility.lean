/- Reading edition
Studies Laurent expansions at a place, localizes subalgebras at unit denominators, and
shows elements of a two-generator algebra have order divisible by that of a chosen local
parameter, assembling a main structural consequence.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem expansion_coeff_eq_zero_of_lt (P : Place5 k F) (z f : F) {i : ℤ} (hi : i < P.order3 f) :
    (P.laurentExpansion z f).coeff i = 0 := by
  unfold Place5.laurentExpansion
  split_ifs with h
  · show P.laurentCoeff z i f = 0
    unfold Place5.laurentCoeff
    rw [ite_eq_left_iff.mpr fun h => absurd hi h]
  · simp

private theorem expansion_constCoeff_ne_zero_of_unit (hM : OrderMul) (P : Place5 k F) (z : F)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.laurentExpansion z f) {u : F} (hu : u ≠ 0)
    (h0 : P.order3 u = 0) : (φ u).coeff 0 ≠ 0 := by
  have hnn : ∀ v : F, P.order3 v = 0 → φ v ≠ 0 → 0 ≤ (φ v).order := by
    intro v hv hPairNe
    by_contra hlt
    push Not at hlt
    have := (HahnSeries.coeff_order_eq_zero.not).mpr hPairNe
    rw [hφ] at this hlt
    rw [expansion_coeff_eq_zero_of_lt P z v (by rw [hv]; exact hlt)] at this
    exact this rfl
  have hMulInv : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hA : φ u ≠ 0 := fun h => by rw [h, zero_mul] at hMulInv; exact zero_ne_one hMulInv
  have hB : φ u⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at hMulInv; exact zero_ne_one hMulInv
  intro hc
  have h1 : (φ u).order ≠ 0 := fun h => (HahnSeries.coeff_order_eq_zero.not).mpr hA (by rw [h]; exact hc)
  have h2 := hnn u h0 hA
  have h3 := hnn u⁻¹ (by rw [P.valuation_order_inv hM hu, h0, neg_zero]) hB
  have h4 := HahnSeries.order_mul hA hB
  rw [hMulInv, HahnSeries.order_one] at h4
  omega

private theorem exists_const_sub_order_pos2 (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hH : laurentEmbedding) (hP : existsUniformizer) (P : Place5 k F) {f : F} (hf : P.OrderAtLeast3 0 f) :
    ∃ c : k, P.OrderAtLeast3 1 (f - algebraMap k F c) := by
  obtain ⟨φ, hφ, -⟩ := hH k F P P.uniformizer5 (P.order_uniformizer hP)
  refine ⟨(φ f).coeff 0, ?_⟩
  by_cases hg0 : f - algebraMap k F ((φ f).coeff 0) = 0
  · exact Or.inl hg0
  have hpos : 0 ≤ P.order3 (f - algebraMap k F ((φ f).coeff 0)) :=
    (P.bounded_sub8 hM hA hf (P.ordGe_zero_algebraMap hC _)).resolve_left hg0
  refine Or.inr ?_
  by_contra hlt
  apply expansion_constCoeff_ne_zero_of_unit hM P P.uniformizer5 φ hφ hg0 (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply]
  simp

private theorem finite_places_of_not_integral (hDataZ : orderFiniteSupport) (a : F) :
    {P : Place5 k F | ¬ P.OrderAtLeast3 0 a}.Finite := by
  by_cases ha : a = 0
  · simp [Place5.OrderAtLeast3, ha]
  · refine (hDataZ k F a ha).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Place5.OrderAtLeast3, not_or, not_le] at hP ⊢
    omega

private def localizationAtPlace2 (hM : OrderMul) (P : Place5 k F) (B : Subalgebra k F) : Subalgebra k F where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.order3 h = 0 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', hDenNe15, ho', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', mul_ne_zero h0 hDenNe15,
      by rw [hM k F P h h' h0 hDenNe15, ho, ho', add_zero], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', hDenNe15, ho', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h',
      B.mul_mem hh hh', mul_ne_zero h0 hDenNe15, by rw [hM k F P h h' h0 hDenNe15, ho, ho', add_zero],
      by rw [div_add_div _ _ h0 hDenNe15]⟩
  algebraMap_mem' c := ⟨algebraMap k F c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero,
    P.order_one13 hM, by rw [div_one]⟩

private theorem mem_localizedSubalgebra_iff {hM : OrderMul} {P : Place5 k F} {B : Subalgebra k F} {f : F} :
    f ∈ localizationAtPlace2 hM P B ↔ ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.order3 h = 0 ∧ f = g / h := Iff.rfl

private def isConstPlusMultiple (L : Subalgebra k F) (s f : F) : Prop :=
  ∃ κ : k, ∃ f₁ ∈ L, f = algebraMap k F κ + s * f₁

omit [IsCurveFunctionField k F] in
private theorem isConstPlusMultiple.const (L : Subalgebra k F) (s : F) (κ : k) :
    isConstPlusMultiple L s (algebraMap k F κ) :=
  ⟨κ, 0, L.zero_mem, by rw [mul_zero, add_zero]⟩

omit [IsCurveFunctionField k F] in
private theorem isConstPlusMultiple.add {L : Subalgebra k F} {s f g : F} (hf : isConstPlusMultiple L s f)
    (hg : isConstPlusMultiple L s g) : isConstPlusMultiple L s (f + g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  exact ⟨κ + ι, f₁ + g₁, L.add_mem hf₁ hg₁, by rw [map_add]; ring⟩

omit [IsCurveFunctionField k F] in
private theorem isConstPlusMultiple.mul {L : Subalgebra k F} {s f g : F} (hs : s ∈ L) (hf : isConstPlusMultiple L s f)
    (hg : isConstPlusMultiple L s g) : isConstPlusMultiple L s (f * g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  refine ⟨κ * ι, algebraMap k F κ * g₁ + algebraMap k F ι * f₁ + s * f₁ * g₁, ?_,
    by rw [map_mul]; ring⟩
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem κ) hg₁)
    (L.mul_mem (L.algebraMap_mem ι) hf₁)) (L.mul_mem (L.mul_mem hs hf₁) hg₁)

private theorem order_dvd_of_mem_adjoin (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (P : Place5 k F) {x y s : F} {c b : k} (hx : P.OrderAtLeast3 0 x) (hy : P.OrderAtLeast3 0 y)
    (hsx : x = algebraMap k F c + s) (hs1 : P.OrderAtLeast3 1 s) (hs0 : s ≠ 0)
    (hyb : P.OrderAtLeast3 1 (y - algebraMap k F b)) (p : F[X])
    (hp : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ P.order3 h = 0 ∧ p.coeff n = g / h)
    (hpy : p.eval y = 0) (hDerivNe22 : (derivative p).eval y ≠ 0)
    (hd : P.order3 ((derivative p).eval y) = 0) {f : F} (hf : f ∈ Algebra.adjoin k ({x, y} : Set F))
    (hfNe20 : f ≠ 0) : P.order3 s ∣ P.order3 f := by
  set B := Algebra.adjoin k ({x, y} : Set F) with hB
  set L := localizationAtPlace2 hM P B with hL
  have hxB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hyMem : y ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hXB : Algebra.adjoin k ({x} : Set F) ≤ B :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hTailB : ∀ g ∈ B, P.OrderAtLeast3 0 g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy
    | algebraMap r => exact P.ordGe_zero_algebraMap hC r
    | add a b _ _ ha hb => exact hA k F P 0 a b ha hb
    | mul a b _ _ ha hb => simpa using P.bounded_mul67 hM ha hb
  have hTailL : ∀ g ∈ L, P.OrderAtLeast3 0 g := by
    intro g hg
    obtain ⟨g', hg', h, _, h0, ho, rfl⟩ := mem_localizedSubalgebra_iff.mp hg
    by_cases hg0 : g' = 0
    · exact Or.inl (by rw [hg0, zero_div])
    · exact Or.inr (by rw [P.order_div9 hM hg0 h0, ho, sub_zero]; exact (hTailB g' hg').resolve_left hg0)
  have hBSubL : ∀ g ∈ B, g ∈ L := fun g hg =>
    mem_localizedSubalgebra_iff.mpr ⟨g, hg, 1, B.one_mem, one_ne_zero, P.order_one13 hM, (div_one g).symm⟩
  have hinv : ∀ g ∈ L, g ≠ 0 → P.order3 g = 0 → g⁻¹ ∈ L := by
    intro g hg hg0 hgTail
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := mem_localizedSubalgebra_iff.mp hg
    have hgPrimeNeZero : g' ≠ 0 := by rintro rfl; simp at hg0
    refine mem_localizedSubalgebra_iff.mpr ⟨h, hh, g', hg', hgPrimeNeZero, ?_, by rw [inv_div]⟩
    rw [P.order_div9 hM hgPrimeNeZero h0, ho, sub_zero] at hgTail
    exact hgTail
  have hsL : s ∈ L := hBSubL s (by
    rw [show s = x - algebraMap k F c by rw [hsx]; ring]
    exact B.sub_mem hxB (B.algebraMap_mem c))
  have hClosure : ∀ g h, isConstPlusMultiple L s g → isConstPlusMultiple L s h → h ∈ L → h ≠ 0 → P.order3 h = 0 →
      isConstPlusMultiple L s (g / h) := by
    rintro _ _ ⟨γ, g₁, hg₁, rfl⟩ ⟨η, h₁, hh₁, rfl⟩ hgMem hhNeZero hhEvalZero
    have hη : η ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at hhNeZero hhEvalZero
      rcases P.bounded_mul67 hM hs1 (hTailL h₁ hh₁) with h | h
      · exact hhNeZero h
      · omega
    have hEtaNeZero : algebraMap k F η ≠ 0 := (_root_.map_ne_zero _).mpr hη
    refine ⟨γ / η, algebraMap k F η⁻¹ * (algebraMap k F η * g₁ - algebraMap k F γ * h₁) *
      (algebraMap k F η + s * h₁)⁻¹, ?_, ?_⟩
    · exact L.mul_mem (L.mul_mem (L.algebraMap_mem _) (L.sub_mem (L.mul_mem
        (L.algebraMap_mem _) hg₁) (L.mul_mem (L.algebraMap_mem _) hh₁))) (hinv _ hgMem hhNeZero hhEvalZero)
    · rw [map_div₀, map_inv₀]
      field_simp
      ring
  have hDivides : ∀ g, isConstPlusMultiple L s g → P.OrderAtLeast3 1 g → ∃ g₁ ∈ L, g = s * g₁ := by
    rintro _ ⟨κ, g₁, hg₁, rfl⟩ hg
    have h1 : P.OrderAtLeast3 1 (algebraMap k F κ) := by
      have := P.bounded_sub8 hM hA hg (by simpa using P.bounded_mul67 hM hs1 (hTailL g₁ hg₁))
      simpa using this
    rw [P.eq_zero_of_const_upperTail_one hC h1, map_zero, zero_add]
    exact ⟨g₁, hg₁, rfl⟩
  have hxA : isConstPlusMultiple L s x := ⟨c, 1, L.one_mem, by rw [hsx, mul_one]⟩
  have hX : ∀ g ∈ Algebra.adjoin k ({x} : Set F), isConstPlusMultiple L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hxA
    | algebraMap r => exact isConstPlusMultiple.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have hCoeffMem : ∀ n, p.coeff n ∈ L := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    exact mem_localizedSubalgebra_iff.mpr ⟨g, hXB hg, h, hXB hh, h0, ho, he⟩
  have hCoeffConst : ∀ n, isConstPlusMultiple L s (p.coeff n) := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    rw [he]
    exact hClosure g h (hX g hg) (hX h hh) (hBSubL h (hXB hh)) h0 ho
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L F) p).mpr fun n =>
      Set.mem_range.mpr ⟨⟨p.coeff n, hCoeffMem n⟩, rfl⟩)
  have hEvalMap : ∀ (r : L[X]) (a : L), algebraMap L F (r.eval a) =
      (r.map (algebraMap L F)).eval (algebraMap L F a) := fun r a => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  set yL : L := ⟨y, hBSubL y hyMem⟩
  set bL : L := algebraMap k L b
  set N := q /ₘ (X - C bL)
  have hDivDecomp : q = C (q.eval bL) + (X - C bL) * N := by
    have := Polynomial.modByMonic_add_div q (X - C bL)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have hEvalDecomp : q.eval yL = q.eval bL + (yL - bL) * N.eval yL := by
    conv_lhs => rw [hDivDecomp]
    simp
  have hDerivDecomp : (derivative q).eval yL = N.eval yL + (yL - bL) * (derivative N).eval yL := by
    conv_lhs => rw [hDivDecomp]
    simp [derivative_mul]
  have hYMap : algebraMap L F yL = y := rfl
  have hbF : algebraMap L F bL = algebraMap k F b := rfl
  have hEvalZero : algebraMap L F (q.eval yL) = 0 := by rw [hEvalMap, hq, hYMap, hpy]
  have hDerivMap : algebraMap L F ((derivative q).eval yL) = (derivative p).eval y := by
    rw [hEvalMap, ← Polynomial.derivative_map, hq, hYMap]
  set r := algebraMap L F (q.eval bL) with hr
  set n₀ := algebraMap L F (N.eval yL) with hn₀
  set n₁ := algebraMap L F ((derivative N).eval yL) with hn₁
  have hnZeroMem : n₀ ∈ L := (N.eval yL).2
  have hnOneMem : n₁ ∈ L := ((derivative N).eval yL).2
  have hZeroEq : 0 = r + (y - algebraMap k F b) * n₀ := by
    rw [← hEvalZero, hEvalDecomp, map_add, map_mul, map_sub, hYMap, hbF]
  have hDerivEq : (derivative p).eval y = n₀ + (y - algebraMap k F b) * n₁ := by
    rw [← hDerivMap, hDerivDecomp, map_add, map_mul, map_sub, hYMap, hbF]
  have hrConst : isConstPlusMultiple L s r := by
    have : r = p.eval (algebraMap k F b) := by rw [hr, hEvalMap, hq, hbF]
    rw [this, Polynomial.eval_eq_sum_range]
    refine Finset.sum_induction _ (isConstPlusMultiple L s) (fun a b ha hb => ha.add hb)
      (by simpa using isConstPlusMultiple.const L s 0) fun i _ => (hCoeffConst i).mul hsL ?_
    rw [← map_pow]
    exact isConstPlusMultiple.const L s _
  have hnZeroUnit : n₀ ≠ 0 ∧ P.order3 n₀ = 0 := by
    by_contra hcon
    have h1 : P.OrderAtLeast3 1 n₀ := by
      rcases hTailL n₀ hnZeroMem with h | h
      · exact Or.inl h
      · by_cases h0 : n₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by have := not_and.mp hcon h0; omega)
    have h2 : P.OrderAtLeast3 1 ((derivative p).eval y) := by
      rw [hDerivEq]
      exact hA k F P 1 _ _ h1 (by simpa using P.bounded_mul67 hM hyb (hTailL n₁ hnOneMem))
    rcases h2 with h | h
    · exact hDerivNe22 h
    · omega
  have hr1 : P.OrderAtLeast3 1 r := by
    have : r = -((y - algebraMap k F b) * n₀) := by linear_combination -hZeroEq
    rw [this]
    exact P.bounded_neg7 hM (by simpa using P.bounded_mul67 hM hyb (hTailL n₀ hnZeroMem))
  obtain ⟨w, hwMem, hw⟩ := hDivides r hrConst hr1
  have hyA : isConstPlusMultiple L s y := by
    refine ⟨b, -(w * n₀⁻¹), L.neg_mem (L.mul_mem hwMem (hinv n₀ hnZeroMem hnZeroUnit.1 hnZeroUnit.2)), ?_⟩
    have h1 : (y - algebraMap k F b) * n₀ = -(s * w) := by linear_combination -hZeroEq - hw
    calc y = algebraMap k F b + (y - algebraMap k F b) * n₀ * n₀⁻¹ := by
          rw [mul_inv_cancel_right₀ hnZeroUnit.1]; ring
      _ = _ := by rw [h1]; ring
  have hBA : ∀ g ∈ B, isConstPlusMultiple L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hxA
      · rw [Set.mem_singleton_iff.mp h]; exact hyA
    | algebraMap r => exact isConstPlusMultiple.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have hAllConst : ∀ g ∈ L, isConstPlusMultiple L s g := by
    intro g hg
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := mem_localizedSubalgebra_iff.mp hg
    exact hClosure g' h (hBA g' hg') (hBA h hh) (hBSubL h hh) h0 ho
  have hdvd : ∀ n : ℕ, ∀ g ∈ L, g ≠ 0 → P.order3 g = n → P.order3 s ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hgMem2 hg0 hgn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      obtain ⟨g₁, hg₁, rfl⟩ := hDivides g (hAllConst g hgMem2) (Or.inr (by omega))
      have hg1NeZero : g₁ ≠ 0 := right_ne_zero_of_mul hg0
      have hMg1 := hM k F P s g₁ hs0 hg1NeZero
      have hpos := (hTailL g₁ hg₁).resolve_left hg1NeZero
      have hs := hs1.resolve_left hs0
      have := ih (P.order3 g₁).toNat (by omega) g₁ hg₁ hg1NeZero (by omega)
      rw [Int.toNat_of_nonneg hpos] at this
      rw [← hgn, hMg1]
      exact dvd_add dvd_rfl this
  have hpos := (hTailB f hf).resolve_left hfNe20
  have := hdvd (P.order3 f).toNat f (hBSubL f hf) hfNe20 (by omega)
  rwa [Int.toNat_of_nonneg hpos] at this

theorem local_parameter_main : DifferentialSupportStep := by
  intro hDataZ hHom hPD2 hExtra _ hM hA hC hR hP k F _ _ _ _ Φ
  have hInst : IsCurveFunctionField k F := inferInstance
  have := hInst.charZero3
  set x := Φ.x with hxDef
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    have := Φ.hD
    rw [← hxDef, h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  set K := IntermediateField.adjoin k ({x} : Set F) with hK
  have : FiniteDimensional K F := (hHom k F x hnc).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hgen : ∀ f : F, ∃ r ∈ Algebra.adjoin k ({x, y} : Set F),
      ∃ t ∈ Algebra.adjoin k ({x, y} : Set F), f = r / t := by
    intro f
    rw [← IntermediateField.mem_adjoin_iff_div, ← IntermediateField.adjoin_simple_adjoin_simple,
      hy]
    simp
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  set p : F[X] := (minpoly K y).map (algebraMap K F) with hpDef
  have hpy : p.eval y = 0 := by
    rw [hpDef, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have hDerivNe22 : (derivative p).eval y ≠ 0 := by
    rw [hpDef, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
      (minpoly.aeval K y)
  have hAdjoin : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ p.coeff n = g / h := by
    intro n
    have hmem : p.coeff n ∈ K := by
      rw [hpDef, Polynomial.coeff_map]
      exact ((minpoly K y).coeff n).2
    obtain ⟨g, hg, h, hh, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    by_cases h0 : h = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero,
        by rw [he, h0, div_zero, zero_div]⟩
    · exact ⟨g, hg, h, hh, h0, he⟩
  choose numerator9 hgEq2 hN hhN hSupport45 hNe using hAdjoin
  have hfin : ({P : Place5 k F | ¬ P.OrderAtLeast3 0 x} ∪ {P | ¬ P.OrderAtLeast3 0 y} ∪
      {P | P.order3 ((derivative p).eval y) ≠ 0} ∪
      ⋃ n ∈ Finset.range (p.natDegree + 1), {P : Place5 k F | P.order3 (hN n) ≠ 0}).Finite :=
    (((finite_places_of_not_integral hDataZ x).union (finite_places_of_not_integral hDataZ y)).union
      (hDataZ k F _ hDerivNe22)).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => hDataZ k F (hN n) (hSupport45 n))
  refine hfin.subset fun P hsupp => ?_
  by_contra hBadCard
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    Finset.mem_range] at hBadCard
  obtain ⟨⟨⟨hxP, hxBound⟩, hdP⟩, hRest⟩ := hBadCard
  apply hsupp
  obtain ⟨c, hc⟩ := exists_const_sub_order_pos2 hM hA hC hExtra hP P hxP
  obtain ⟨b, hb⟩ := exists_const_sub_order_pos2 hM hA hC hExtra hP P hxBound
  have hs0 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hAdjoinSeq : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F),
      ∃ h ∈ Algebra.adjoin k ({x} : Set F), h ≠ 0 ∧ P.order3 h = 0 ∧ p.coeff n = g / h := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact ⟨numerator9 n, hgEq2 n, hN n, hhN n, hSupport45 n, hRest n hn, hNe n⟩
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, P.order_one13 hM, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  have hdvd : ∀ f ∈ Algebra.adjoin k ({x, y} : Set F), f ≠ 0 →
      P.order3 (x - algebraMap k F c) ∣ P.order3 f := fun f hf hfNe20 =>
    order_dvd_of_mem_adjoin hM hA hC P hxP hxBound (by ring) hc hs0 hb p hAdjoinSeq hpy hDerivNe22 hdP hf hfNe20
  have hz := P.order_uniformizer hP
  have hParam := P.uniformizer_ne_zero4 hP
  obtain ⟨r, hr, t, ht, hrNeTop⟩ := hgen P.uniformizer5
  have htNeZero : t ≠ 0 := by rintro rfl; rw [div_zero] at hrNeTop; exact hParam hrNeTop
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_div] at hrNeTop; exact hParam hrNeTop
  have he1 : P.order3 (x - algebraMap k F c) = 1 := by
    have hd : P.order3 (x - algebraMap k F c) ∣ 1 := by
      rw [← hz, hrNeTop, P.order_div9 hM hr0 htNeZero]
      exact dvd_sub (hdvd r hr hr0) (hdvd t ht htNeZero)
    have hpos : 0 ≤ P.order3 (x - algebraMap k F c) := by
      have := hc.resolve_left hs0
      omega
    exact Int.eq_one_of_dvd_one hpos hd
  have hDs : Φ.D (x - algebraMap k F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Φ.hD
  have hRestrictScalars : ∀ (E : Derivation k F F) (c : k), (E.restrictScalars ℤ) (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun E c => by simp
  have hpres : ∀ f ∈ P.R, Φ.D f ∈ P.R := fun f hf =>
    ((hPD2 k F P _ (Φ.D.restrictScalars ℤ) 0 he1 (hRestrictScalars Φ.D)).1.mpr
      (by simp [hDs])) f hf
  have hParamMem : P.uniformizer5 ∈ P.R := (hR k F P _).mpr (Or.inr (by rw [hz]; norm_num))
  have hxR : x ∈ P.R := (hR k F P _).mpr hxP
  have hDz : P.OrderAtLeast3 0 (Φ.D P.uniformizer5) := (hR k F P _).mp (hpres _ hParamMem)
  show -(P.order3 (Φ.D P.uniformizer5)) = 0
  by_cases hD0 : Φ.D P.uniformizer5 = 0
  · rw [hD0, P.valuation_order_zero, neg_zero]
  set E := (Φ.D P.uniformizer5)⁻¹ • Φ.D with hE
  have hEParam : E P.uniformizer5 = 1 := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD0]
  have hEx : E x = (Φ.D P.uniformizer5)⁻¹ := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, hxDef, Φ.hD, mul_one]
  have hPreservesRing : ∀ f ∈ P.R, E f ∈ P.R := fun f hf =>
    ((hPD2 k F P _ (E.restrictScalars ℤ) 0 hz (hRestrictScalars E)).1.mpr
      (by simp [hEParam])) f hf
  have hinv : P.OrderAtLeast3 0 (Φ.D P.uniformizer5)⁻¹ := by
    rw [← hEx]
    exact (hR k F P _).mp (hPreservesRing x hxR)
  have h1 := hDz.resolve_left hD0
  have h2 := hinv.resolve_left (inv_ne_zero hD0)
  rw [P.valuation_order_inv hM hD0] at h2
  omega

end ArithmeticCore.ValuedFunctionFields
