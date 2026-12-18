/- Reading edition
Encodes polynomial and fractional linear constraints as a sum of squared norms, bounds its
filtration degree and derives the stated cube size condition from counting hypotheses.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

namespace ModularConstraintEncoding

open MvPolynomial PfaffianCounting Filter Topology

noncomputable section

variable {ι : Type}

structure IsMultiplicativeFiltration (V : ℕ → Submodule ℝ (hasGraphSizeBound ι)) : Prop where
  one : ∀ d, (1 : hasGraphSizeBound ι) ∈ V d
  mono : ∀ {d e : ℕ}, d ≤ e → V d ≤ V e
  mul : ∀ {d e : ℕ} {f g : hasGraphSizeBound ι}, f ∈ V d → g ∈ V e → f * g ∈ V (d + e)

variable {V : ℕ → Submodule ℝ (hasGraphSizeBound ι)}

theorem IsMultiplicativeFiltration.const (hV : IsMultiplicativeFiltration V) (d : ℕ) (c : ℝ) : (fun _ : ι → ℝ => c) ∈ V d := by
  convert (V d).smul_mem c (hV.one d) using 1
  funext x; simp

def IsCurveDerivation (V : ℕ → Submodule ℝ (hasGraphSizeBound ι)) (d : ℕ) (F : (ι → ℝ) → ℂ) : Prop :=
  (fun x => (F x).re) ∈ V d ∧ (fun x => (F x).im) ∈ V d

theorem IsCurveDerivation.const (hV : IsMultiplicativeFiltration V) (d : ℕ) (c : ℂ) : IsCurveDerivation V d (fun _ => c) := ⟨hV.const d c.re, hV.const d c.im⟩

theorem IsCurveDerivation.mono (hV : IsMultiplicativeFiltration V) {d e : ℕ} (h : d ≤ e) {F : (ι → ℝ) → ℂ} (hF : IsCurveDerivation V d F) : IsCurveDerivation V e F :=
  ⟨hV.mono h hF.1, hV.mono h hF.2⟩

theorem IsCurveDerivation.of_real (hV : IsMultiplicativeFiltration V) {d : ℕ} {f : hasGraphSizeBound ι} (hf : f ∈ V d) : IsCurveDerivation V d (fun x => (f x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · exact hf
  · exact hV.const d 0

theorem IsCurveDerivation.add {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : IsCurveDerivation V d F) (hG : IsCurveDerivation V d G) :
    IsCurveDerivation V d (fun x => F x + G x) :=
  ⟨by convert (V d).add_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).add_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem IsCurveDerivation.sub2 {d : ℕ} {F G : (ι → ℝ) → ℂ} (hF : IsCurveDerivation V d F) (hG : IsCurveDerivation V d G) :
    IsCurveDerivation V d (fun x => F x - G x) :=
  ⟨by convert (V d).sub_mem hF.1 hG.1 using 1 <;> funext x <;> simp,
   by convert (V d).sub_mem hF.2 hG.2 using 1 <;> funext x <;> simp⟩

theorem IsCurveDerivation.mul (hV : IsMultiplicativeFiltration V) {d e : ℕ} {F G : (ι → ℝ) → ℂ} (hF : IsCurveDerivation V d F) (hG : IsCurveDerivation V e G) :
    IsCurveDerivation V (d + e) (fun x => F x * G x) :=
  ⟨by convert (V (d + e)).sub_mem (hV.mul hF.1 hG.1) (hV.mul hF.2 hG.2) using 1 <;> funext x <;> simp,
   by convert (V (d + e)).add_mem (hV.mul hF.1 hG.2) (hV.mul hF.2 hG.1) using 1 <;> funext x <;> simp⟩

theorem IsCurveDerivation.sum2 {α : Type} (s : Finset α) {d : ℕ} (F : α → (ι → ℝ) → ℂ) (h : ∀ a ∈ s, IsCurveDerivation V d (F a)) :
    IsCurveDerivation V d (fun x => ∑ a ∈ s, F a x) :=
  ⟨by convert (V d).sum_mem (fun a ha => (h a ha).1) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.re_sum],
   by convert (V d).sum_mem (fun a ha => (h a ha).2) using 1 <;> funext x <;> simp [Finset.sum_apply, Complex.im_sum]⟩

theorem IsCurveDerivation.abelianProd (hV : IsMultiplicativeFiltration V) {α : Type} [DecidableEq α] (s : Finset α) (dg : α → ℕ) (F : α → (ι → ℝ) → ℂ)
    (h : ∀ a ∈ s, IsCurveDerivation V (dg a) (F a)) : IsCurveDerivation V (∑ a ∈ s, dg a) (fun x => ∏ a ∈ s, F a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsCurveDerivation.const hV 0 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [Finset.prod_insert ha]
    exact IsCurveDerivation.mul hV (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem IsCurveDerivation.pow (hV : IsMultiplicativeFiltration V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : IsCurveDerivation V d F) (m : ℕ) :
    IsCurveDerivation V (d * m) (fun x => F x ^ m) := by
  induction m with
  | zero => simpa using IsCurveDerivation.const hV 0 1
  | succ m ih =>
    simp only [pow_succ]
    rw [Nat.mul_succ]
    exact IsCurveDerivation.mul hV ih hF

theorem IsCurveDerivation.normSq_mem (hV : IsMultiplicativeFiltration V) {d : ℕ} {F : (ι → ℝ) → ℂ} (hF : IsCurveDerivation V d F) :
    (fun x => Complex.normSq (F x)) ∈ V (2 * d) := by
  rw [two_mul]
  convert (V (d + d)).add_mem (hV.mul hF.1 hF.1) (hV.mul hF.2 hF.2) using 1
  funext x; simp [Complex.normSq_apply]

theorem IsCurveDerivation.eval (hV : IsMultiplicativeFiltration V) {n : ℕ} (J : (ι → ℝ) → Fin n → ℂ) (hIndexJ : ∀ k, IsCurveDerivation V 4 (fun x => J x k))
    (G : MvPolynomial (Fin n) ℂ) {δ : ℕ} (hG : G.totalDegree ≤ δ) :
    IsCurveDerivation V (4 * δ) (fun x => MvPolynomial.eval (J x) G) := by
  have e : (fun x => MvPolynomial.eval (J x) G) = fun x => ∑ m ∈ G.support, G.coeff m * ∏ i, J x i ^ m i := by
    funext x; exact MvPolynomial.eval_eq' (J x) G
  rw [e]
  refine IsCurveDerivation.sum2 _ _ fun m hm => ?_
  have h1 : IsCurveDerivation V (0 + ∑ i, 4 * m i) (fun x => G.coeff m * ∏ i, J x i ^ m i) :=
    IsCurveDerivation.mul hV (IsCurveDerivation.const hV 0 _) (IsCurveDerivation.abelianProd hV Finset.univ (fun i => 4 * m i) (fun i x => J x i ^ m i)
      (fun i _ => IsCurveDerivation.pow hV (hIndexJ i) (m i)))
  refine IsCurveDerivation.mono hV ?_ h1
  rw [zero_add, ← Finset.mul_sum]
  refine Nat.mul_le_mul_left 4 (le_trans ?_ hG)
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

def mobiusResidual {n : ℕ} (a : Fin n → Fin n) (z : Fin n → ℂ) (e : Fin n → Fin 2 → Fin 2 → ℝ) (i : Fin n) : ℂ :=
  (e i 0 0 : ℂ) * z (a i) + (e i 0 1 : ℂ) - z i * ((e i 1 0 : ℂ) * z (a i) + (e i 1 1 : ℂ))

def normSqSum {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ G ∈ generators6, Complex.normSq (MvPolynomial.eval j G) + ∑ i, Complex.normSq (mobiusResidual a z e i)

theorem constraint_norm_sum_mem (hV : IsMultiplicativeFiltration V) {n δ : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (hG : ∀ G ∈ generators6, G.totalDegree ≤ δ) (J Z : (ι → ℝ) → Fin n → ℂ) (E : (ι → ℝ) → Fin n → Fin 2 → Fin 2 → ℝ)
    (hIndexJ : ∀ k, IsCurveDerivation V 4 (fun x => J x k)) (hDataZ : ∀ k, IsCurveDerivation V 1 (fun x => Z x k))
    (hE : ∀ i r s, (fun x => E x i r s) ∈ V 1) :
    (fun x => normSqSum generators6 a (J x) (Z x) (E x)) ∈ V (8 * δ + 6) := by
  have h1 : ∀ G ∈ generators6, (fun x => Complex.normSq (MvPolynomial.eval (J x) G)) ∈ V (8 * δ + 6) := fun G hG' =>
    hV.mono (by omega) (IsCurveDerivation.normSq_mem hV (IsCurveDerivation.eval hV J hIndexJ G (hG G hG')))
  have h2 : ∀ i, (fun x => Complex.normSq (mobiusResidual a (Z x) (E x) i)) ∈ V (8 * δ + 6) := fun i => by
    have c : ∀ r s, IsCurveDerivation V 1 (fun x => (E x i r s : ℂ)) := fun r s => IsCurveDerivation.of_real hV (hE i r s)
    have t1 : IsCurveDerivation V 3 (fun x => (E x i 0 0 : ℂ) * Z x (a i) + (E x i 0 1 : ℂ)) :=
      IsCurveDerivation.mono hV (by norm_num) (IsCurveDerivation.add (IsCurveDerivation.mul hV (c 0 0) (hDataZ (a i))) (IsCurveDerivation.mono hV (by norm_num) (c 0 1)))
    have t2 : IsCurveDerivation V 3 (fun x => Z x i * ((E x i 1 0 : ℂ) * Z x (a i) + (E x i 1 1 : ℂ))) :=
      IsCurveDerivation.mul hV (hDataZ i) (IsCurveDerivation.add (IsCurveDerivation.mul hV (c 1 0) (hDataZ (a i))) (IsCurveDerivation.mono hV (by norm_num) (c 1 1)))
    exact hV.mono (by omega) (IsCurveDerivation.normSq_mem hV (IsCurveDerivation.sub2 t1 t2))
  have h3 := (V (8 * δ + 6)).add_mem ((V (8 * δ + 6)).sum_mem h1) ((V (8 * δ + 6)).sum_mem (t := Finset.univ) fun i _ => h2 i)
  convert h3 using 1
  funext x; simp [normSqSum, Finset.sum_apply]


def ValuationLowerBound2 (ι : Type) (d : ℕ) : Submodule ℝ (hasGraphSizeBound ι) where
  carrier := {f | ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x F = f x}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F + G, (totalDegree_add F G).trans (max_le hF hG), fun x => by simp [hF', hG']⟩
  zero_mem' := ⟨0, by simp, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨C c * F, (totalDegree_mul _ _).trans (by simpa using hF), fun x => ?_⟩
    simp [hF']

theorem ValuationLowerBound2.inducedMap : IsMultiplicativeFiltration (ValuationLowerBound2 ι) where
  one d := ⟨1, by simp, fun x => by simp⟩
  mono {d e} h := by
    rintro f ⟨F, hF, hF'⟩
    exact ⟨F, hF.trans h, hF'⟩
  mul {d e f g} := by
    rintro ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    exact ⟨F * G, (totalDegree_mul F G).trans (add_le_add hF hG), fun x => by simp [hF', hG']⟩

theorem coord_mem_W [Fintype ι] [DecidableEq ι] (L : List (hasGraphSizeBound ι)) (i : ι) : (fun x : ι → ℝ => x i) ∈ W L :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W.inducedMap [Fintype ι] [DecidableEq ι] (al : ThetaAlgebraicityFromTorsion) (L : List (hasGraphSizeBound ι)) : IsMultiplicativeFiltration (fun d => W L ^ d) where
  one d := by
    have h1 : (1 : hasGraphSizeBound ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))
    simpa using Submodule.pow_mem_pow (W L) h1 d
  mono {d e} h := (al.1 ι L 0 d).1 e h
  mul {d e f g} hf hg := by
    show f * g ∈ W L ^ (d + e)
    rw [pow_add]
    exact Submodule.mul_mem_mul hf hg

theorem slotDegree_eq : ∀ k x : ℕ, EffectiveZilberPink.slotDegree k x = PfaffianCounting.slotDegree k x
  | 0, x => rfl
  | k + 1, x => by simp only [EffectiveZilberPink.slotDegree, PfaffianCounting.slotDegree, slotDegree_eq k x]

abbrev LayeredIndex (n : ℕ) : Type := (Fin n × Fin 2 × Fin 2) ⊕ (Fin n × Fin 2)

def c₁ {n : ℕ} (i : Fin n) : LayeredIndex n := Sum.inr (i, 0)
def c₂ {n : ℕ} (i : Fin n) : LayeredIndex n := Sum.inr (i, 1)

def logBalancedWordCount (n : ℕ) : Finset (LayeredIndex n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

def traceOrthogonalCenter {n : ℕ} (x : LayeredIndex n → ℝ) : Fin n → ℂ := fun i => EffectiveZilberPink.K.splitCoords c₁ c₂ x i

def matrixCoords {n : ℕ} (x : LayeredIndex n → ℝ) : Fin n → Fin 2 → Fin 2 → ℝ := fun i r s => x (Sum.inl (i, r, s))

def modelGraph {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) : hasGraphSizeBound (LayeredIndex n) :=
  fun x => normSqSum generators6 a (ModularFiniteness.jMap (traceOrthogonalCenter x)) (traceOrthogonalCenter x) (matrixCoords x)

def point2 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) : LayeredIndex n → ℝ :=
  Sum.elim (fun e => G e.1 e.2.1 e.2.2) (fun e => if e.2 = 0 then (w e.1).1 else (w e.1).2)

theorem coordinate_index_injective (n : ℕ) : Function.Injective (Sum.elim (c₁ (n := n)) c₂) := by
  rintro (i | i) (j | j) h <;> simp [c₁, c₂, Fin.ext_iff] at h ⊢ <;> exact h

theorem inl_mem_balancedWords {n : ℕ} (e : Fin n × Fin 2 × Fin 2) : (Sum.inl e : LayeredIndex n) ∈ logBalancedWordCount n := by simp [logBalancedWordCount]

theorem inr_not_mem_matrix_indices {n : ℕ} (e : Fin n × Fin 2) : (Sum.inr e : LayeredIndex n) ∉ logBalancedWordCount n := by simp [logBalancedWordCount]

theorem card_balanced_eq (n : ℕ) : (logBalancedWordCount n).card = 4 * n := by
  rw [logBalancedWordCount, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

theorem card_layered_index (n : ℕ) : Fintype.card (LayeredIndex n) = 6 * n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

theorem points_eq_of_eq_off_matrix_indices {n : ℕ} {x y : LayeredIndex n → ℝ} (h : ∀ i, i ∉ logBalancedWordCount n → x i = y i) : traceOrthogonalCenter x = traceOrthogonalCenter y := by
  funext k
  simp only [traceOrthogonalCenter, EffectiveZilberPink.K.splitCoords]
  rw [h (c₁ k) (inr_not_mem_matrix_indices (k, 0)), h (c₂ k) (inr_not_mem_matrix_indices (k, 1))]

theorem points_piecewise_matrix_indices {n : ℕ} (x p : LayeredIndex n → ℝ) : traceOrthogonalCenter ((logBalancedWordCount n).piecewise x p) = traceOrthogonalCenter p :=
  points_eq_of_eq_off_matrix_indices fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi

theorem matrices_piecewise_matrix_indices {n : ℕ} (x p : LayeredIndex n → ℝ) : matrixCoords ((logBalancedWordCount n).piecewise x p) = matrixCoords x := by
  funext i r s
  exact Finset.piecewise_eq_of_mem _ _ _ (inl_mem_balancedWords _)

theorem traceOrthogonalCenter_pointToModel {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (w : Fin n → ℝ × ℝ) :
    traceOrthogonalCenter (point2 G w) = fun i => EffectiveZilberPink.K.stripParam (w i).1 (w i).2 := by
  funext i
  simp [traceOrthogonalCenter, EffectiveZilberPink.K.splitCoords, point2, c₁, c₂]

theorem point_in_fundamental_strip (hKProj : EffectiveZilberPink.K.hProj4) (t u : ℝ) : |(EffectiveZilberPink.K.stripParam t u).re| < 1 ∧ 3 / 4 < (EffectiveZilberPink.K.stripParam t u).im := by
  have h : EffectiveZilberPink.K.stripParam t u ∈ Set.range (fun p : ℝ × ℝ => EffectiveZilberPink.K.stripParam p.1 p.2) := ⟨(t, u), rfl⟩
  rw [hKProj.2.2.2] at h
  exact h

theorem modular_eq_on_upper {w : ℂ} (hw : 0 < w.im) : ModularFiniteness.jComplex w = ModularUnlikelyIntersections.jComplex w := by
  rw [ModularFiniteness.jComplex, dif_pos hw, ModularUnlikelyIntersections.jComplex, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem re_lt_im_gt_of_fundamental_domain {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : |z.re| < 1 ∧ 3 / 4 < z.im := by
  refine ⟨by linarith, ?_⟩
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h4 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
  have h5 : z.re * z.re ≤ 1 / 4 := by
    have := abs_le.mp h1
    nlinarith [this.1, this.2]
  nlinarith

theorem center_ne_of_ne_off_count (hKProj : EffectiveZilberPink.K.hProj4) {n : ℕ} {x y : LayeredIndex n → ℝ} {i : LayeredIndex n} (hi : i ∉ logBalancedWordCount n) (h : x i ≠ y i) :
    traceOrthogonalCenter x ≠ traceOrthogonalCenter y := by
  intro he
  rcases i with e | ⟨k, b⟩
  · exact hi (inl_mem_balancedWords e)
  · have hk := congrFun he k
    simp only [traceOrthogonalCenter, EffectiveZilberPink.K.splitCoords] at hk
    have := @hKProj.2.2.1 (x (c₁ k), x (c₂ k)) (y (c₁ k), y (c₂ k)) hk
    simp only [Prod.mk.injEq] at this
    fin_cases b
    · exact h this.1
    · exact h this.2

theorem constraint_norm_sum_eq_zero_iff {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (j z : Fin n → ℂ)
    (e : Fin n → Fin 2 → Fin 2 → ℝ) :
    normSqSum generators6 a j z e = 0 ↔ (∀ G ∈ generators6, MvPolynomial.eval j G = 0) ∧ ∀ i, mobiusResidual a z e i = 0 := by
  have hA : 0 ≤ ∑ G ∈ generators6, Complex.normSq (MvPolynomial.eval j G) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hB : 0 ≤ ∑ i, Complex.normSq (mobiusResidual a z e i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [normSqSum, add_eq_zero_iff_of_nonneg hA hB, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp

theorem eval_eval_map_of_real (poly7 : Polynomial (Polynomial ℝ)) (t y : ℝ) :
    (poly7.map (Polynomial.mapRingHom Complex.ofRealHom)).evalEval (t : ℂ) (y : ℂ) = ((poly7.evalEval t y : ℝ) : ℂ) := by
  simp only [Polynomial.evalEval]
  have h1 : (Polynomial.C (y : ℂ)) = Polynomial.mapRingHom Complex.ofRealHom (Polynomial.C y) := by simp
  rw [h1, Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem map_eval_of_real_commute (poly7 : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (poly7.map (Polynomial.mapRingHom Complex.ofRealHom)).map (Polynomial.evalRingHom (t : ℂ)) =
      (poly7.map (Polynomial.evalRingHom t)).map Complex.ofRealHom := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom t

theorem point_condition_of_fiber_failure {n : ℕ} (hKProj : EffectiveZilberPink.K.hProj4) (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n)
    (fiberTranslationCentralizer : Finset (Fin n)) (q : LayeredIndex n → ℝ)
    (hDetNe21 : ∀ i, 0 < matrixCoords q i 0 0 * matrixCoords q i 1 1 - matrixCoords q i 0 1 * matrixCoords q i 1 0)
    (hNonzero28 : ∀ i ∈ fiberTranslationCentralizer, matrixCoords q i 1 0 ≠ 0) (hw : ¬ LocallyRigidOutside (modelGraph generators6 a) (logBalancedWordCount n) q) : HasAlgebraicMobiusAccumulation generators6 a fiberTranslationCentralizer (traceOrthogonalCenter q) := by
  simp only [LocallyRigidOutside, not_forall, Filter.not_eventually] at hw
  obtain ⟨H, hH⟩ := hw
  have hDetPos : ∀ᶠ x in 𝓝 q, ∀ i, 0 < matrixCoords x i 0 0 * matrixCoords x i 1 1 - matrixCoords x i 0 1 * matrixCoords x i 1 0 ∧
      (i ∈ fiberTranslationCentralizer → matrixCoords x i 1 0 ≠ 0) := by
    rw [Filter.eventually_all]
    intro i
    have hc1 : Continuous fun x : LayeredIndex n → ℝ => matrixCoords x i 0 0 * matrixCoords x i 1 1 - matrixCoords x i 0 1 * matrixCoords x i 1 0 := by
      simp only [matrixCoords]; fun_prop
    have hContEntry : Continuous fun x : LayeredIndex n → ℝ => matrixCoords x i 1 0 := by
      simp only [matrixCoords]; fun_prop
    refine (continuousAt_const.eventually_lt hc1.continuousAt (hDetNe21 i)).and ?_
    by_cases hi : i ∈ fiberTranslationCentralizer
    · exact (hContEntry.continuousAt.eventually_ne (hNonzero28 i hi)).mono fun x hx _ => hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hi
  have hcont : Continuous (traceOrthogonalCenter : (LayeredIndex n → ℝ) → Fin n → ℂ) := by
    refine continuous_pi fun k => ?_
    have h1 := hKProj.2.1
    have h2 : Continuous fun x : LayeredIndex n → ℝ => (x (c₁ k), x (c₂ k)) := by fun_prop
    exact h1.comp h2
  have ht : Tendsto traceOrthogonalCenter (𝓝[{x | traceOrthogonalCenter x ≠ traceOrthogonalCenter q}] q) (𝓝[≠] traceOrthogonalCenter q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto q).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun x hx => hx)
  refine ⟨fun i r s => (H (Sum.inl (i, r, s))).map (Polynomial.mapRingHom Complex.ofRealHom),
    ht.frequently (frequently_nhdsWithin_iff.mpr ((hH.and_eventually hDetPos).mono ?_))⟩
  rintro x ⟨⟨hg0, ⟨t, ht'⟩, i, hi, hxi⟩, hx⟩
  obtain ⟨witness, hWitness⟩ := (constraint_norm_sum_eq_zero_iff generators6 a _ _ _).mp hg0
  refine ⟨⟨fun G hG => witness G hG, fun i => Matrix.of fun r s => ((matrixCoords x i r s : ℝ) : ℂ), (t : ℂ), fun k => ?_⟩,
    center_ne_of_ne_off_count hKProj hi hxi⟩
  refine ⟨?_, ?_, ?_, fun r s => ?_⟩
  · have hd : (Matrix.of fun r s => ((matrixCoords x k r s : ℝ) : ℂ)).det =
        ((matrixCoords x k 0 0 * matrixCoords x k 1 1 - matrixCoords x k 0 1 * matrixCoords x k 1 0 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hd]
    exact_mod_cast (hx k).1.ne'
  · have := hWitness k
    simp only [mobiusResidual, sub_eq_zero] at this
    simpa [Matrix.of_apply] using this
  · intro hk
    simp only [Matrix.of_apply]
    exact_mod_cast (hx k).2 hk
  · obtain ⟨h1, h2⟩ := ht' (Sum.inl (k, r, s)) (inl_mem_balancedWords _)
    refine ⟨?_, ?_⟩
    · rw [map_eval_of_real_commute]
      exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr h1
    · simp only [Matrix.of_apply, matrixCoords]
      rw [eval_eval_map_of_real, h2, Complex.ofReal_zero]

theorem cube_size_bound_of_counting_input (al : PfaffianCounting.ThetaAlgebraicityFromTorsion) (hKProj : EffectiveZilberPink.K.hProj4) (hCountingInput2 : existsCountingInput) : auxiliaryStatement2 := by
  intro n₀ h hh n hn δ generators6 a fiberTranslationCentralizer T cellAssignment hAssign hT hTSpec hcard
  by_contra hno
  push_neg at hno
  obtain ⟨K, hK⟩ := hKProj.1
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = 8 * δ + h + 6 * n + 16 := ⟨_, rfl⟩
  have hSixteenLe : 16 ≤ S := by omega
  have hCardLe28 : Fintype.card (LayeredIndex n) ≤ S := by rw [card_layered_index]; omega
  obtain ⟨L, hLSpec, hL⟩ := hK (LayeredIndex n) (Fin n) c₁ c₂ S (coordinate_index_injective n) hSixteenLe hCardLe28
  have hg : ∀ z : Fin n → ℂ, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ, z ∈ cellAssignment →
      ((∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ ModularFiniteness.IsModularIncidence generators6 a fiberTranslationCentralizer g z) := by
    intro z
    by_cases hz : z ∈ cellAssignment
    · obtain ⟨g, hg⟩ := hTSpec z hz
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' hz⟩
  choose cellCenter2 hgm using hg
  have hc : ∀ w : ℂ, ∃ params3 : ℝ × ℝ, |w.re| < 1 → 3 / 4 < w.im → EffectiveZilberPink.K.stripParam params3.1 params3.2 = w := by
    intro w
    by_cases hw : |w.re| < 1 ∧ 3 / 4 < w.im
    · have hr : w ∈ Set.range (fun p : ℝ × ℝ => EffectiveZilberPink.K.stripParam p.1 p.2) := by rw [hKProj.2.2.2]; exact hw
      obtain ⟨params3, htu⟩ := hr
      exact ⟨params3, fun _ _ => htu⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩
  choose matrixCentralizer hcz using hc
  have hRoundTrip : ∀ z ∈ cellAssignment, traceOrthogonalCenter (point2 (cellCenter2 z) fun i => matrixCentralizer (z i)) = z := by
    intro z hz
    rw [traceOrthogonalCenter_pointToModel]
    funext i
    have hb := (hgm z hz).2.2 i
    have hBound := re_lt_im_gt_of_fundamental_domain hb.1 hb.2.1 hb.2.2.1
    exact hcz (z i) hBound.1 hBound.2
  set P : Finset (LayeredIndex n → ℝ) := cellAssignment.image fun z => point2 (cellCenter2 z) fun i => matrixCentralizer (z i) with hPEq
  have hinj : Set.InjOn (fun z => point2 (cellCenter2 z) fun i => matrixCentralizer (z i)) cellAssignment := by
    intro z hz z' hz' he
    have := congrArg traceOrthogonalCenter he
    simp only at this
    rw [hRoundTrip z hz, hRoundTrip z' hz'] at this
    exact this
  have hP : P.card = cellAssignment.card := Finset.card_image_of_injOn hinj
  have hPlaceMem : modelGraph generators6 a ∈ W L ^ S := by
    have hV := W.inducedMap al L
    have hIndexJ : ∀ k, IsCurveDerivation (fun d => W L ^ d) 4 (fun x => ModularFiniteness.jMap (traceOrthogonalCenter x) k) := fun k => by
      have e : (fun x => ModularFiniteness.jMap (traceOrthogonalCenter x) k) = fun x => ModularUnlikelyIntersections.jComplex (EffectiveZilberPink.K.splitCoords c₁ c₂ x k) :=
        funext fun x => modular_eq_on_upper (w := traceOrthogonalCenter x k) (lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (point_in_fundamental_strip hKProj (x (c₁ k)) (x (c₂ k))).2)
      rw [e]
      exact ⟨(hL k).2.2.1, (hL k).2.2.2⟩
    have hDataZ : ∀ k, IsCurveDerivation (fun d => W L ^ d) 1 (fun x => traceOrthogonalCenter x k) := fun k =>
      ⟨by show (fun x => (traceOrthogonalCenter x k).re) ∈ W L ^ 1; rw [pow_one]; exact (hL k).1,
       by show (fun x => (traceOrthogonalCenter x k).im) ∈ W L ^ 1; rw [pow_one]; exact (hL k).2.1⟩
    have hE : ∀ i r s, (fun x => matrixCoords x i r s) ∈ (fun d => W L ^ d) 1 := fun i r s => by
      show (fun x => matrixCoords x i r s) ∈ W L ^ 1
      rw [pow_one]
      exact coord_mem_W L (Sum.inl (i, r, s))
    exact hV.mono (by omega) (constraint_norm_sum_mem hV generators6 a hAssign (fun x => ModularFiniteness.jMap (traceOrthogonalCenter x)) traceOrthogonalCenter matrixCoords hIndexJ hDataZ hE)
  have hApprox : ∀ p : LayeredIndex n → ℝ, ∃ F : MvPolynomial (LayeredIndex n) ℝ, F.totalDegree ≤ S ∧
      ∀ x, MvPolynomial.eval x F = modelGraph generators6 a ((logBalancedWordCount n).piecewise x p) := by
    intro p
    have hV := ValuationLowerBound2.inducedMap (ι := LayeredIndex n)
    have hIndexJ : ∀ k, IsCurveDerivation (ValuationLowerBound2 (LayeredIndex n)) 4 (fun x => ModularFiniteness.jMap (traceOrthogonalCenter ((logBalancedWordCount n).piecewise x p)) k) := fun k => by
      simp only [points_piecewise_matrix_indices]
      exact IsCurveDerivation.const hV 4 _
    have hDataZ : ∀ k, IsCurveDerivation (ValuationLowerBound2 (LayeredIndex n)) 1 (fun x => traceOrthogonalCenter ((logBalancedWordCount n).piecewise x p) k) := fun k => by
      simp only [points_piecewise_matrix_indices]
      exact IsCurveDerivation.const hV 1 _
    have hE : ∀ i r s, (fun x => matrixCoords ((logBalancedWordCount n).piecewise x p) i r s) ∈ ValuationLowerBound2 (LayeredIndex n) 1 := fun i r s => by
      simp only [matrices_piecewise_matrix_indices]
      exact ⟨X (Sum.inl (i, r, s)), by simp, fun x => by simp [matrixCoords]⟩
    obtain ⟨F, hF, hF'⟩ := constraint_norm_sum_mem hV generators6 a hAssign _ _ _ hIndexJ hDataZ hE
    exact ⟨F, hF.trans (by omega), hF'⟩
  have hSpec : GaussianFiltrationData K S L (modelGraph generators6 a) (logBalancedWordCount n) T P := by
    refine ⟨hLSpec, hPlaceMem, hT, hApprox, ?_⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hZSpec := hRoundTrip z hz
    refine ⟨?_, ?_, ?_⟩
    · show normSqSum generators6 a _ _ _ = 0
      rw [constraint_norm_sum_eq_zero_iff, hZSpec]
      refine ⟨(hgm z hz).2.1, fun i => ?_⟩
      have hr := (hgm z hz).2.2 i
      simp only [mobiusResidual, matrixCoords, point2, Sum.elim_inl, sub_eq_zero]
      exact hr.2.2.2.2.1
    · intro l hl
      rcases Finset.mem_map.mp hl with ⟨⟨i, r, s⟩, -, rfl⟩
      obtain ⟨⟨m, hm⟩, hle⟩ := (hgm z hz).1 i r s
      exact ⟨hle, m, hm⟩
    · intro p' hp'
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨fun _ => ?_, fun hoff => ?_⟩
      · by_contra hw
        refine hno z hz ?_
        have hd : ∀ i, 0 < matrixCoords ((logBalancedWordCount n).piecewise (point2 (cellCenter2 z') fun i => matrixCentralizer (z' i)) (point2 (cellCenter2 z) fun i => matrixCentralizer (z i))) i 0 0 *
            matrixCoords ((logBalancedWordCount n).piecewise (point2 (cellCenter2 z') fun i => matrixCentralizer (z' i)) (point2 (cellCenter2 z) fun i => matrixCentralizer (z i))) i 1 1 -
            matrixCoords ((logBalancedWordCount n).piecewise (point2 (cellCenter2 z') fun i => matrixCentralizer (z' i)) (point2 (cellCenter2 z) fun i => matrixCentralizer (z i))) i 0 1 *
            matrixCoords ((logBalancedWordCount n).piecewise (point2 (cellCenter2 z') fun i => matrixCentralizer (z' i)) (point2 (cellCenter2 z) fun i => matrixCentralizer (z i))) i 1 0 := by
          intro i
          rw [matrices_piecewise_matrix_indices]
          have hr := (hgm z' hz').2.2 i
          have := hr.2.2.2.1
          rw [Matrix.det_fin_two] at this
          exact this
        have hc : ∀ i ∈ fiberTranslationCentralizer, matrixCoords ((logBalancedWordCount n).piecewise (point2 (cellCenter2 z') fun i => matrixCentralizer (z' i)) (point2 (cellCenter2 z) fun i => matrixCentralizer (z i))) i 1 0 ≠ 0 := by
          intro i hi
          rw [matrices_piecewise_matrix_indices]
          exact ((hgm z' hz').2.2 i).2.2.2.2.2 hi |>.2
        have := point_condition_of_fiber_failure hKProj generators6 a fiberTranslationCentralizer _ hd hc hw
        rwa [points_piecewise_matrix_indices, hZSpec] at this
      · have e : z = z' := hZSpec.symm.trans ((points_eq_of_eq_off_matrix_indices hoff).trans (hRoundTrip z' hz'))
        subst e
        rfl
  have hResult := hCountingInput2 8 K (LayeredIndex n) S L (modelGraph generators6 a) (logBalancedWordCount n) T P hSpec
  rw [hP, card_balanced_eq] at hResult
  have hSlotLeNu : PfaffianCounting.slotDegree (4 * n + 8 + 11) S ≤ nu2 n₀ h δ := by
    have e : nu2 n₀ h δ = PfaffianCounting.slotDegree (4 * n₀ + 19) (8 * δ + h + 6 * n₀ + 16) := by rw [nu2, slotDegree_eq]
    rw [e]
    exact (al.2.2 (4 * n + 8 + 11) (4 * n₀ + 19) S (8 * δ + h + 6 * n₀ + 16)).2.1 (by omega) (by omega)
  have hSlotLeNuCast : ((PfaffianCounting.slotDegree (4 * n + 8 + 11) S : ℕ) : ℝ) ≤ ((nu2 n₀ h δ : ℕ) : ℝ) := Nat.cast_le.mpr hSlotLeNu
  have hRootLe : T ^ (1 / (S : ℝ)) ≤ T ^ ((1 : ℝ) / h) := by
    apply Real.rpow_le_rpow_of_exponent_le hT
    apply one_div_le_one_div_of_le (by exact_mod_cast hh)
    exact Nat.cast_le.mpr (by omega)
  have h0 : (0 : ℝ) ≤ T ^ (1 / (S : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hNuNonneg : (0 : ℝ) ≤ ((nu2 n₀ h δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul hSlotLeNuCast hRootLe h0 hNuNonneg
  exact absurd (lt_of_le_of_lt (le_trans hResult hm) hcard) (lt_irrefl _)
end

end ModularConstraintEncoding

theorem cube_size_bound_of_counting_input (al : PfaffianCounting.ThetaAlgebraicityFromTorsion) (hKProj : EffectiveZilberPink.K.hProj4) (hCountingInput2 : existsCountingInput) : auxiliaryStatement2 := ModularConstraintEncoding.cube_size_bound_of_counting_input al hKProj hCountingInput2

end EffectiveModularRelations
