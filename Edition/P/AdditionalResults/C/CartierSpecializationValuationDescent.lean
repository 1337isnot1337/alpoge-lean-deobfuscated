/- Reading edition
Combines reduction of specialization relations and their spans with Cartier and trace
compatibility to obtain a valuation bound or a strictly smaller submodule.
-/

import P.AdditionalResults.D.DerivationFramesAndCartierReduction
import P.AdditionalResults.R.RationalSpecializationAtZero
set_option autoImplicit false
noncomputable section
namespace DerivationHeights.Frame2.Construction22
open Filter Submodule

variable {F K L σ : Type} [Field F] [Field K] [Field L] [Fintype σ] [DecidableEq σ] {W : ValuationSubring K} {a b : K} {p : ℕ} {i : σ}
def residueMap9 (W : ValuationSubring K) : W →+* upperThreshold W := IsLocalRing.residue W
theorem reduce_coe5 (a : W) : residueImage2 W a = residueMap9 W a := dif_pos a.2
theorem reduce_mul4 (h : a ∈ W) (k : b ∈ W) : residueImage2 W (a * b) = residueImage2 W a * residueImage2 W b :=
  (reduce_coe5 (⟨a, h⟩ * ⟨b, k⟩)).trans ((map_mul ..).trans (congrArg₂ _ (reduce_coe5 _).symm (reduce_coe5 _).symm))
theorem reduce_add4 (h : a ∈ W) (k : b ∈ W) : residueImage2 W (a + b) = residueImage2 W a + residueImage2 W b :=
  (reduce_coe5 (⟨a, h⟩ + ⟨b, k⟩)).trans ((map_add ..).trans (congrArg₂ _ (reduce_coe5 _).symm (reduce_coe5 _).symm))
theorem reduce_pow3 (h : a ∈ W) (n : ℕ) : residueImage2 W (a ^ n) = residueImage2 W a ^ n :=
  (reduce_coe5 (⟨a, h⟩ ^ n)).trans ((map_pow ..).trans (congrArg (· ^ n) (reduce_coe5 _).symm))
theorem reduce_zero3 : residueImage2 W 0 = 0 := (reduce_coe5 0).trans (map_zero _)
theorem reduce_ne_zero_of_inv_mem (n : a ≠ 0) (h : a ∈ W) (k : a⁻¹ ∈ W) : residueImage2 W a ≠ 0 := left_ne_zero_of_mul_eq_one
  ((reduce_mul4 h k).symm.trans ((congrArg _ (mul_inv_cancel₀ n)).trans ((reduce_coe5 1).trans (map_one _))))
theorem reduce_det2 {A : Matrix σ σ K} (h : ∀ i j, A i j ∈ W) : residueImage2 W A.det = (Matrix.of fun i j => residueImage2 W (A i j)).det := by
  have e : A.det = ((Matrix.of fun i j => (⟨_, h i j⟩ : W)).det : W) := (W.subtype.map_det (Matrix.of fun i j => ⟨_, h i j⟩)).symm
  rw [e, reduce_coe5, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (reduce_coe5 ⟨_, h i j⟩).symm)
theorem exists_rat_lift [CharZero K] [CharZero L] [Algebra K L] (V : ValuationSubring ℚ) (W : ValuationSubring K) (W' : ValuationSubring L) [o : Corresponds V W]
    [o' : Corresponds V W'] [corrWW : Corresponds W W'] (c : upperThreshold V) : ∃ q : ℚ, (q : K) ∈ W ∧ (q : L) ∈ W' ∧ (∀ x : upperThreshold W', c • x = residueImage2 W' q * x ∧ c • x = residueImage2 W q • x) ∧
      ∀ u : σ → upperThreshold W, (residueImage2 W q, residueImage2 W q) ∈ consistentBlockSum u i := by
  obtain ⟨q, rfl⟩ : ∃ q, residueMap9 V q = c := IsLocalRing.residue_surjective c
  have e : o'.β (residueMap9 V q) = residueImage2 W' q.1 := reduce_coe5 q ▸ o'.bounded_of_le9.2 q
  refine ⟨q, o.bounded_of_le9.1.ge q.2, o'.bounded_of_le9.1.ge q.2, fun x => ⟨congrArg (· * x) e, congrArg (· * x) (e.trans ?_)⟩, fun u => ?_⟩
  · rw [corrWW.bounded_of_le9.2, map_ratCast]
  · rw [show residueImage2 W q.1 = o.β (residueMap9 V q) from reduce_coe5 q ▸ (o.bounded_of_le9.2 q).symm]
    exact cast_mem_consistentBlockSum (W := V.toSubring) (o.β.comp (residueMap9 V)) q
theorem isCartierOperator_comp_equiv {z : σ → L} {C C' : L →+ L} (h : IsCartierOperator2 p z C) (h' : IsCartierOperator2 p z C') (g : L) : C g = C' g := by
  obtain ⟨a, rfl⟩ := h.gen g
  simp only [map_sum, h.lin, h'.lin, h.mon, h'.mon]
theorem cartier_frame_trace_compat (exists_cartier_operator : cartierOperatorExistence) (segre_closed_of_polynomial_maps : boundedHeightCoordinateReduction) (center2 : CartierNaturality) [Algebra F K] [Algebra F L] [CharP F p] [CharP K p] [PerfectField F] (hp : p.Prime)
    (β : K →+* L) {v : σ → K} {D D'} (f : Frame2 (k := F) (β ∘ v) D) (f' : Frame2 (k := F) v D') {z C} (c : IsCartierOperator2 p z C) (n : base_scale_input D z ≠ 0) {h x : L} {y}
    (e : (traceAlong β (h ^ p * base_scale_input D z * x), y) ∈ consistentBlockSum v i) : ∃ y, (traceAlong β (h * base_scale_input D z * C x), y) ∈ consistentBlockSum v i := by
  obtain ⟨C₁, c₁⟩ := exists_cartier_operator p F L σ _ D hp f
  obtain ⟨C₂, c₂⟩ := exists_cartier_operator p F K σ _ D' hp f'
  obtain ⟨C₃, c₃, k⟩ := segre_closed_of_polynomial_maps p F L σ _ D hp f C₁ z c₁ n
  rw [isCartierOperator_comp_equiv c c₃, mul_assoc, mul_comm (base_scale_input D z), ← k, ← c₁.lin, (center2 p K L σ β v C₂ C₁ hp c₂ c₁).2, mul_comm x, ← mul_assoc]
  exact exists_cartier_mem hp.pos c₂.lin c₂.mon e
variable {W : ValuationFamily} (R : IntegralChangeOfBasis W) [boundedStrip K] [boundedStrip L] {v : σ → K}
include R
theorem eventually_reduce_specialization (h : (a, b) ∈ consistentBlockSum v i) : ∀ᶠ p in primesAtTop, a ∈ W K p ∧ b ∈ W K p ∧ (residueImage2 (W K p) a, residueImage2 (W K p) b) ∈ consistentBlockSum (residueImage2 (W K p) ∘ v) i := by
  obtain ⟨d, k⟩ := exists_witness_for_specialization_map h
  filter_upwards [R.mem K a, R.mem K b, R.mem K d, eventually_all.2 fun j => R.mem K (v j)] with p x y z w
  refine ⟨x, y, ?_⟩
  rw [show residueImage2 _ a = _ from reduce_coe5 ⟨a, x⟩, show residueImage2 _ b = _ from reduce_coe5 ⟨b, y⟩, show residueImage2 (W K p) ∘ v = residueMap9 _ ∘ fun j => ⟨v j, w j⟩ from
    funext fun j => reduce_coe5 ⟨_, w j⟩]
  exact k _ _ (W K p).subtype _ _ _ _ ⟨d, z⟩ Subtype.val_injective rfl rfl rfl rfl
theorem eventually_reduce_mem_specialized_span [Algebra K L] {A : ValuationSubring K} (e : ∀ a ∈ A, ∃ b, (a, b) ∈ consistentBlockSum v i) {m : Set L} {x : L} (h : x ∈ span A m) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W K p) (W L p)], residueImage2 (W L p) x ∈ span ((consistentBlockSum (residueImage2 (W K p) ∘ v) i).map (RingHom.fst _ _)) (residueImage2 (W L p) '' m) := by
  induction h using span_induction with
  | mem x h => exact .of_forall fun p _ => subset_span ⟨x, h, rfl⟩
  | zero => exact .of_forall fun p _ => reduce_zero3 (W := W L p) ▸ zero_mem _
  | add x y _ _ a b =>
    filter_upwards [a, b, R.mem L x, R.mem L y] with p a b c d _
    rw [reduce_add4 c d]; exact add_mem a b
  | smul c x _ a =>
    obtain ⟨y, e⟩ := e c c.2
    filter_upwards [a, eventually_reduce_specialization R e, R.mem L x] with p a b d o
    rw [show c • x = algebraMap K L c * x from Algebra.smul_def c.1 x, reduce_mul4 (W := W L p) (a := algebraMap K L c) (o.bounded_of_le9.1.ge b.1) d, ← o.bounded_of_le9.2]
    exact smul_mem _ (⟨_, _, b.2.2, rfl⟩ : (consistentBlockSum (residueImage2 (W K p) ∘ v) i).map (RingHom.fst _ _)) a
theorem eventually_reduceSpan_span_pow (reductionAxioms_holds : ReductionAxioms) [boundedStrip ℚ] {G H : Submodule ℚ L} (g : G.FG) (h : H.FG) (n : ℕ) : ∀ᶠ p in primesAtTop, ∀ [Corresponds (W ℚ p) (W L p)],
    residueImageSpan (W ℚ p) (W L p) (G ^ n * H) = residueImageSpan _ _ G ^ n * residueImageSpan _ _ H := by
  induction n with
  | zero => exact .of_forall fun p _ => by simp
  | succ n ih =>
    filter_upwards [ih, ((reductionAxioms_holds W R ℚ L).2.2.2 _ _ g ((g.pow n).mul h)).1] with p a b _
    rw [pow_succ', mul_assoc, b.1, a, pow_succ', mul_assoc]
omit R [boundedStrip K] in
theorem sub2 {u : σ → L} {D} (f : Frame2 (k := ℚ) u D) : ∃ (K : Type) (_ : Field K) (_ : boundedStrip K) (_ : Algebra K L) (v : σ → K) (D' : _),
    FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ ∧ Frame2 (k := ℚ) v D' := by
  obtain ⟨K, _, _, _, v, fin, rfl, top⟩ := base_proof u f.fin
  choose D' h using fun a => shiftDerivation top (D a) (f.dual a)
  refine ⟨K, _, ⟨(fg_finite_separable_of_closure_top top).1, fun a h => ?_⟩, _, v, D', fin, rfl, top, h, .of_comp (algebraMap K L).toRatAlgHom f.ind, (fg_finite_separable_of_closure_top top).2.1,
    (fg_finite_separable_of_closure_top top).2.2⟩
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (boundedStrip.reg _ (h.algHom (algebraMap K L).toRatAlgHom))
  exact IntermediateField.mem_bot.2 ⟨q, (algebraMap K L).injective ((map_ratCast _ q).trans e)⟩

omit R in
theorem val (reductionAxioms_holds : ReductionAxioms) (residue_degree_trace_compat : degreeTraceAndFrameReduction) (exists_cartier_operator : cartierOperatorExistence) (segre_closed_of_polynomial_maps : boundedHeightCoordinateReduction) (center2 : CartierNaturality) : DescendingChainBound := by
  intro W R L σ _ _ _ _ z _ s G I H _ s0 fg hCartanFG M O u i D w hCoordForm hWeightedBound f hCoordWeight hBaseIndicator hy g hCastIntegral
  refine or_iff_not_imp_left.2 fun hNotLeft => ?_
  have : boundedStrip ℚ := ⟨⟨∅, eq_top_iff.2 fun x _ => IntermediateField.algebraMap_mem _ x⟩, fun a _ => IntermediateField.algebraMap_mem _ a⟩
  obtain ⟨K, _, _, _, v, D', fin, rfl, top, f'⟩ := sub2 f
  obtain ⟨A, h, n, m, κ, T, hEvalPairZero, hJ, hCastEquiv, hT, lt, n1, hSupMax⟩ := pre f'.ind top O hCoordWeight.1 hCoordWeight.2.1 hCoordWeight.2.2 I fg hCartanFG hCoordForm s0 hBaseIndicator hy hCastIntegral (not_lt.1 hNotLeft)
  refine ⟨_, lt, ?_⟩
  obtain ⟨coordMap, rfl⟩ := id hCoordForm
  obtain ⟨gens, rfl⟩ := id fg
  choose t ht using fun r => (fg.pow n).mul (hCartanFG r)
  choose y hy using fun x : m => hEvalPairZero _ (n1 x x.2).1
  have k := reductionAxioms_holds W R ℚ L
  filter_upwards [hWeightedBound, (reductionAxioms_holds W R K L).1, (reductionAxioms_holds W R ℚ K).1, k.2.2.1 _ coordMap.finite_toSet, k.2.2.1 _ gens.finite_toSet,
    (eventually_all_finset I).2 fun r u => (k.2.2.1 _ (t r).finite_toSet).and ((eventually_reduceSpan_span_pow R reductionAxioms_holds fg (hCartanFG r) n).and ((eventually_all_finset (t r)).2
      fun x a => (R.mem L x).and (eventually_reduce_mem_specialized_span R hEvalPairZero (hSupMax r u x (ht r ▸ subset_span a))))),
    (k.2.2.2 _ _ hCoordForm hCoordForm).2 ((algebraMap K L).toRatAlgHom.toLinearMap ∘ₗ T), (residue_degree_trace_compat W R K L).1 fin, (residue_degree_trace_compat W R L L).2 σ _ D f,
    (residue_degree_trace_compat W R K K).2 σ v D' f', R.mem L h, R.mem L (base_scale_input D z), R.mem L (base_scale_input D z)⁻¹, eventually_all.2 fun j => R.mem L (z j), eventually_reduce_specialization R hCastEquiv,
    (eventually_all_finset coordMap).2 fun x a => (R.mem L x).and (eventually_reduce_specialization R (hT x (subset_span a))),
    eventually_all.2 fun x : m => (R.mem L x).and ((eventually_reduce_specialization R (hy x)).and ((eventually_all_finset gens).2 fun γ a => (R.mem L γ).and
      (eventually_reduce_mem_specialized_span R hEvalPairZero ((n1 x x.2).2 γ (subset_span a))))), mem_inf_of_left (eventually_ge_atTop (s * n + I.sup id)),
    mem_inf_of_right (mem_principal_self _)] with p hWeightedBound ⟨⟨o⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ bM bG hReduce15 hCorrespond tr fL hKFG3 mulHeight_le_exp hSecondMem5 hInvJacobianMem hMapMem14 hCastEquiv hDecomp41 em lp hp
  intro _ C c j r hRBound hStep γ hγ
  obtain ⟨D₁, f₁, d₁⟩ := fL
  obtain ⟨D₂, f₂, -⟩ := hKFG3
  have hReduceComp : base_scale_input D₁ (residueImage2 (W L p) ∘ z) = residueImage2 _ (base_scale_input D z) := by
    refine .trans ?_ (reduce_det2 fun a b => (d₁ a _ (hMapMem14 b)).1).symm
    exact congrArg Matrix.det (Matrix.ext fun a b => (d₁ a _ (hMapMem14 b)).2)
  rw [show residueImage2 (W L p) ∘ algebraMap K L ∘ v = o.β ∘ residueImage2 (W K p) ∘ v from funext fun j => (o.bounded_of_le9.2 _).symm] at f₁
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + n := by
    refine Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_left ?_ s0)
    have : r ≤ I.sup id := Finset.le_sup (f := id) hRBound
    have : s * n + I.sup id ≤ p := lp
    omega
  have sc := exists_rat_lift (i := i) (W ℚ p) (W K p) (W L p)
  obtain ⟨y₁, b⟩ : ∃ y, (traceAlong o.β (residueImage2 _ h ^ p * base_scale_input D₁ (residueImage2 (W L p) ∘ z) * γ), y) ∈ consistentBlockSum (residueImage2 (W K p) ∘ v) i := by
    rw [hReduceComp, show residueImage2 (W L p) h ^ p = (residueImage2 _ h ^ s) ^ j * residueImage2 _ h ^ (s * n + r) by
      rw [← pow_mul, ← pow_add, ← add_assoc, ← mul_add, ← hStep], mul_assoc (_ ^ j)]
    refine diagonal_equalizer_stable (k := upperThreshold (W ℚ p)) _ (fun c => (sc c).elim fun q e => ⟨_, e.2.2.2 _, fun x => (e.2.2.1 x).2⟩) (t := residueImage2 _ '' gens)
      (t' := residueImage2 _ '' t r) (m := residueImage2 _ '' m) ?_ ?_ j ?_
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, hMulLe63, e2⟩ := em ⟨x, a⟩
      refine ⟨⟨_, (tr.2 x e1).2.symm ▸ hMulLe63.2.2⟩, ?_⟩
      rintro _ ⟨γ, b, rfl⟩
      rw [← reduce_pow3 mulHeight_le_exp, ← reduce_mul4 (pow_mem mulHeight_le_exp s) (e2 γ b).1, ← reduce_mul4 (mul_mem (pow_mem mulHeight_le_exp s) (e2 γ b).1) e1]
      exact (e2 γ b).2
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e2⟩ := (hReduce15 r hRBound).2.2 x a
      rw [mul_right_comm, ← reduce_pow3 mulHeight_le_exp, ← reduce_mul4 (pow_mem mulHeight_le_exp _) e1, ← reduce_mul4 (mul_mem (pow_mem mulHeight_le_exp _) e1) hSecondMem5]
      exact e2
    · obtain ⟨b1, b2, -⟩ := hReduce15 r hRBound
      rwa [← bG.1, ← b1.1, ht, b2, ← mul_assoc, ← pow_add]
  obtain ⟨y₂, b⟩ := cartier_frame_trace_compat exists_cartier_operator segre_closed_of_polynomial_maps center2 hp o.β f₁ f₂ c (hReduceComp ▸ reduce_ne_zero_of_inv_mem hJ hSecondMem5 hInvJacobianMem) b
  obtain ⟨x, hXSpan, hXMemW, -, e, d⟩ : ∃ x ∈ span ℚ (coordMap : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ residueImage2 _ x = C γ ∧
      (residueImage2 _ κ * Algebra.trace _ _ (residueImage2 _ h * residueImage2 _ (base_scale_input D z) * C γ), residueImage2 _ (T x)) ∈ consistentBlockSum (residueImage2 (W K p) ∘ v) i := by
    refine span_induction (p := fun y _ => ∃ x ∈ span ℚ (coordMap : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ residueImage2 _ x = y ∧
      (residueImage2 _ κ * Algebra.trace _ _ (residueImage2 _ h * residueImage2 _ (base_scale_input D z) * y), residueImage2 _ (T x)) ∈ consistentBlockSum (residueImage2 (W K p) ∘ v) i) ?_
      ⟨0, zero_mem _, zero_mem _, by simp, reduce_zero3, by
        rw [mul_zero, map_zero, mul_zero, map_zero, reduce_zero3]; exact zero_mem _⟩ ?_ ?_ (bM.1.le (subset_span (hWeightedBound C c _ r hRBound hStep γ hγ)))
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, -, e2, hMulLe63⟩ := hDecomp41 x a
      have := tr.2 _ (mul_mem (mul_mem mulHeight_le_exp hSecondMem5) e1)
      refine ⟨x, subset_span a, e1, e2, rfl, ?_⟩
      rwa [← reduce_mul4 mulHeight_le_exp hSecondMem5, ← reduce_mul4 (mul_mem mulHeight_le_exp hSecondMem5) e1, this.2, ← reduce_mul4 hCastEquiv.1 this.1]
    · rintro _ _ - - ⟨x, a1, a2, a3, rfl, hModLt4⟩ ⟨x', b1, b2, hTxMemW, rfl, hXBound⟩
      refine ⟨x + x', add_mem a1 b1, add_mem a2 b2, map_add T x x' ▸ add_mem a3 hTxMemW, reduce_add4 a2 b2, ?_⟩
      rw [map_add, reduce_add4 a3 hTxMemW, mul_add, map_add, mul_add]
      exact add_mem hModLt4 hXBound
    · rintro c _ - ⟨x, a1, a2, a3, rfl, hModLt4⟩
      obtain ⟨q, hQNeZero, hQMem, e, b⟩ := sc c
      refine ⟨q • x, smul_mem _ q a1, ?_⟩
      rw [map_smul, Rat.smul_def, Rat.smul_def, reduce_mul4 hQMem a2, reduce_mul4 hQNeZero a3, mul_smul_comm, (e (_ * _)).2, map_smul, smul_eq_mul, mul_left_comm]
      exact ⟨mul_mem hQMem a2, mul_mem hQNeZero a3, (e _).1.symm, mul_mem (b _) hModLt4⟩
  rw [hReduceComp] at b
  obtain ⟨x', a1, a2, a3⟩ := (hCorrespond x hXSpan hXMemW).2 ((o.bounded_of_le9.2 _).symm.trans (by
    rw [snd_unique f₂.ind d (mul_mem hCastEquiv.2.2 b), reduce_zero3, zero_mul, map_zero]))
  exact ⟨x', ⟨a1, (map_eq_zero (algebraMap K L)).1 a2⟩, a3.trans e⟩

end DerivationHeights.Frame2.Construction22
theorem DerivationHeights.Frame2.val (reductionAxioms_holds : ReductionAxioms) (residue_degree_trace_compat : degreeTraceAndFrameReduction) (exists_cartier_operator : cartierOperatorExistence) (segre_closed_of_polynomial_maps : boundedHeightCoordinateReduction) (center2 : CartierNaturality) : DescendingChainBound := Construction22.val reductionAxioms_holds residue_degree_trace_compat exists_cartier_operator segre_closed_of_polynomial_maps center2
