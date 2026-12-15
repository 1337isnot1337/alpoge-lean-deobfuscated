/- Reading edition
Develops valuation-ring facts over a transcendence basis, showing units have valuation
one, polynomial values obey degree bounds, derivations preserve integrality, and conjugate
products express the minimal polynomial derivative.
-/

import P.Siegel.F.FirstVariableSpecializationResidues

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem valuation_eq_one_of_mem_of_inv_mem15 {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem valuation_eval_le_pow_totalDegree {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (hIndexJ : J.totalDegree ≤ C) :
    V.valuation (intPolyEval x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [eval_hom_apply, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (valuation_intCast_le_one10 _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans hIndexJ)

def CorrespondenceActsOnThetaBases (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem derivation_eval_mem_of_gens_mem {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (polyEval2 T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [derivation_ratCast_eq_zero2]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (polyEval_mem_of_gens_mem V h1 h2 p) (by simpa using h3 i)) (mul_mem (polyEval_mem_of_gens_mem V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (baseKernel T) L]

theorem CorrespondenceActsOnThetaBases.isAut_unipotent_real {w a : L} (hw : w ∈ baseKernel T) (h : CorrespondenceActsOnThetaBases T w a) (g : L ≃ₐ[baseKernel T] L) : CorrespondenceActsOnThetaBases T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => comap_mem g (var_mem_adjoin T i) (h1 i))
    (fun q => comap_mem g (SubfieldClass.ratCast_mem _ q) (h2 q)) (comap_mem g (inv_mem hw) h3))

theorem aeval_derivative_minpoly_eq_prod {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := normal_of_alg_closure (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem CorrespondenceActsOnThetaBases.shiftDerivation (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ integralHull T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {rangeSubfield2 : IntermediateField (baseKernel T) L} [FiniteDimensional (baseKernel T) rangeSubfield2] (hS : SeparatedByPoints T rangeSubfield2 (polyEval2 T W))
    (a : rangeSubfield2) (ha : CorrespondenceActsOnThetaBases T (polyEval2 T W) a) : CorrespondenceActsOnThetaBases T (polyEval2 T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := hasSmallQuotient_of_inversions (y := T) hT fun _ => .inl rfl
  have hw : polyEval2 T W ∈ baseKernel T := polyEval_mem_of_gens_mem _ (var_mem_adjoin T) (SubfieldClass.ratCast_mem _) W
  have u := valuation_eq_one_of_mem_of_inv_mem15 (hF.discriminant_ne_zero_of_adjoint hW) (polyEval_mem_of_gens_mem V h1 h2 W) h3
  have disjoint_center := derivation_eval_mem_of_gens_mem δ h1 h2 fun i => mem_integral_hull_iff.1 (hδ i) V h1
  have hDeltaMem : ∀ c : baseKernel T, CorrespondenceActsOnThetaBases T (polyEval2 T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear isUnit_natCast_mvPolynomial (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := exists_valuation_over_prime _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.isAut_unipotent_real hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.scaleParameter d, inv_one]
    obtain ⟨x, hx⟩ := hF.exists_preimage_of_isIntegral (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = polyEval2 T W ^ m * (c : L) at hx
    have := sub_mem (disjoint_center x) (mul_mem (hc V h1 h2 h3) (disjoint_center (W ^ m)))
    rw [hx, δ.leibniz, map_pow (polyEval2 T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact mem_of_unit_mul_mem4 (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : rangeSubfield2, CorrespondenceActsOnThetaBases T (polyEval2 T W) b → (∀ ι ∈ Finset.univ.erase rangeSubfield2.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := aeval_derivative_minpoly_eq_prod (K := baseKernel T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (baseKernel T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (project2 rangeSubfield2 g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, derivation_eq_of_minpoly (K := baseKernel T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact valuation_poly_sum_le_one _ (fun c => δ (algebraMap (baseKernel T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (hDeltaMem _ fun V' a1 a2 a3 => minpoly_coeff_mem2 V'.toSubring (fun g => hb.isAut_unipotent_real hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : rangeSubfield2) (m : ℕ), CorrespondenceActsOnThetaBases T (polyEval2 T W) x → CorrespondenceActsOnThetaBases T (polyEval2 T W) y → CorrespondenceActsOnThetaBases T (polyEval2 T W) (x - m * y : rangeSubfield2) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, hyVal, y2⟩ := trivial_of_quartic_vanish (v := V.valuation) (fun m hm => valuation_eq_one_of_mem_of_inv_mem15 (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : rangeSubfield2 => CorrespondenceActsOnThetaBases T (polyEval2 T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : rangeSubfield2 →ₐ[baseKernel T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := exists_algEquiv_extending rangeSubfield2 ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.isAut_unipotent_real hw g V h1 h2 h3)))
    (Finset.univ.erase rangeSubfield2.val) fun ι hι => by
      obtain ⟨b, b1, hbProp⟩ := hS V h1 h2 u rangeSubfield2.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => mem_rational_hull_iff.1 b1 V' a1 a2, hbProp⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy hyVal))
  simpa using this

theorem Over.derivation_valuation_le (hT : AlgebraicIndependent ℚ T) (hO : Over (intPolyEval T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : baseKernel T, ∃ c, δ (algebraMap (baseKernel T) L b) = algebraMap (baseKernel T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.zpow_pow_eq_one hT
  have hκ := has_small_quotient_adjoin (algebraicIndependent_tail hT)
  have hF := h.rescaleUnit hκ h.lt (var_mem_adjoin T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have disjoint_center := derivation_poly_ext_eval δ (fun x => derivation_tail_field_eq_zero δ d1 (hκ.k x)) d0
  have hL := (discrete_of_over_var hT hO).derivation_valuation_le δ (hX.valuation_derivation_le_of_over hF prime_X δ (fun x => disjoint_center x ▸ (hX _).1) (by rw [poly_ext_eval_X, d0]))
  exact ⟨hF.shiftDerivation δ fun x => ⟨_, disjoint_center x⟩, hL, fun a => derivation_valuation_lt_one_of_le δ (discrete_of_over_var hT hO).nat hL
    (hX.derivation_valuation_lt_one hF prime_X δ fun x => disjoint_center x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem minpoly_natDegree_le_finrank2 {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (baseKernel T) L] in
theorem filtrationScore_le_genericInner {rangeSubfield2 : IntermediateField (baseKernel T) L} [FiniteDimensional (baseKernel T) rangeSubfield2] {a : L} (ha : a ∈ rangeSubfield2) :
    indexWeight T a ≤ Module.finrank (baseKernel T) rangeSubfield2 := minpoly_natDegree_le_finrank2 ha

theorem exists_kernel_factorization (ext : ResiduePowerLifting) (refl : InverseVariableReflection) (h4 : HeightBoundStatement4) (h6 : EqualizerValuationBound) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {rangeSubfield2 : IntermediateField (baseKernel T) L} [FiniteDimensional (baseKernel T) rangeSubfield2] {N C : ℕ}
    (hN : Module.finrank (baseKernel T) rangeSubfield2 = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (hIndexJ : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : SeparatedByPoints T rangeSubfield2 (T 0 * intPolyEval T J)) (hO : Over (intPolyEval T) (MvPolynomial.X 0) O)
    {B : Finset (rangeSubfield2 →ₐ[baseKernel T] L)} (hB : IsSaturated2 O B) (g : (rangeSubfield2 →ₐ[baseKernel T] L) → L ≃ₐ[baseKernel T] L) (hg : ∀ ι (a : rangeSubfield2), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (degreeBound23 : f ∈ rangeSubfield2) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (exists_injective_family_of_distinct_fibers : 1 ≤ B₀) (b1 : 1 ≤ B₁)
    (hf : diagonalEqualizer T f D B₀) (hΔ : diagonalEqualizer T (T 0 ^ e * intPolyEval T Δ * productOperator δ (logBalancedWordCount N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (productOperator δ (logBalancedWordCount N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      polyEval2 (tailCoords2 T) G = intPolyEval (tailCoords2 T) (hK6 n J) ^ k * c ∧ HasPermutationExpansion F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      intPolyEval (tailCoords2 T) F = intPolyEval (tailCoords2 T) (hK6 n Δ) * c := by
  classical
  have h := hO.zpow_pow_eq_one hT.1
  have d := discrete_of_over_var hT.1 hO
  have hy := algebraicIndependent_tail hT.1
  have hκ := has_small_quotient_adjoin hy
  obtain ⟨hK, hL, hL'⟩ := hO.derivation_valuation_le δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ rangeSubfield2 → e * δ a - m * a ∈ rangeSubfield2 := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (derivation_mem_intermediateField δ hK rangeSubfield2 ha)) (mul_mem (natCast_mem _ m) ha)
  have hTMemField : ∀ i, T i ∈ rangeSubfield2 := fun i => rangeSubfield2.algebraMap_mem ⟨T i, var_mem_adjoin T i⟩
  set x := productOperator δ (logBalancedWordCount N k) f with hx
  have hxMem : x ∈ rangeSubfield2 := diff_op_induction δ _ st _ degreeBound23
  have hValBound : ∀ g : L ≃ₐ[baseKernel T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← diff_op_comm_alg_equiv δ g (derivation_commutes_algEquiv δ hK g)]
    refine d.valuation_operator_le_pow δ d0 hL hL' (fun a => ∃ b ∈ rangeSubfield2, a = g b) ?_ ?_ k ⟨f, degreeBound23, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.integralHull (hf.isAut_unipotent_real g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [derivation_commutes_algEquiv δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact filtrationScore_le_genericInner hb
  have hGalDiv : ∀ g : L ≃ₐ[baseKernel T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, alg_equiv_fixes_var]
  have hGalMem : ∀ g : L ≃ₐ[baseKernel T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (hValBound g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have hAMem : A ∈ O := sum_mem fun ι _ => hGalMem _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ baseKernel (tailCoords2 T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.embed2 hB 1 ⟨_, div_mem hxMem (pow_mem (hTMemField 0) k)⟩ fun σ => by rw [← hg, hGalDiv]; exact hGalMem _
    simp only [← hg, hGalDiv, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.exists_tail_residue_approx hκ b (by simpa using sub_mem hAMem ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have hJNeZero : J ≠ 0 := by rintro rfl; exact hIndexJ (dvd_zero _)
  have jJ : intPolyEval T J ≠ 0 := (has_small_quotient_adjoin hT.1).discriminant_ne_zero_of_adjoint hJNeZero
  have liftCondition2 : intPolyEval T J ∈ baseKernel T := aeval_mem _ (var_mem_adjoin T) J
  have hTx : CorrespondenceActsOnThetaBases T (T 0 * intPolyEval T J) x := by
    have e : T 0 * intPolyEval T J = polyEval2 T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [rat_poly_eval_eq_aeval, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, eval_hom_apply]
    have hMapNeZero : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (diff_op_induction δ (fun a => a ∈ rangeSubfield2 ∧ CorrespondenceActsOnThetaBases T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨degreeBound23, fun V a1 _ _ => mem_integral_hull_iff.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (CorrespondenceActsOnThetaBases.shiftDerivation δ hT.1 (fun i => ?_) hMapNeZero hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact var_mem_integral_hull T 0
    · rw [d1 i hi]; exact zero_mem _
  have hKappaRes := hκ.discriminant_ne_zero_of_adjoint (specialize_first_ne_zero hIndexJ)
  have hAllMem : ∀ V : ValuationSubring L, (∀ x, polyEval2 (tailCoords2 T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.exists_preimage_pow_mul δ (hasSmallQuotient_of_inversions (y := tailCoords2 T) hy fun _ => .inl rfl) isUnit_natCast_mvPolynomial d0 d1 liftCondition2 (hκ.k _) hKappaRes (hO.residue_eq_zero_iff10 J)
    (fun V a1 a2 => aeval_mem V (hAllMem V a1 a2) J) (fun V a1 a2 => mem_integral_hull_iff.1 hf.1 V (hAllMem V a1 a2)) (logBalancedWordCount N k) k
    (fun V a1 a2 a3 => hTx V (hAllMem V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) hValBound B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (tailCoords2 T) hy
  set p := ∏ i, (tailCoords2 T i)⁻¹ with hp
  have hpMem : p ∈ baseKernel (tailCoords2 T) := prod_mem fun i _ => inv_mem (var_mem_adjoin _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p hpMem p0
  have gp : ∀ (g : L ≃ₐ[baseKernel T] L), g (productOperator δ (logBalancedWordCount N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, hkLeM2 T hpMem⟩
    rw [diff_op_const_mul δ (derivation_tail_field_eq_zero δ d1 (pow_mem hpMem D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, polyEval2 (fun i => (tailCoords2 T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ intPolyEval T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (tailCoords2 T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have hpMemV : p ∈ V := prod_mem fun i _ => a3 i
    have hTMulMem : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 hpMemV) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 hpMemV)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (hTMulMem i)
    have hMulPowMem : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨hpMemV, hTMulMem, hMulPowMem _ _ (valuation_eval_le_pow_totalDegree g1 g2 hC), mul_comm f _ ▸ hMulPowMem _ _ ((h6 _ L T hT f D B₀ exists_injective_family_of_distinct_fibers).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.exists_preimage_pow_mul δ (hasSmallQuotient_of_inversions (y := tailCoords2 T) r1 fun _ => .inr rfl) isUnit_natCast_mvPolynomial d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem liftCondition2 (pow_mem (hkLeM2 T hpMem) (C + 1))) (mul_mem (hκ.k (hK6 n J)) (pow_mem hpMem (C + 1)))
    (mul_ne_zero hKappaRes (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.residue_eq_zero_iff10 J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (logBalancedWordCount N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨hFirstMem, hSecondMem, hThirdMem, -⟩ := inf V a1 a2
      have z0 := h.ne
      have hInvMem : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 hThirdMem) a3 using 1; field_simp; ring
      rw [diff_op_const_mul δ (derivation_tail_field_eq_zero δ d1 (pow_mem hpMem D))]
      refine mul_mem (pow_mem hFirstMem D) (hTx V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (hSecondMem i) hInvMem
      · convert mul_mem (pow_mem hFirstMem (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact hValBound g) B g (mul_mem (pow_mem hpMem D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have hDegEq := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← rat_poly_eval_eq_aeval, ← rat_poly_eval_eq_aeval, hG, hG']; ring⟩
  have hPowMulEq : T 0 ^ (e + k) * (intPolyEval T Δ * (x / T 0 ^ k)) = T 0 ^ e * intPolyEval T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[baseKernel T] L, g (intPolyEval T Δ * (x / T 0 ^ k)) = intPolyEval T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, hGalDiv, (has_small_quotient_adjoin hT.1).isAut_unipotent_real]
  have hMemRing : intPolyEval T Δ * (x / T 0 ^ k) ∈ integralHull T := mem_integral_hull_iff_integral.2 ((has_small_quotient_adjoin hT.1).integral_of_monic_relation (MvPolynomial.X 0) (e + k)
    (by rw [← mem_integral_hull_iff_integral, eval_hom_apply, MvPolynomial.aeval_X, hPowMulEq]; exact hΔ.1) fun π hπ hPiCond =>
      ⟨O, hO.of_dvd5 MvPolynomial.X_prime hπ hPiCond, fun g => ga g ▸ mul_mem (hO Δ).1 (hGalMem g)⟩)
  have dl := (filtrationScore_le_genericInner (mul_mem (aeval_mem rangeSubfield2 hTMemField Δ) (div_mem hxMem (pow_mem (hTMemField 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ b1).2.2 0 (e + k) hMemRing (hPowMulEq ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have hCardBLeN : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (baseKernel T) rangeSubfield2 L).trans hN)
  have s2 := (diagonalEqualizer.sum2 B fun ι _ => s1.isAut_unipotent_real (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCardBLeN) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have hValLtOne : O.valuation (intPolyEval T Δ * A - intPolyEval (tailCoords2 T) (hK6 n Δ) * c) < 1 := by
    rw [show intPolyEval T Δ * A - intPolyEval (tailCoords2 T) (hK6 n Δ) * c = (intPolyEval T Δ - intPolyEval (tailCoords2 T) (hK6 n Δ)) * A + intPolyEval (tailCoords2 T) (hK6 n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hAMem)) (hO.residue_eq_zero_iff10 Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.mem_hom_iff_intertwines (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.exists_preimage_of_integral_residue hκ h.lt ((mem_all_valuation_iff_integral _).2 fun V hV => mem_integral_hull_iff.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) hValLtOne
  exact ⟨c, G, F, l, hDegEq, hG, h.tagCoordMap ext hT.1 s2 (hF ▸ hValLtOne), hF⟩

end Siegel2.FrobeniusProjectiveFiltration
