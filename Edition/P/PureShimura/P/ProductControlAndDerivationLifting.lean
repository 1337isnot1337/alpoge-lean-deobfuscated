/- Reading edition
Shows that control assignments are stable under products of ring endomorphisms, that
commuting products land in a range, that chart witnesses compose, and assembles a
derivation-compatible field lifting statement.
-/

import P.PureShimura.P.PointDerivationsViaPartialDerivatives
import P.PureShimura.W.WeightTransferUnderControlMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open PureShimura2.MatrixGroup Matrix MvPowerSeries Finset
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p N N' : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {φ φ' : κ →+* κ}
  {x : T.X} {I : LayeredIndex m} {τ : T.R →ₐ[AlgNumbers] productCoeff T ℂ}
theorem control_assignment_list_prod (R : LevelFunction r) (L : List (κ →+* κ)) (h : ∀ φ ∈ L, AdditiveUnits r r φ p) : AdditiveUnits r r L.prod (p ^ L.length) := by
  induction L with
  | nil => exact ⟨fun j => weighted_of_homogeneous (m.hOneLeZ2 j), degree_one_iff_surjective.2 Function.surjective_id, Set.image_id _⟩
  | cons φ L ih =>
    have a := h φ (.head _)
    have b := ih fun φ k => h φ (.tail _ k)
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact ⟨fun j => weighted_map_of_control R a (b.1 j), filtrationScore_mul a.2.1 b.2.1, (Set.image_comp φ _ _).trans (by rw [b.2.2, a.2.2])⟩
theorem list_prod_mem_range_of_commute (L : List (κ →+* κ)) (h : ∀ a ∈ L, Commute a φ) (k : φ ∈ L) (y : κ) : L.prod y ∈ φ.range := by
  induction L with
  | nil => cases k
  | cons a L ih =>
    obtain rfl | k := List.mem_cons.1 k
    · exact ⟨_, rfl⟩
    obtain ⟨t, e⟩ := ih (fun b q => h b (.tail _ q)) k
    exact ⟨a t, (RingHom.congr_fun (h a (.head _)) t).symm.trans (congrArg a e)⟩
theorem chart_witness_trans {s s' g g'} {Φ Φ' : T.R ≃ₐ[AlgNumbers] T.R} (b : encodedChartWitness s g Φ) (b' : encodedChartWitness s' g' Φ') : encodedChartWitness (s' * s) (g' * g) (Φ'.trans Φ) :=
  fun x f => by rw [AlgEquiv.trans_apply, b, b', T.stabilizer_proj_eq_of_cond_indep, mul_smul, mul_smul]

theorem copyIndex (hInjective28 : GoodPointStatement) (G : TaggedIndex m V p) (R : LevelFunction r) (k : IsGoodPoint4 m V x I τ) : ∃ (L : Type) (_ : Field L) (η : productCoeff T V →+* L) (e : κ →+* L),
    (∀ F, η F = 0 → V.valuation (constantCoeff F).1 < 1) ∧ (∀ Φ φ, IsCongruenceCompatible Φ r r φ τ → ∃ σ : m.A V ⊤ →+* productCoeff T V,
      ∀ a, MvPowerSeries.map V.subtype (σ a) = τ (Φ a.1) ∧ e (φ (r a)) = η (σ a)) ∧ IsCongruenceCompatible .refl r r 1 τ ∧
    ∀ c D, V.valuation (T.ev x (logHeight2 m c I)) = 1 → right2 p r c I D → ∀ y F i, e y = η F → e (D i y) = η (pderiv i F) := by
  have i := (hInjective28 T m V p G x).2 I τ k
  obtain ⟨L, _, η, h1, h2⟩ := etaOfScale (Fin (T.n + 1)) V
  obtain ⟨σ, s⟩ := lift ((τ : T.R →+* productCoeff T ℂ).comp (m.A V ⊤).subtype) fun a => (i a).1
  obtain ⟨e, he⟩ := kerFixedField R (η.comp σ) fun a => (h1 _).trans (s a ▸ (i a).2)
  replace he : ∀ a, e (r a) = η (σ a) := he
  refine ⟨L, _, η, e, fun F z => (h1 F).1 z 0, fun Φ φ c => (lift (((τ : T.R →+* productCoeff T ℂ).comp (Φ : T.R →+* T.R)).comp
    (m.A V ⊤).subtype) fun a => (c a).1).imp fun σ' s' a => ⟨s' a, ?_⟩, fun a => ⟨(i a).1, fun b b' q => (i (a * b' - b)).2.2
      ((R.1 _).1 (by rw [map_sub, map_mul, ← q]; exact sub_self _))⟩, fun c D u d y F j q => ?_⟩
  · obtain ⟨b, b', z, q⟩ := rescaleUnit R (φ (r a))
    refine mul_right_cancel₀ ((map_ne_zero e).2 z) ?_
    rw [← map_mul, q, he, he, ← map_mul, eq_comm, ← sub_eq_zero, ← map_sub, h1, map_sub, map_mul, s, s, s']
    simpa using (c a).2 b b' q
  have hDerivEval : ∀ a, e (D j (r a)) = η (pderiv j (σ a)) := fun a => by
    obtain ⟨N, b, q, q'⟩ := d.reg j a ⟨_, monomial_mem3 G c I⟩ rfl
    refine mul_left_cancel₀ (pow_ne_zero N ((map_ne_zero e).2 fun z => (val_ev_lt_one_of_mem_ideal k.1.1 ((R.1 ⟨_, monomial_mem3 G c I⟩).1 z)).ne u)) ?_
    rw [← map_pow, ← map_mul, q, map_pow, he, he, ← map_pow, ← map_mul]
    exact congrArg η (map_subtype_injective2 V (by rw [map_mul, map_pow, ← pderiv_map3, s, s, s, ← coeff_deriv_eq_pderiv]; exact (q' x τ (hNonzero u).1 k.2.2).symm))
  obtain ⟨a, b, z, t⟩ := rescaleUnit R y
  have := h2 j (F * σ b - σ a) (by rw [map_sub, map_mul, ← q, ← he, ← he, ← map_mul, t, sub_self])
  simp only [map_sub, map_add, map_mul, Derivation.leibniz, smul_eq_mul, ← hDerivEval, ← he, ← q, ← t] at this
  exact mul_left_cancel₀ ((map_ne_zero e).2 z) (by linear_combination -this)

theorem derivation_lift_of_inputs (hInjective28 : GoodPointStatement) (cm : HolomorphicCoordinateHeightComparison) (hBranch7 : exists_dual_derivation_frame) : frobenius_product_commutes_and_bounds := by
  rintro T m - V p κ - _ - r - G - R - can x s δ Φ φ ⟨pf, ⟨pt, fx⟩, v, l, ⟨v1, v2⟩, tg⟩
  obtain ⟨I, τ, k⟩ := (hInjective28 T m V p G x).1 pt
  obtain ⟨L, _, η, e, h1, h2, h3, h4⟩ := copyIndex hInjective28 G R k
  have c : ∀ j, IsCongruenceCompatible (Φ j) r r (φ j) τ := fun j => (pf j).reg 1 (one_mem _) 1 (one_mem _) _ x I τ (by simpa using (pf j).pb) k
    (by simpa [fx] using pt)
  have co : ∀ i j, Commute (φ i) (φ j) := fun i j => RingHom.ext fun y => by
    have a := fun i j => h2 _ _ (cm T m m V p κ κ r r G G R R m κ r _ _ _ _ x I τ _ _ I τ (pf i).pb k (c i) ((fx i).1.symm ▸ k) (c j))
    obtain ⟨⟨σ, a1⟩, σ', a2⟩ := a i j, a j i
    have : ∀ a, φ i (φ j (r a)) = φ j (φ i (r a)) := fun a => e.injective ((a1 a).2.trans (.trans (congrArg η (map_subtype_injective2 V (by
      rw [(a1 a).1, (a2 a).1]
      exact congrArg τ (eq_of_agree_on_eigenvectors fun x => by
        rw [chart_witness_trans (pf i).pb (pf j).pb, chart_witness_trans (pf j).pb (pf i).pb, mul_comm, ((fx j).2 i).eq])))) (a2 a).2.symm))
    obtain ⟨a, b, rfl⟩ := R.2 y
    simp only [RingHom.mul_def, RingHom.comp_apply, map_div₀, this]
  have hgZero2 := control_assignment_list_prod R (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun j => (pf j).hgZero2)
  rw [List.length_ofFn] at hgZero2
  refine ⟨co, hgZero2, fun j₁ j₂ => ?_⟩
  have d0 : iteratedPderiv4 r 0 _ := weighted_map_of_control R hgZero2 (weighted_div (weighted_of_homogeneous (a := intCastMatrixHom m V j₁) (m.hOneLeZ2 _)) (weighted_of_homogeneous (a := intCastMatrixHom m V j₂) (m.hOneLeZ2 _)))
  have hOfFnAtIndex := fun j => list_prod_mem_range_of_commute (.ofFn φ) (List.forall_mem_ofFn_iff.2 fun i => co i j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    (r (intCastMatrixHom m V j₁) / r (intCastMatrixHom m V j₂))
  generalize (List.ofFn φ).prod _ = y at d0 hOfFnAtIndex
  obtain ⟨-, ⟨c₀, hc, u⟩, t⟩ := k
  obtain ⟨D, d⟩ := hBranch7 T m m V p κ κ r r G G R R can c₀ hc I ⟨_, monomial_mem3 G c₀ I⟩ rfl fun z => (val_ev_lt_one_of_mem_ideal pt.1 ((R.1 _).1 z)).ne u
  have := charP_residue G R
  have := Fact.mk G.1
  choose σ s1 using fun j => h2 _ _ (c j)
  obtain ⟨σ₀, s0⟩ := h2 _ _ h3
  have mp : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Fin T.n → SquareMatrix (T.n + 1) A) (w : Fin (T.n + 1) → A),
      f (∑ j, adjugate (M j) + vecMulVec (Pi.single 0 1) w).det = (∑ j, adjugate (of fun i b => f (M j i b)) +
        vecMulVec (Pi.single 0 1) fun i => f (w i)).det := fun f M w => by
    rw [f.map_det, map_add, map_sum]
    exact congrArg det (congrArg₂ _ (sum_congr rfl fun j _ => f.map_adjugate _) (Matrix.ext fun i b => by
      simp [vecMulVec_apply, Pi.single_apply, apply_ite f]))
  refine (d.ker y).1 (congrFun (eq_zero_of_mulVec_eq_zero (M := ∑ j, adjugate (of fun i b => D i (φ j (r (intCastMatrixHom m V (I b))))) +
    vecMulVec (Pi.single 0 1) fun i => r (intCastMatrixHom m V (I i))) (fun z => ?_) ?_))
  · have hPointComp := (valuation_eq_one_of_mul2 (pt.1 _) (m.ev_mem_of_coords_mem pt.1 _ (jacobian_mem_coordAlgebra G I)) (valuation_eq_one_of_mul2 (m.ev_mem_of_coords_mem pt.1 _ (m.monomial_mem2 V (K := ⊤) c₀))
      (mul_mem (pt.1 (I 0)) (m.ev_mem_of_coords_mem pt.1 _ (jacobian_mem_coordAlgebra G I))) (by rwa [← map_mul, ← map_mul])).2).1
    have hVExpansion : ∀ i f, v i f = ∑ b, v i (m.z (I b)) * constantCoeff (pderiv b (τ f)) := fun i => derivation_eq_sum_partials3 G hc (hNonzero u).1 t (v i).toAddMonoidHom (v1 i) fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (map_smul (v i) a 1).trans (smul_eq_zero_of_right _ (by simpa using v1 i 1 1))
    have hAuxFormula := fun f => ev_eq_sum_partial_derivative_expansion G hc (hNonzero u).1 t (f := f)
    refine (h1 (∑ j, adjugate (of fun i b => pderiv i (σ j (intCastMatrixHom m V (I b)))) + vecMulVec (Pi.single 0 1) fun i => σ₀ (intCastMatrixHom m V (I i))).det
      (by rw [← map_zero e, ← z, mp, mp]; simp only [of_apply, h4 _ _ u d _ _ _ (s1 _ _).2, ← (s0 _).2]; rfl)).ne
      ((congrArg _ (mp (V.subtype.comp constantCoeff) _ _)).trans ?_)
    simp only [RingHom.comp_apply, ← constantCoeff_map, of_apply, ← pderiv_map3, (s1 _ _).1, (s0 _).1, t.1]
    refine valuation_det_adjugate_sum_eq_one (P := of (Fin.cons (fun b => T.ev x (m.z (I b))) fun i b => v i (m.z (I b)))) (l := fun j => Fin.cons 1 (l j))
      (fun z => ?_) hPointComp (fun j => Matrix.ext fun i b => ?_) (fun j i => i.cases (fun _ => map_one _) fun i n =>
        (tg j i).2.trans (if_neg fun q => n (congrArg _ q))) fun j => ((tg j j).2.trans (if_pos rfl)).trans_lt (valuation_prime_lt_one2 G)
    · obtain ⟨w, hWNeZero, q⟩ := exists_vecMul_eq_zero_iff.2 z
      replace q : ∀ b, w 0 * T.ev x (m.z (I b)) + ∑ i : Fin T.n, w i.succ * v i (m.z (I b)) = 0 := fun b =>
        (Fin.sum_univ_succ _).symm.trans (congrFun q b)
      have := congrFun (v2 (w 0) (fun i => w i.succ) fun j => by
        rw [hAuxFormula _ (m.hOneLeZ2 j), sum_congr rfl fun i _ => congrArg (w i.succ * ·) (hVExpansion i _)]
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [sum_comm, ← sum_add_distrib]
        exact sum_eq_zero fun b _ => by rw [← sum_mul, ← add_mul]; exact mul_eq_zero_of_left (q b) _)
      exact hWNeZero (funext (Fin.cases (by simpa [this, (valuation_eq_one_iff6.1 hPointComp).1] using q 0) this))
    rw [diagonal_mul, mul_apply]
    refine i.cases ((hAuxFormula _ fun t x => ?_).symm.trans (((pf j).pb x _).trans (by rw [(fx j).1]; exact (one_mul _).symm)))
      fun i => (hVExpansion i _).symm.trans ((tg j i).1 _)
    simp only [(pf j).pb _, T.stabilizer_proj_eq_of_cond_indep, smul_comm (s j) t]
    exact m.hOneLeZ2 _ t _
  rw [add_mulVec, sum_mulVec, vecMulVec_mulVec, dotProduct, d.eulerDerivation3 0 y d0, sum_eq_zero fun j _ => ?_]
  · simp
  obtain ⟨w, rfl⟩ := hOfFnAtIndex j
  obtain ⟨θ, hThetaSpec⟩ := exists_nonzero_derivation_of_pow_mem (pf j).hgZero2.2.1 (pf j).ins.1 (pf j).ins.2
  have sp := d.span κ (.id κ) θ.toLinearMap.toAddMonoidHom θ.leibniz
  rw [show (fun i => D i (φ j w)) = (of fun i b => D i (φ j (r (intCastMatrixHom m V (I b))))) *ᵥ fun b => φ j (D b w) from funext fun i =>
    d.span κ (φ j) ((D i).toLinearMap.toAddMonoidHom.comp (φ j).toAddMonoidHom) (fun a b => (congrArg (D i) (map_mul (φ j) a b)).trans
      ((D i).leibniz _ _)) w, mulVec_mulVec, adjugate_mul, show (of fun i b => D i (φ j (r (intCastMatrixHom m V (I b))))).det = 0 from
    exists_vecMul_eq_zero_iff.1 ⟨fun i => θ (r (intCastMatrixHom m V (I i))), fun z =>
    hThetaSpec (Derivation.ext fun y => (sp y).trans (sum_eq_zero fun i _ => mul_eq_zero_of_left (congrFun z i) _)),
    funext fun b => (sp _).symm.trans (θ.map_algebraMap ⟨_, _, rfl⟩)⟩, zero_smul, zero_mulVec]

theorem energy (hInjective28 : GoodPointStatement) (cm : HolomorphicCoordinateHeightComparison) (dp : frobenius_product_commutes_and_bounds) (hFiniteness3 : TranscendenceStatement) : RetractionForLocalCharts := by
  rintro T m - V p κ - _ - r - G - R - can cp x s δ Φ φ F d D S hData hD it hS j l
  obtain ⟨-, g, H⟩ := dp T m m V p κ κ r r G G R R can x s δ Φ φ F
  obtain ⟨χ, c1, c2, hChiSpec, -⟩ := hFiniteness3 T m m V p κ κ r r G G R R can cp cp _ g H
  choose P hMulBound6 BinaryPolynomial2 using fun j => hD _ (c1.1 j) (hChiSpec j)
  by_cases z : r (intCastMatrixHom m V l) = 0
  · simp [z, G.1.ne_zero]
  have q := c2 _ (weighted_div (weighted_of_homogeneous (a := intCastMatrixHom m V j) (m.hOneLeZ2 _)) (weighted_of_homogeneous (a := intCastMatrixHom m V l) (m.hOneLeZ2 _)))
  have z' := (map_ne_zero χ).2 z
  have := (R.1 _).2 (it (P j * intCastMatrixHom m V l - P l * intCastMatrixHom m V j) (fun t y => by
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, map_sub, map_mul, hMulBound6 _ t y, intCastMatrixHom, ev_smul_coord2]; ring) fun y hy => by
      obtain ⟨pt, hPointSpec, monoElt⟩ := hS y hy
      obtain ⟨I, τ, k⟩ := (hInjective28 T m V p G y).1 pt
      obtain ⟨L, _, η, e, h1, h2, h3, -⟩ := copyIndex hInjective28 G R k
      obtain ⟨Ξ, x1, hXiPreservesEval⟩ : ∃ Ξ, IsCongruenceCompatible Ξ r r (List.ofFn φ).prod τ ∧ ∀ f, T.ev y (Ξ f) = T.ev y f := by
        have : ∀ a ∈ List.ofFn φ, ∃ s g Ξ, encodedChartWitness s g Ξ ∧ s • g • y = y ∧ IsCongruenceCompatible Ξ r r a τ := List.forall_mem_ofFn_iff.2 fun j => by
          obtain ⟨γ, a, γ', a', b⟩ := monoElt j
          have : encodedChartWitness (s j) (γ' * δ j * γ) (((T.ρ γ'⁻¹).trans (Φ j)).trans (T.ρ γ⁻¹)) := fun x f => by
            rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ev_rho, (F.pf j).pb, ev_rho, inv_inv, inv_inv, T.stabilizer_proj_eq_of_cond_indep, mul_smul, mul_smul]
          exact ⟨_, _, _, this, b, (F.pf j).reg γ a γ' a' _ y I τ this k (b.symm ▸ pt)⟩
        generalize List.ofFn φ = L at this
        induction L with
        | nil => exact ⟨.refl, h3, fun _ => rfl⟩
        | cons a L ih =>
          obtain ⟨⟨s, g, Ξ, hHeadSizeBound, hHeadCapacity, hHeadIndexBound⟩, tailConstruction, hTailCostBound, hTailSizeBound⟩ := this a (.head _), ih fun a k => this a (.tail _ k)
          exact ⟨_, cm T m m V p κ κ r r G G R R m κ r _ _ _ _ y I τ _ _ I τ hHeadSizeBound k hHeadIndexBound (hHeadCapacity.symm ▸ k) hTailCostBound, fun f => by
            rw [AlgEquiv.trans_apply, hHeadSizeBound, hHeadCapacity, hTailSizeBound]⟩
      obtain ⟨⟨σ, s1⟩, σ₀, s0⟩ := h2 _ _ x1, h2 _ _ h3
      let ε := (IsLocalRing.residue V).comp ((constantCoeff (σ := Fin (T.n + 1))).comp σ₀)
      have e0 : ∀ a, (constantCoeff (σ₀ a)).1 = T.ev y a.1 := fun a => (congrArg constantCoeff (s0 a).1).trans (k.2.2.1 _)
      have e1 : ∀ a, constantCoeff (σ a) = constantCoeff (σ₀ a) := fun a => Subtype.ext
        ((congrArg constantCoeff (s1 a).1).trans ((k.2.2.1 _).trans ((hXiPreservesEval _).trans (e0 a).symm)))
      have e2 : ∀ a, ε a = 0 ↔ V.valuation (T.ev y a.1) < 1 := fun a => e0 a ▸ residue_eq_zero_iff8 _
      have hEpsilonPow : ∀ i, ε (intCastMatrixHom m V i) ^ p = ε (intCastMatrixHom m V i) := fun i => by
        rw [← sub_eq_zero, ← map_pow, ← map_sub, e2]; simpa [intCastMatrixHom] using hPointSpec i
      have a := (residue_eq_zero_iff8 _).2 (h1 (σ₀ (P j) ^ p * σ (intCastMatrixHom m V l) - σ₀ (P l) ^ p * σ (intCastMatrixHom m V j)) (by
        rw [map_div₀, map_div₀, div_pow, div_eq_div_iff (pow_ne_zero p z') ((map_ne_zero _).2 z)] at q
        simp only [map_sub, map_mul, map_pow, ← (s0 _).2, ← (s1 _).2, RingHom.one_def, RingHom.id_apply, ← BinaryPolynomial2]
        linear_combination e (r D) ^ p * (by simpa only [map_mul, map_pow] using congrArg e q :
          e (χ (r (intCastMatrixHom m V j))) ^ p * _ = _ * e (χ (r (intCastMatrixHom m V l))) ^ p)))
      have := Fact.mk G.1
      have := residue_eq_zero_iff10 G.1 (valuation_prime_lt_one2 G)
      rw [← e2, ← pow_eq_zero_iff G.1.ne_zero, map_sub, map_mul, map_mul, sub_pow_char, mul_pow, mul_pow, hEpsilonPow, hEpsilonPow]
      simp only [map_sub, map_mul, map_pow, e1] at a
      exact a)
  rw [map_sub, map_mul, map_mul, ← BinaryPolynomial2, ← BinaryPolynomial2, sub_eq_zero, mul_assoc, mul_assoc, mul_right_inj' hData, mul_comm _ (r (intCastMatrixHom m V j)),
    ← div_eq_div_iff z' z] at this
  rw [← q, map_div₀, this]

end PureShimura2.ModPFrobenius.P
