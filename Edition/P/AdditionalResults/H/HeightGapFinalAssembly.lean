/- Reading edition
Combines an imported input with an equation height bound by constructing a generic point
in a field extension, yielding the packaged height gap statement.
-/

import P.AdditionalResults.H.HomogeneousSpanPowersAndDefectIdeals
import P.AdditionalResults.L.LinearMapHeightComparisons
set_option autoImplicit false

namespace ValuationHeights3.HeightGapAssembly
open MvPolynomial IntermediateField BoundContext BoundContext.Generation2 ArithmeticBackground DerivationHeights DerivationHeights.MinpolyAux SupplementaryConsequences
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem norm2 (aeval_derivative_mul_mem_adjoin : HomogeneousConductorExists) (cut : EquationHeightBound) : GaloisEquivThetaRatios := fun M κ δ D k G ok G' hG => by
  obtain ⟨L, _, _, x, hx, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra Qbar L) (x : Fin (M + 1) → L),
      defectIdeal Qbar x = D.I ∧ Top Qbar x := by
    obtain ⟨L, _, _, x, hx, -⟩ := exists_limit_of_approx D.I D.prime
    exact ⟨_, _, _, _, vanishingIdeal_up_eq.trans hx, top_up⟩
  obtain ⟨e, he, Δ, hDeltaSpec, hΔ, cn⟩ := aeval_derivative_mul_mem_adjoin M κ δ D k G ok
  replace cn : ∀ a ∈ B Qbar x 1, ∃ A : FinSuccPolynomial M Qbar, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A := fun a ha =>
    cn L x a hx ((top_iff_adjoin_eq_top.1 h).ge mem_top) fun O hO => (ha O hO).trans_eq (pow_one _)
  have two := D.two
  have le := ok.le
  have n1 : k + k ≤ G := le_trans (boostedConfig 1 0 ((Le.pairSub (le_tower3 0)).add (Le.pairSub (le_tower3 0)))) hG
  have hDegBound : ∀ d ≤ G', e + (e + 1) * (d + 1) ≤ G := fun d l => le_trans (boostedConfig 3 20 ((Le.pairSub (le_T_of_le_T he)).add
    (((Le.pairSub (le_T_of_le_T he)).add Le.discriminant_estimates_le_bound).mul ((Le.pairSub (le_tower3 20)).add Le.discriminant_estimates_le_bound)))) hG
  have n0 := hDegBound 0 G'.zero_le
  have hh : Hom (defectIdeal Qbar x) := hx ▸ D.hom
  have hY : ∀ p ∈ D.P G, defectIdeal Qbar x ≤ defectIdeal Qbar p := fun p hp => hx.le.trans hp.2.1
  have fx : ∀ p {l}, p ∈ D.P l → ∀ (τ : Qbar ≃+* Qbar) i, τ.toRingHom (p i) = p i := fun p _ hp τ i => iff_forall_automorphism_fixed.1 (hp.2.2.1 i) τ
  have d0 : aeval x Δ ≠ 0 := fun a => hDeltaSpec (hx.le a)
  have pt : ∀ (b : L) (d n : ℕ) (A : FinSuccPolynomial M Qbar), b ≠ 0 → A.IsHomogeneous n → e + n ≤ G → aeval x Δ ^ d * b = aeval x A →
      ∃ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ c, (b, c) ∈ consistentBlockSum x p → c ≠ 0 := fun b d n A base_specialization hA l q => by
    obtain ⟨p, hp, a⟩ := ok.dense (Δ * A) ⟨fun m => (D.prime.mem_or_mem m).elim hDeltaSpec fun m =>
      mul_ne_zero (pow_ne_zero d d0) base_specialization (q.trans (hx.ge m)), _, l, hΔ.mul hA⟩
    rw [map_mul, mul_ne_zero_iff] at a
    refine ⟨p, ⟨hp, a.1⟩, fun c hc c0 => a.2 ?_⟩
    have : (aeval x Δ ^ d * b, aeval p Δ ^ d * c) ∈ consistentBlockSum x p := mul_mem (pow_mem (aeval_mem6 var_mem Δ) d) hc
    rw [q, c0, mul_zero] at this
    exact specialization_unique (hY p hp) (aeval_mem6 var_mem A) this
  have val : ∀ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ b ∈ B Qbar x 1, ∃ c, (b, c) ∈ consistentBlockSum x p := fun p hp b hb =>
    let ⟨A, _, a⟩ := cn b hb; ⟨aeval p A / aeval p Δ, A, Δ, hp.2, a, mul_div_cancel₀ _ hp.2⟩
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := ok.dense Δ ⟨hDeltaSpec, e, by omega, hΔ⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hY p hp ((aeval_X _ l).trans h)))⟩
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have nd : ∀ v : ProjCoords M, defectIdeal Qbar x ≤ defectIdeal Qbar v → map_mem2 D.F v = 0 → v = 0 := fun v a => D.nd v (hx.ge.trans a)
  have dim : Algebra.trdeg Qbar (FinSuccPolynomial M Qbar ⧸ defectIdeal Qbar x) = (κ + 1 : ℕ) := by rw [hx]; exact D.dim
  have hIntegralPow := exists_prime_valuation_of_not_integral hh x0 D.mapFilt nd
  obtain ⟨φ, hφ⟩ := h.exists_algHom_of_ideal_eq (y := map_mem2 D.F x) (ker_eq_of_centered (fun i => IsIntegral.of_pow (by omega) (isIntegral_of_mem_bounded (hIntegralPow i)))
    (fun P hP => (aeval_bind₁ x D.F P).symm.trans (hx.ge (D.maps P (hx.le hP)))) dim)
  obtain ⟨V, v1, v2, v3⟩ := hundred_le_lam (B Qbar x 1) φ.toLinearMap δ
  have st : ∀ n (u : Fin n → L), (∀ j, u j ∈ B Qbar x 1) → (∀ j, φ (u j) ∈ Submodule.span Qbar (Set.range u) ^ δ) → ∀ j, u j ∈ V :=
    fun n u a b j => v3 _ (Submodule.span_le.2 (Set.range_subset_iff.2 a)) ((Submodule.map_span_le _ _ _).2 (Set.forall_mem_range.2 b))
      (Submodule.subset_span ⟨j, rfl⟩)
  have xV := st _ x (fun i => span_range_le_degree_one (Submodule.subset_span ⟨i, rfl⟩)) fun i => mem_span_pow_iff_homogeneous.2 ⟨_, D.mapFilt i, (hφ i).symm⟩
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite Qbar (B Qbar x 1) := Module.Finite.iff_fg.2 (hr _).1
  haveI := Submodule.finiteDimensional_of_le v1
  obtain ⟨N, β, q, hq⟩ := exists_basis_repr_mem V (fun p hp b hb => val p hp b (v1 hb)) fun b hb base_specialization =>
    let ⟨A, a, c⟩ := cn b (v1 hb); pt b 1 _ A base_specialization a (by omega) (by rw [pow_one, c])
  haveI : Nontrivial V := ⟨⟨⟨_, xV l⟩, 0, fun e => hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, hwDef⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have hwMem : ∀ j, w j ∈ V := fun j => hwDef ▸ (β j).2
  have hw : ∀ j, w j ∈ B Qbar x 1 := fun j => v1 (hwMem j)
  have sp : V ≤ Submodule.span Qbar (Set.range w) := by
    rw [hwDef, show (Set.range fun j => (β j : L)) = V.subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent Qbar w := hwDef ▸ β.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  choose g hg eg using fun j => mem_span_pow_iff_homogeneous.1 (pow_le_pow_left' sp δ (v2 ⟨w j, hwMem j, rfl⟩))
  replace eg : ∀ j, φ (w j) = map_mem2 g w j := fun j => (eg j).symm
  choose A hA eA using fun j => cn _ (hw j)
  have hIntegralX : ∀ i, IsIntegral (Algebra.adjoin Qbar (Set.range w)) (x i) := fun i => is_integral_of_mem_subalgebra11 (Algebra.span_le_adjoin Qbar _ (sp (xV i)))
  have step : ∀ (v : ProjCoords M) z, defectIdeal Qbar (Sum.elim x w) ≤ defectIdeal Qbar (Sum.elim v z) →
      defectIdeal Qbar (Sum.elim x w) ≤ defectIdeal Qbar (Sum.elim (map_mem2 D.F v) (map_mem2 g z)) := fun v z hWitness => by
    convert defect_ideal_le_of_substitution hWitness φ (Sum.elim (fun i => rename Sum.inl (D.F i)) fun j => rename Sum.inr (g j)) (by
      rintro (i | j) <;> simp [aeval_rename, map_mem2, hφ, eg]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, map_mem2, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : ProjCoords M) z (c : Qbar), c ≠ 0 → defectIdeal Qbar (Sum.elim x w) ≤ defectIdeal Qbar (Sum.elim v z) →
      defectIdeal Qbar (Sum.elim x w) ≤ defectIdeal Qbar (Sum.elim (c • v) (c ^ 1 • z)) := fun v z c hc hWitness => by
    obtain ⟨s, s1⟩ := h.scale_transfer_props hh hc
    have s2 := fun j => h.scaling_eq_pow_mul_of_mem_bounded hh hl s ((map_ne_zero _).2 hc) s1 (hw j)
    convert defect_ideal_le_of_substitution hWitness s (fun i => C c * X i) (by rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := stableLead fun j => isIntegral_of_mem_bounded (hw j)
  have hψ : ∀ τ : Qbar ≃+* Qbar, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P)) ∧ (∀ j, ψ (w j) = w j) ∧
      ∃ u : Qbar, ∀ j, g j - u • MvPolynomial.map τ.toRingHom (g j) ∈ defectIdeal Qbar w := fun τ => by
    obtain ⟨ψ, b1⟩ := h.lift ((aeval x : FinSuccPolynomial M Qbar →ₐ[Qbar] L).toRingHom.comp (MvPolynomial.map τ.toRingHom)) fun P =>
      ⟨fun a => hx.ge (by
        have := map_automorphism_mem_ideal ok (by omega) τ.symm (P := MvPolynomial.map τ.toRingHom P) (hx.le a)
        rwa [MvPolynomial.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from RingHom.ext τ.symm_apply_apply,
          MvPolynomial.map_id] at this), fun a => hx.ge (map_automorphism_mem_ideal ok (by omega) τ (hx.le a))⟩
    replace b1 : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P) := b1
    have hPsiAlg : ∀ c, ψ (algebraMap Qbar L c) = algebraMap Qbar L (τ.toRingHom c) := fun c => by simpa using b1 (C c)
    have hPsiX : ∀ i, ψ (x i) = x i := fun i => by simpa using b1 (X i)
    obtain ⟨u, hu⟩ := frobeniusRootMatrix h hh hl φ _ ψ hPsiAlg hPsiX (fun i O hO => by rw [hφ]; exact valuation_aeval_le_max_pow2 O hO x (D.mapFilt i))
      (by rw [funext hφ]; exact hIntegralPow) fun i i' => by
        have c2 := hx.ge (den ok ((((D.mapFilt i).map τ.toRingHom).mul (D.mapFilt i')).sub (((D.mapFilt i').map τ.toRingHom).mul (D.mapFilt i)))
          (by omega) fun p hp => by
            obtain ⟨c, hc⟩ := ok.diagonal_equalizer_stable p (D.lower_left_trace_eq_zero G.zero_le hp)
            refine mul_left_cancel₀ ((map_ne_zero τ.toRingHom).2 (left_ne_zero_of_smul hc.1)) ?_
            have hFx := fx _ hc τ i
            have hFxSecond := fx _ hc τ i'
            simp only [map_sub, map_mul, ← map_aeval_of_commutes2 τ.toRingHom τ.toRingHom (fun _ => rfl) (fx p hp τ), map_mem2, Pi.smul_apply,
              smul_eq_mul] at hFx hFxSecond ⊢
            linear_combination aeval p (D.F i') * hFx - aeval p (D.F i) * hFxSecond)
        rw [mem_defect_ideal_iff, map_sub, map_mul, map_mul, ← b1, ← b1, sub_eq_zero] at c2
        rw [hφ, hφ]
        exact c2
    have a2 := st _ (fun j => ψ (w j)) (fun j => by
      have := map_mem_bounded_of_ringHom ψ (fun c => ⟨_, hPsiAlg c⟩) x0 (hw j)
      rwa [funext hPsiX] at this) fun j => by
        rw [hu _ (hw j), eg]
        exact Submodule.smul_mem _ _ (mem_span_pow_iff_homogeneous.2 ⟨_, (hg j).map _, (map_aeval_of_commutes2 _ ψ hPsiAlg (fun _ => rfl) _).symm⟩)
    have b2 : ∀ j, ψ (w j) = w j := fun j => by
      subst hwDef
      refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2 j⟩) (y := β j) fun i => ?_)
      refine (specialization_unique (hY _ (hq i).1.1) ((hq i).2 ⟨_, a2 j⟩) (ev_map_algHom _ ψ b1 (fx _ (hq i).1.1 τ) ((hq i).2 (β j)))).trans ?_
      rw [β.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨ψ, b1, b2, u, fun j => ?_⟩
    have := hu _ (hw j)
    rw [b2, eg] at this
    rw [mem_defect_ideal_iff, map_sub, map_smul, ← map_aeval_of_commutes2 _ ψ hPsiAlg b2, sub_eq_zero]
    exact this
  have hw' := hom_defectIdeal_of_mem_graded h hh hl (r := 0) hw
  have mp : ∀ P ∈ defectIdeal Qbar w, bind₁ g P ∈ defectIdeal Qbar w := fun P hP => by
    rw [mem_defect_ideal_iff, aeval_bind₁, show (fun i => aeval w (g i)) = fun i => φ (w i) from (funext eg).symm, ← comp_aeval_apply,
      mem_defect_ideal_iff.1 hP, map_zero]
  have hMinimal : ∀ z : ProjCoords N, defectIdeal Qbar w ≤ defectIdeal Qbar z → map_mem2 g z = 0 → z = 0 := fun z hz h0 => by
    obtain ⟨u, u1, rfl⟩ := exists_integral_coordinate_lift (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [hIntegralX i, is_integral_of_mem_subalgebra11 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := mem_defect_ideal_iff.1 (u1 (x := rename Sum.inl P) (mem_defect_ideal_iff.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1 (sp (xV i))
        have := mem_defect_ideal_iff.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i)) (mem_defect_ideal_iff.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : Qbar)).infinite_compl.image (smul_left_injective Qbar a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := scale _ _ c hc u1
    rwa [a2, smul_zero, pow_one] at this
  have hNLe : N + 1 ≤ T 23 k := by
    have := card_le_pow_two_of_fixed_squares (x := x) hA (by
      rw [← funext eA]
      exact li.map' (LinearMap.mulLeft Qbar _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ d0)))
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (boostedConfig 3 20 ((Le.pairSub (le_tower3 20)).pow ((Le.pairSub he).add Le.discriminant_estimates_le_bound)))
  refine ⟨N, ⟨two, D.pos, defectIdeal Qbar w, RingHom.ker_isPrime _, hw', (le_antisymm (trdeg_le_of_algebraic_dependence fun j => isIntegral_of_mem_bounded (hw j)) (trdeg_le_of_algebraic_dependence hIntegralX)).trans dim,
    g, hg, mp, hMinimal⟩, ⟨boostedConfig 1 23 ((Le.pairSub (Nat.le_of_succ_le hNLe)).add (Le.pairSub (le_tower3 23))), fun z hz => ?_, fun z hz => ?_,
    fun H ⟨H0, d, ld, hH⟩ => ?_⟩, fun P hP h1 => ?_, fun L' _ _ y φ' W hy ty hφ' hPhiW hDistGeod a ha => ?_⟩
  · obtain ⟨I, f⟩ := exists_bounded_spanning_subfamily (R := T 23 k) (le_tower3 23) (fun _ m => m.2.trans (self_le_T _ _)) (top ok hx) (fun j => (hA j).totalDegree_le.trans
      (boostedConfig 1 20 ((Le.pairSub he).add Le.discriminant_estimates_le_bound))) ((Fintype.card_fin _).trans_le (le_tower3 23)) ((Fintype.card_fin _).trans_le hNLe)
    have u1 := le_defect_ideal_smul_of_homogeneous hw' (fun _ _ h _ => h) (aeval x Δ)
    have hNonzero := le_defect_ideal_smul_of_homogeneous (hom_defectIdeal_of_mem_graded h hh hl (w := fun j => aeval x (A j)) fun j O hO => valuation_aeval_le_max_pow2 O hO x (hA j))
      (fun _ _ h _ => h) (aeval x Δ)⁻¹
    rw [funext eA] at u1
    rw [show (fun i => (aeval x Δ)⁻¹ * aeval x (A i)) = w from funext fun j => by rw [← eA, inv_mul_cancel_left₀ d0]] at hNonzero
    exact u1.trans (cut Qbar L _ _ _ _ _ f Qbar z fun P m d => hz P (hNonzero m) (d.trans (le_T_of_le_T (T_comp_le (T_comp_le le_rfl)))))
  · have a0 : map_mem2 g z ≠ 0 := fun h => hz.1 (hMinimal z hz.2.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
    replace hi : aeval z (g i) ≠ 0 := hi
    refine ⟨_, smul_ne_zero (inv_ne_zero hi) a0, le_defect_ideal_smul_of_homogeneous hw' (fun _ P m _ => (aeval_bind₁ z g P).symm.trans (hz.2.1 (mp P m))) _,
      fun j => iff_forall_automorphism_fixed.2 fun τ => ?_, BoxRow.topPath⟩
    obtain ⟨-, -, -, u, t⟩ := hψ τ
    replace t : ∀ j, aeval z (g j) = u * τ.toRingHom (aeval z (g j)) := fun j => by
      have := mem_defect_ideal_iff.1 (hz.2.1 (t j))
      rwa [map_sub, map_smul, ← map_aeval_of_commutes2 τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => iff_forall_automorphism_fixed.1 (hz.2.2.1 i) τ, sub_eq_zero] at this
    show τ.toRingHom ((aeval z (g i))⁻¹ * aeval z (g j)) = (aeval z (g i))⁻¹ * aeval z (g j)
    rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero _).2 hi) hi]
    linear_combination τ.toRingHom (aeval z (g j)) * t i - τ.toRingHom (aeval z (g i)) * t j
  · have hX := hH.mul (isHomogeneous_X Qbar 0)
    obtain ⟨τ, _, c, -, fb⟩ := IntegralBasis.eval2 (defectIdeal Qbar (Sum.elim x w)) one_ne_zero scale (fin 0)
    obtain ⟨C, hC⟩ := ValuationHeights3.G.affine_height_le_projection_add_const (hom_defectIdeal_of_mem_graded h hh hl (r := 0) (w := Sum.elim x w) (Sum.rec (fun i O _ => (Compatibility.valuation_le_max_valuation O x i).trans_eq
      (pow_one _).symm) hw)) Sum.inl fun u m z => by
        rw [← Sum.elim_comp_inl_inr u] at m
        refine funext (Sum.rec (congrFun z) fun j => (map_eq_zero (⊤ : ValuationSubring Qbar).valuation).1 (le_zero_iff.1
          ((fb _ _ m ⊤ j).trans ((pow_one _).trans_le (Finset.sup_le fun p _ => ?_)))))
        rw [z, Pi.zero_apply, mul_zero, map_zero]
    obtain ⟨p, hp, a2⟩ := pt (aeval w (H * X 0)) (d + 1) _ (bind₁ A (H * X 0))
      (by rw [map_mul, aeval_X]; exact mul_ne_zero H0 (li.ne_zero 0)) (hX.aeval A hA) (hDegBound d ld)
      (by rw [aeval_bind₁, ← funext eA, aeval_mul_of_is_homogeneous17 hX])
    choose z a1 using fun j => val p hp _ (hw j)
    have hMulNe := a2 _ (aeval_mem6 a1 _)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at hMulNe
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, hMulNe.2⟩, vanishingIdeal_le_of_specializes (hY p hp.1) a1, fun j => iff_forall_automorphism_fixed.2 fun τ => ?_, (hp.1.2.2.2.mono ((le_tower3 60).trans hG)).map step
      (fun v z m => (ProjPolynomial.affine_height_comp_le (Sum.elim v z) Sum.inr).trans (hC _ m)) (vanishingIdeal_le_of_specializes (hY p hp.1) (by rintro (i | j); exacts [var_mem i, a1 j]))⟩, hMulNe.1⟩
    obtain ⟨ψ, b1, b2, -⟩ := hψ τ
    exact specialization_unique (hY p hp.1) (b2 j ▸ ev_map_algHom _ ψ b1 (fx p hp.1 τ) (a1 j)) (a1 j)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [mem_defect_ideal_iff] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (top_iff_adjoin_eq_top.2 ty).exists_algHom_of_ideal_eq (y := w) hy.symm
    have hyNe : y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have cm : ∀ b, ρ (φ' b) = φ (ρ b) := fun b => by
      obtain ⟨P, Q, -, rfl⟩ := top_iff_adjoin_eq_top.2 ty b
      have : ∀ i, ρ (φ' (y i)) = φ (ρ (y i)) := fun i => by
        rw [hρ, eg, show φ' (y i) = aeval y (g i) from congrFun hφ' i, comp_aeval_apply, funext hρ]
        rfl
      simp only [map_div₀, comp_aeval_apply, this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1 (sp (v3 (W.map ρ.toLinearMap) (by
      rintro _ ⟨b, hb, rfl⟩
      have := map_mem_bounded_of_ringHom ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) hyNe (s := b) (j := 1) fun O h => (hPhiW b hb O h).trans_eq (pow_one _).symm
      rw [show (fun i => ρ.toRingHom (y i)) = w from funext hρ] at this
      exact B_le_mul hw this) (by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [← Submodule.map_pow]
      exact ⟨φ' b, hDistGeod ⟨b, hb, rfl⟩, cm b⟩) ⟨a, ha, rfl⟩))
    exact (Submodule.mem_span_range_iff_exists_fun Qbar).2 ⟨c, ρ.toRingHom.injective (by
      show ρ _ = ρ a
      simpa [hρ] using hc)⟩
end ValuationHeights3.HeightGapAssembly
