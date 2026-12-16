/- Reading edition
Proves stabilization of recursive submodules with an explicit dimension bound and combines
frame constructions with valuation estimates to establish the matrix bound.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
set_option autoImplicit false

namespace DerivationHeights.Frame2
open Submodule FrameSetup2
variable {ν : IsPlaneNorm} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : FrameSetup2 ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
theorem FrameSetup2.E_le_succ2 : S.E n a ≤ S.E (n + 1) a := by
  induction n generalizing a with
  | zero => exact le_sup_left
  | succ n ih => exact sup_le_sup_left (map_mono ih) _
theorem FrameSetup2.withinBounds.E_add (h : S.withinBounds k) (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.FiniteHeightLogJacobianCondition * S.V ^ c) (l' : c ≤ a) (j : ℕ) :
    S.E n (a + j) = S.V ^ j * S.E n a := by
  have it : ∀ {n}, (∀ b ≥ a, S.E n (b + 1) = S.V * S.E n b) → ∀ j, S.E n (a + j) = S.V ^ j * S.E n a := fun s j => by
    induction j with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ j ih => rw [← add_assoc, s _ (a.le_add_right j), ih, pow_succ', mul_assoc]
  have o : ∀ b ≥ a, S.V ^ (b + 1 - (ν.κ + 1)) = S.V * S.V ^ (b - (ν.κ + 1)) := fun b u => by
    rw [Nat.succ_sub (l.trans u), pow_succ']
  refine it ?_ j
  induction n with
  | zero => exact o
  | succ n ih =>
    intro b u
    obtain ⟨i, q⟩ := Nat.exists_eq_add_of_le (show a + c ≤ b * ν.δ by nlinarith [h.two])
    have e : S.V ^ (c + ν.δ) = S.FiniteHeightLogJacobianCondition * S.V ^ c := hc.antisymm (mul_le.2 fun _ p _ r =>
      h.mul (h.right_base_of_compatible_forms.2.2.1 p) r (add_comm _ _).le)
    have t := fun x g => (congrArg (S.T (b + 1) <| · * S.φ x * g) (pow_one S.lam)).symm.trans (h.T_scaled_phi_mul b 1 x g)
    rw [E, E, Submodule.mul_sup, o b u, Nat.succ_mul, q, show a + c + i + ν.δ = a + (c + ν.δ + i) by omega, add_assoc a, it ih, it ih,
      pow_add _ _ i, e, mul_assoc S.FiniteHeightLogJacobianCondition, ← pow_add, mul_assoc, scaled_image_eq_map]
    refine congrArg _ (le_antisymm (map_le_iff_le_comap.2 (mul_le.2 ?_)) (mul_le.2 ?_))
    · rintro _ ⟨x, p, rfl⟩ g r
      exact mem_comap.2 ((t x g).symm ▸ mul_mem_mul p (mem_map_of_mem r) : S.T (b + 1) (S.lam * S.φ x * g) ∈ _)
    · rintro x p _ ⟨g, r, rfl⟩
      exact ⟨_, mul_mem_mul (mem_map_of_mem p) r, t x g⟩
theorem exists_bounded_stage_full_all_shifts (h : S.withinBounds k) {Δ : R} (m : Δ ∈ S.V ^ e) (z : Δ ≠ 0) (b : ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)))
    (l : ν.κ + 1 ≤ a) {c : ℕ} (hc : S.V ^ (c + ν.δ) ≤ S.FiniteHeightLogJacobianCondition * S.V ^ c) (l' : c ≤ a) :
    ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), ∀ j, S.Full2 (a + j) n e := by
  have : Module.Finite Ω (S.V ^ (e + a - (ν.κ + 1)) :) := .of_fg (FG.pow (fg_span (Set.finite_range S.x)) _)
  have u : ∀ n, (S.E n a).map (LinearMap.mulLeft Ω Δ) ≤ S.V ^ (e + a - (ν.κ + 1)) := fun n => map_le_iff_le_comap.2 (b n a l)
  obtain ⟨n, r, s⟩ : ∃ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :), S.E n a = S.E (n + 1) a := by
    by_contra! c
    have : ∀ n ≤ Module.finrank Ω (S.V ^ (e + a - (ν.κ + 1)) :) + 1, n ≤ Module.finrank Ω ((S.E n a).map (LinearMap.mulLeft Ω Δ)) :=
      fun n => n.rec (fun _ => Nat.zero_le _) fun n ih r =>
        have := Submodule.finiteDimensional_of_le (u (n + 1))
        (ih (Nat.le_of_succ_le r)).trans_lt (finrank_lt_finrank_of_lt (map_strictMono_of_injective (mul_right_injective₀ z)
          (E_le_succ2.lt_of_ne (c n (Nat.le_of_succ_le_succ r)))))
    exact Nat.not_succ_le_self _ ((this _ le_rfl).trans (finrank_mono (u _)))
  refine ⟨n, r, fun j => ⟨by omega, fun i _ => ?_, Δ, m, z, b _ _ (by omega)⟩⟩
  rw [← h.E_add (by omega) hc (by omega), ← h.E_add (by omega) hc (by omega), Nat.add_sub_cancel' (by nlinarith [h.two]), add_assoc,
    h.E_add l hc l', s, ← h.E_add l hc l']
  exact le_sup_right
end DerivationHeights.Frame2
namespace DerivationHeights.Frame2.N
open MvPolynomial IntermediateField Set Function Submodule BoundContext Filter
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] [boundedStrip Ω] {Φ : StructuralData ℚ Ω} {ℓ : Fin (Φ.κ + 1) → FinSuccPolynomial Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem BoundedRepresentation.exists_frame_setup (g : BoundedRepresentation Φ ℓ x) (fx : FrameExistence4) (nu : SpanPowerContainment) (hRegularity7 : traceDegreeBoundOfValuation) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [boundedStrip R] {Y : Type} [Field Y] [boundedStrip Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = auxCoord2 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : FrameSetup2 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.withinBounds ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x ∧
      S.FiniteHeightLogJacobianCondition = span Ω (range (map_mem2 Φ.F x)) := by
  obtain ⟨φ, u, u0, e⟩ := g.squareInterp
  obtain ⟨_, D, d, m, m1⟩ := right_independent_of_basis_change Y g.top (g.unipotentCriterion_holds.boundedBy_dual Y g.spanCondition2 fun k => ⟨y k, congrFun hy k⟩) g.one2
  have hYIndep : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have hBasis := N.vertexProduct ht (hYIndep.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_of_generators2 _ ty (isAlgebraic_over_adjoin_range y)))
  have hCompBasis : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.vertexProduct ht g.vertexProduct using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at hCompBasis
  have hPhiZBasis : IsTranscendenceBasis ℚ (φ ∘ z) := (hCompBasis.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    hCompBasis.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z boundedStrip.fg hCompBasis).1
  obtain ⟨⟨E', f'⟩, hcNe7⟩ := fx R _ _ boundedStrip.fg hPhiZBasis
  replace hcNe7 := hcNe7 z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.spanCondition2.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.unipotentCriterion_holds.valuation_le_comparison g.spanCondition2 o))
    fun a => mem_span_pow_iff.2 ⟨_, g.unipotentCriterion_holds.one a, rfl⟩).and (nu Ω R _ _ x (map_mem2 Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.right_base_of_compatible_forms R O x (fun _ => o _) (fun _ => o _) g.spanCondition2.1).ge) (map_coord_mem_span_pow x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => traceAlong (φ : R →+* R) (a / base_scale_input E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change traceAlong _ (s • a / _) = s • traceAlong _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← trace_along_map_mul]
    exact congrArg (fun w => traceAlong (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t boundedStrip.fg ht).1, (fx Y _ _ boundedStrip.fg hBasis).1, E, f, hcNe7, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ map_coord_mem_span_pow x i), c2⟩, rfl, rfl, rfl,
    congrArg (span Ω <| range ·) e⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (hRegularity7 Ω Y R _ y a j hYIndep ty fun O o => (val_le_of_label_map o s).trans
      (pow_le_pow_left' ((g.unipotentCriterion_holds.valuation_le_comparison g.spanCondition2 o).trans (maxValuation_le (Fin.cases (by rw [g.spanCondition2.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact valuation_le_maxValuation2 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @trace_one_ne_zero2 R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self hcNe7]
    exact LinearMap.congr_fun s _
theorem BoundedRepresentation.fin {Y : Type} [Field Y] [CharZero Y] [CharZero R] [Algebra Ω Y] [Algebra Y R] {q c d D t : ℕ}
    {S : FrameSetup2 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R} (g : BoundedRepresentation Φ ℓ S.x) (ok : S.withinBounds ℚ) (degree5 : S.FiniteHeightLogJacobianCondition = span Ω (range (map_mem2 Φ.F S.x)))
    {G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → FinSuccPolynomial Φ.M Ω} (hG : ∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) :
    ∃ a n e, S.Full2 a n e ∧ S.Full2 (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a ∧ a + 1 ≤ (Φ.M + 1) * (t + Φ.δ + 3) := by
  have hc : S.V ^ ((Φ.M + 1) * (t + Φ.δ) + Φ.δ) ≤ S.FiniteHeightLogJacobianCondition * S.V ^ ((Φ.M + 1) * (t + Φ.δ)) := fun a m => by
    obtain ⟨P, p, rfl⟩ := mem_span_pow_iff.1 m
    rw [aeval_def, eval₂_eq']
    refine sum_mem fun α s => ?_
    rw [← Algebra.smul_def]
    refine smul_mem _ _ ?_
    have w : ∑ i, α i = (Φ.M + 1) * (t + Φ.δ) + Φ.δ :=
      (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 s (p.coeff_eq_zero n))
    obtain ⟨i, -, b⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun _ => t + Φ.δ) (g := α)
      (by rw [w, Finset.sum_const, Finset.card_fin]; exact Nat.le_add_right _ _)
    obtain ⟨r, b⟩ := Nat.exists_eq_add_of_le b
    have u := g.spanCondition2.1 _ (hG i).1
    rw [map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), b] at w
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), b, pow_add, u, Finset.sum_mul, Finset.sum_mul]
    refine sum_mem fun l _ => ?_
    rw [map_mul, mul_comm (aeval _ (G i l)), mul_assoc, mul_assoc]
    have v := fun j r => S.V.pow_mem_pow (subset_span (mem_range_self j)) r
    exact Submodule.mul_mem_mul (degree5.ge (subset_span ⟨l, rfl⟩)) (ok.mul (mem_span_pow_iff.2 ⟨_, (hG i).2 l, rfl⟩) (ok.mul (v i r)
      (Frame2.prod_mem2 fun j => v j _) le_rfl) (Nat.le_of_add_le_add_right (b := Φ.δ) (Eq.le (.trans (by ring) w))))
  have k : Φ.κ + 1 ≤ Φ.M + 1 := by
    have := trdeg_le_of_surjective (Ideal.Quotient.mkₐ Ω Φ.I) (Ideal.Quotient.mkₐ_surjective Ω Φ.I)
    rw [Φ.dim, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast] at this
    exact_mod_cast this
  obtain ⟨e, Δ, m, z, b⟩ := ok.den
  obtain ⟨n, -, f⟩ := exists_bounded_stage_full_all_shifts (a := (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1)) ok m z b (Nat.le_add_left _ _) hc (Nat.le_add_right _ _)
  exact ⟨_, n, e, f 0, f 1, (ok.E_add (Nat.le_add_left _ _) hc (Nat.le_add_right _ _) 1).trans (congrArg (· * _) (pow_one _)),
    show (Φ.M + 1) * (t + Φ.δ) + (Φ.κ + 1) + 1 ≤ _ by rw [mul_add _ _ 3]; omega⟩
open Matrix
theorem matrix_bound_of_frame_estimates (fx : FrameExistence4) (mv : ValuationLowerBound3) (nu : SpanPowerContainment) (hRegularity7 : traceDegreeBoundOfValuation) (product_space_jacobian_bound : productSpaceJacobianBound) : ValuationHeights3.HomogeneousReductionInterpolation := by
  intro Ω _ _ Φ t₀ G₀ hG
  have : boundedStrip Ω := { fg := Φ.top ▸ IntermediateField.fg_adjoin_of_finite (finite_range _), reg := Φ.reg }
  obtain ⟨R, _, _, ℓ, x, g⟩ := exists_bounded_representation Φ
  have := hFlatRep g.top g.reg2
  obtain ⟨q, t, ht, hRangeSub⟩ : ∃ q, ∃ t : Fin q → Ω, IsTranscendenceBasis ℚ t ∧ range t ⊆ range Φ.b := by
    have := isAlgebraic_of_generators2 (Algebra.adjoin ℚ (range Φ.b)) Φ.top (isAlgebraic_over_adjoin_range _)
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range Φ.b)
    have := ((finite_range _).subset a).fintype
    exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin s).symm).2 b, range_subset_iff.2 fun i => a (Subtype.coe_prop _)⟩
  obtain ⟨Y, _, _, _, _, y, hy, ty⟩ : ∃ (Y : Type) (_ : Field Y) (_ : Algebra Ω Y) (_ : Algebra Y R) (_ : IsScalarTower Ω Y R)
      (y : Fin Φ.κ → Y), algebraMap Y R ∘ y = auxCoord2 ℓ x ∧ adjoin Ω (range y) = ⊤ := ⟨_, _, _, _, inferInstance, exists_generating_lift Ω (auxCoord2 ℓ x)⟩
  have := hFlatRep ty fun c h => by
    obtain ⟨d, e⟩ := IntermediateField.mem_bot.1 (g.reg2 _ (h.algebraMap (A := R)))
    exact IntermediateField.mem_bot.2 ⟨d, (algebraMap Y R).injective ((IsScalarTower.algebraMap_apply Ω Y R d).symm.trans e)⟩
  obtain ⟨c, d, D, S, ok, rfl, rfl, rfl, degree5⟩ := g.exists_frame_setup fx nu hRegularity7 ht hy ty
  obtain ⟨a, n, e, hShape, f1, em, hFinal⟩ := g.fin ok degree5 hG
  have qs : q ≤ Φ.s := by
    choose f hf using range_subset_iff.1 hRangeSub
    simpa using Fintype.card_le_of_injective f fun i j r => ht.1.injective ((hf i).symm.trans (r ▸ hf j))
  obtain ⟨Δ, -, z, del⟩ := hShape.del
  have o : ∀ a, 1 ∈ S.E n a := fun a => S.V_pow_le_E (one_le.1 (one_le_pow_of_one_le' g.one2 _))
  obtain ⟨A, G, hA⟩ := g.adjoin_eq_ev (fun i => S.E n (a + i)) z (o _) em del
  refine ⟨A, fun i => a + i, fun i => (Nat.add_le_add_left i.is_le a).trans hFinal, fun i m ν => ?_⟩
  by_cases ex : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (z : Fin m → _ → K), IndependentPoints Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤
  swap
  · exact ⟨1, by simp, fun L _ _ _ _ _ _ _ w _ h _ => let ⟨_, z, _, p⟩ := g.periodPoints2 h; absurd ⟨_, _, _, z, p⟩ ex⟩
  obtain ⟨K, _, _, w, p, hpSpec⟩ := ex
  have := hFlatRep hpSpec fun c => g.unipotentCriterion_holds.reg2 p hpSpec
  choose ι hι using fun i => g.hom (p.1 i) (p.one2 i)
  obtain ⟨-, hLower, hUpper⟩ := iterate_zero_span_and_valuation g.spanCondition2.1 ν
  have s0 : 0 < Φ.δ ^ ν := pow_pos (by have := Φ.two; omega) ν
  obtain ⟨k, hk⟩ := (nu Ω R _ _ S.x _ _ s0 (fun O o => (hUpper O (fun _ => o _) fun _ => o _).ge) fun j => hLower (subset_span ⟨j, rfl⟩)).exists
  obtain ⟨E, fr⟩ := (fx K _ (S.Z ι) boundedStrip.fg (by
    convert vertexProduct ht (p.2.isTranscendenceBasis_iff_isAlgebraic.2 (g.unipotentCriterion_holds.curve_valuation_ratio_cases p.1 hpSpec)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun r => show ι r.1 (algebraMap Y R (S.y r.2)) = auxCoord2 ℓ (w r.1) r.2 by
      rw [← hι, coord_function_comp, ← hy]; rfl))).1
  obtain ⟨M, sp, hM⟩ := product_space_jacobian_bound _ (a + i) n e Ω Y R S ok ((Fin.forall_fin_two (p := fun i : Fin 2 => S.Full2 (a + i) n e)).2 ⟨hShape, f1⟩ i) K m ι _
    ((map_mem2 Φ.F)^[ν] S.x) _ k _ Φ.b ⟨E, fr⟩ s0 (le_antisymm (by rw [pow_add]; exact mul_le_mul_left hLower _) hk) hRangeSub
    fun O o b => (hUpper O (fun c => IsScalarTower.algebraMap_apply ℚ Ω R c ▸ o c) b).ge
  have ne : M.Nonempty := nonempty_iff_ne_empty.2 fun t => by
    have : 1 ≤ span Ω M := sp.symm ▸ Finset.one_le_prod' fun r _ => Submodule.one_le.2 (Submodule.mem_map.2 ⟨1, o _, map_one (ι r)⟩)
    rw [t, span_empty, Submodule.one_le, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨C, C0, hC⟩ := exists_invertible_matrix_rows_mem (Ω := Ω) (fun J : Fin m → Fin (A.r i) => ∏ r, ι r (G i (J r))) ne (by rw [sp, ← prod_map_span_eq_span_products, (hA i).1])
  refine ⟨C, C0, fun L _ _ _ _ n' D' y' v cr h hy' => ?_⟩
  obtain ⟨u, w', hu, p', hpProp⟩ := g.periodPoints2 h
  generalize adjoin Ω (range (uncurry v)) = F at u w' hu p' hpProp hy' ⊢
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_same_relations3 hpSpec (g.unipotentCriterion_holds.aeval_eq_zero_iff_of_generic_tuples p p')
  have ev : ∀ r, v r = (u r : L) • ((F.val.comp ψ).comp (ι r) ∘ S.x) := fun r => (hu r).2.trans (_root_.funext fun j =>
    congrArg (fun a : F => (u r : L) * a) ((hψ (r, j)).symm.trans (congrArg ψ (congrFun (hι r) j).symm)))
  have sj : ∀ b : F, ∃ c, ψ c = b := fun b => (adjoin_le_iff (T := ψ.fieldRange)).2 (range_subset_iff.2 fun s => ⟨_, hψ s⟩)
    (hpProp.ge (IntermediateField.mem_top (x := b)))
  obtain ⟨j, hcNe7, hj⟩ := mv K L _ (F.val.comp ψ).toRingHom _ E n' D' y' fr cr fun r =>
    (sj ⟨y' r, hy' r⟩).imp fun _ e => congrArg Subtype.val e
  have hProdNe : (∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    mul_ne_zero (pow_ne_zero _ (hu r).1) ((map_ne_zero _).2 ((map_ne_zero _).2 z))
  refine ⟨F.val ((ψ j * ∏ r, u r ^ (a + i)) / ∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)), by rw [coe_val]; exact SetLike.coe_mem _,
    (map_ne_zero _).2 (div_ne_zero
    (mul_ne_zero ((map_ne_zero _).2 hcNe7) (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hu r).1)) hProdNe), fun J O U hUMem => ?_⟩
  obtain ⟨extData, u', r', E', fr', hFrBound, le⟩ := hj O U hUMem
  have key := move _ O ((hM _ (hC J) _ u' r' E' fr' hFrBound).trans_le (mul_le_mul_left (pow_le_pow_right' (le_max_left _ _)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right qs 1))) _)) (c := fun r => (u r : L)) fun r t => (hu r).1 (Subtype.ext t)
  have e1 : (C.map (algebraMap Ω L) *ᵥ toTensor2 (A.P i) v) J =
      F.val ((∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) * ψ (∑ J', C J J' • ∏ r, ι r (G i (J' r)))) := by
    simp only [mulVec, dotProduct, toTensor2, ev, aeval_smul_of_isHomogeneous25 (A.hom i _), aeval_mem_of_total_degree_le, (hA i).2, map_sum, map_prod, map_mul, map_pow, Finset.mul_sum,
      Algebra.smul_def (C J _), AlgHom.commutes, Finset.prod_mul_distrib, map_apply, AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans ((congrArg _ (mul_left_comm _ _ _)).trans (mul_assoc _ _ _).symm)
  generalize ∑ J', C J J' • ∏ r, ι r (G i (J' r)) = γ at key e1
  have e2 := fun r => (congrArg (map_mem2 Φ.F)^[ν] (ev r)).trans (iterate_map_smul_comp _ _ ν)
  beta_reduce
  simp only [e2]
  rw [e1, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ hProdNe, show algebraMap Ω L ∘ Φ.b = (F.val.comp ψ).toRingHom ∘ algebraMap Ω K ∘ Φ.b from
    _root_.funext fun s => ((F.val.comp ψ).commutes _).symm]
  refine lt_of_le_of_lt ((pow_le_pow_left' ?_ _).trans_eq (mul_pow _ _ _)) (mul_lt_mul_of_pos_left key
    (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 extData)) _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left le (O.valuation (F.val (ψ γ) * ∏ r, (u r : L) ^ (a + i)))).trans_eq ?_) <;>
    simp only [← map_mul O.valuation] <;> congr 1 <;> simp <;> ring
end DerivationHeights.Frame2.N
open DerivationHeights.Frame2 in
theorem ValuationHeights3.CompatibleReduction.matrix_height_statement : ValuationHeights3.HomogeneousReductionInterpolation := N.matrix_bound_of_frame_estimates frameExistence_holds move eventually_span_pow_add_le_mul trdeg_quotient_ker_eq2
  (frame_reduction_assembly exists_cartier_operator (DerivationHeights.Frame2.embed2 exists_cartier_operator segre_closed_of_polynomial_maps center2) filteredWindow definingMatrixHeightBound_holds reductionAxioms_holds residue_degree_trace_compat (reduction_of_axioms reductionAxioms_holds) (localPairing reductionAxioms_holds residue_degree_trace_compat) (val reductionAxioms_holds residue_degree_trace_compat exists_cartier_operator segre_closed_of_polynomial_maps center2) cut2 logDerivativeBound_holds)
