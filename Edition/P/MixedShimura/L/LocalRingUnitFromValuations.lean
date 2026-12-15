/- Reading edition
Shows that if every valuation ring over a local subring sees some power of a maximal
element matching a power of z, then that power equals a unit times a power of z.
-/

import P.MixedShimura.I.InertiaActionOnThetaValues
import P.Siegel.L.LocalizedHullValuations

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 Siegel2.ValuationGaloisDescent MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsValuationCompatible upper_companion)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel)
variable {g r : ℕ}

lemma exists_unit_mul_pow_eq_of_valuations {F Λ : Type} [Field F] (R : Subring F) [IsLocalRing R] {z : F} (z0 : z ≠ 0) (x : Λ → F)
    (key : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧
      (∀ m', V.valuation (x m') ≤ V.valuation (x m)) ∧ V.valuation (x m) ^ D = V.valuation z ^ k)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1)
    (hR : ∀ m (D : ℕ) (k : ℤ), (∀ i, x m ^ D / z ^ k ∈ O i) → x m ^ D / z ^ k ∈ R) :
    ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = x m ^ D := by
  have pairSupportIndicator : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  choose m D k D_one_pos top eq using fun i => key (O i) (hO i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have mem : ∀ m', x m' ^ D j / z ^ k j ∈ R := fun m' => hR _ _ _ fun i => by
    have := hj i
    rw [div_le_div_iff₀ (by exact_mod_cast D_one_pos j) (by exact_mod_cast D_one_pos i)] at this
    have le : k j * D i ≤ k i * D j := by exact_mod_cast this
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_zpow₀, div_le_one₀ (zpow_pos (pairSupportIndicator _) _)]
    refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
      ((pow_le_pow_iff_left₀ zero_le' zero_le' (D_one_pos i).ne').1 ?_)
    rw [pow_right_comm, eq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    exact zpow_le_zpow_right_of_le_one₀ (pairSupportIndicator _) (hz i).le le
  obtain ⟨V, hV, hVSpec, hl⟩ := exists_dominating_valuation_subring2 R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV
  have e1 : (O j).valuation (x m') = (O j).valuation (x (m j)) := le_antisymm (top j m') (valuation_le_of_le_subring hVSpec (top' _))
  have e2 : (O j).valuation (x m') ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_zpow₀] at eq' ⊢
    exact le_antisymm (valuation_le_of_le_subring hVSpec eq'.le) (valuation_le_of_le_subring hVSpec eq'.ge)
  have hExpEq : k' * D j = k j * D' := zpow_right_injective₀ (pairSupportIndicator _) (hz j).ne (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [_root_.zpow_mul, _root_.zpow_mul, ← e2, ← eq, e1, zpow_natCast, zpow_natCast, pow_right_comm])
  have hValPowEq : V.valuation (x m') ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by
      rw [pow_right_comm, eq', ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, hExpEq])
  have hValDivOne : V.valuation (x m' ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, hValPowEq, div_self (zpow_pos (pairSupportIndicator V) _).ne']
  refine ⟨m', D j, k j, D_one_pos j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ (zpow_ne_zero _ z0)⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hValDivOne, inv_one]
  · rw [c, map_zero] at hValDivOne; exact zero_ne_one hValDivOne

theorem theta_arithmetic_of_frobenius_filtration (sys : ThetaTorsionAxiomsStatement) (act : ModularThetaTransformStatement) (hsu : ThetaFieldIntegralityStatement) (H : FrobeniusProjectiveFiltration.uniformApprox) : LocalValuationTransferStatement := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C t T₁ T₂ S X Z T ξ ev N L e G 𝓗 w O D _ hL ok gt hAuxHyp t0 v1 hw mm hO hz hZSpec ex
  have h := D.mod
  obtain ⟨κ, hKappa, hκ, v2, -, hKappaSpec⟩ := level2 lw.1 v1
  obtain ⟨c, hs⟩ := hsu g r M m n lw
  obtain ⟨-, hU, fd, -⟩ := hs 𝕃 I c₀ C t S X Z T ξ ev N G L D hL ok
  have hLPos := hL.pos
  have hValOne : w.valuation (((2 * N) ^ X ^ c : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, Nat.cast_ofNat, v2, hKappaSpec, one_mul, one_pow]
  have hPowNe : (2 * N) ^ X ^ c ≠ 0 := by have := h.pos; positivity
  have hMulMem2 : ∀ {b y : 𝕃}, (2 * N) ^ X ^ c * b * y ∈ integralHull T → ((2 * N) ^ X ^ c : ℕ) * (b * y) ∈ integralHull T := fun hy => by
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  have x : ∀ i, ξ i ∈ unitDenominatorSubring (G.K L T ξ) ev w := fun i => mem_localHull_of_unit_mul hKappaSpec (h.hs i).1
  have hXiMem : ∀ i, ξ i ∈ G.K L T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, BoundedWittIndex L a → G.U L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, b, rfl⟩))
  have e2 : ∀ a, BoundedWittIndex L a → G.U' L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inr ⟨a, b, rfl⟩)
  have hAux := coord_mem_integral_closure h
  have hFiltration := FrobeniusProjectiveFiltration.var_mem_rational_hull T 0
  rcases t with ⟨U, c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, st, k, hk⟩ := ex rfl
    refine ⟨γ, st, ⟨k, hk⟩, mm γ st ⟨k, fun y hy => ?_⟩⟩
    have hy' := boundedWeight_of_wt_eq hy (wt_mulVec_of_adjoint ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) y)
    have a1 := hMulMem2 (hU y hy 0 (.inl rfl)).1
    have a2 := hMulMem2 (hU _ hy' 0 (.inl rfl)).2
    rw [pow_zero, one_mul] at a1 a2
    have hRegular1 := mem_closure_of_nat_mul_mem2 hPowNe a1
    have hRegular2 := mem_closure_of_nat_mul_mem2 hPowNe a2
    have hGt1 := (gt.2 y hy).1
    have hGt2 := (gt.2 _ hy').2
    rw [FrobeniusProjectiveFiltration.val_mul52 _ (pow_mem hFiltration e) hRegular1, FrobeniusProjectiveFiltration.valuation_pow2 _ hFiltration, mul_right_inj' (pow_ne_zero e t0)] at hGt1
    rw [FrobeniusProjectiveFiltration.val_mul52 _ (pow_mem hFiltration e) hRegular2, FrobeniusProjectiveFiltration.valuation_pow2 _ hFiltration, mul_right_inj' (pow_ne_zero e t0)] at hGt2
    have := valuation_lt_one_of_lt_one (coord_mem_of_over hO) hZSpec (sub_mem (mem_localHull_of_unit_mul hValOne a1) (mul_mem (pow_mem (x _) k) (mem_localHull_of_unit_mul hValOne a2)))
      (sub_mem (e1 y hy) (mul_mem (pow_mem (hXiMem _) k) (e2 _ hy'))) (sub_mem hRegular1 (mul_mem (pow_mem (hAux _) k) hRegular2)) (hk y hy)
    rwa [FrobeniusProjectiveFiltration.val_sub19 _ hRegular1 (mul_mem (pow_mem (hAux _) k) hRegular2), FrobeniusProjectiveFiltration.val_mul52 _ (pow_mem (hAux _) k) hRegular2,
      FrobeniusProjectiveFiltration.valuation_pow2 _ (hAux _), h.ev_eq_matrix_expression, hGt1, hGt2] at this
  · obtain ⟨N', s, hs, hsSpec, hH, hq⟩ := mm
    refine ⟨N', s, hs, hsSpec, hH, fun a ha => ?_⟩
    obtain ⟨-, a0, -, -, hTy1, hTy2, hρ, -⟩ := D.ty
    obtain ⟨Q, -, hDiv⟩ := D.div
    obtain ⟨⟨-, hT, -, n0, -, rat⟩, ok⟩ := ok
    obtain ⟨root, hRoot⟩ := ok L hL
    obtain ⟨S0, hS0Spec⟩ := truncated_block_and_nonvanishing sys hLPos.ne' hT n0
    have S1 : ThetaShiftRelations (2 * L) (G.ζ L) (G.U' L) := ThetaShiftRelations.comap2 G.j G.j.injective (by
      simpa only [root, fun a => (hRoot a).2] using S0)
    have hUSpec : NonvanishingOnShiftCosets (2 * L) (G.U' L) := fun a => (hS0Spec a).imp fun m hm c => hm (by rw [← (hRoot _).2, c, map_zero])
    have hXiNe : ξ I.z ≠ 0 := fun c => D.ne (by rw [← h.ev_eq_matrix_expression, c, FrobeniusProjectiveFiltration.val_zero2])
    have hFourA : BoundedWittIndex L ((4 : ℤ) • a) := ⟨a, ha, fun j => rfl⟩
    have hShift : ∀ η, BoundedWittIndex L ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η) := fun η =>
      boundedWeight_of_wt_eq hFourA (by rw [map_add, map_smul wt (2 * L : ℤ), wt_embed, smul_zero, add_zero])
    obtain ⟨o, μ, hμ, hMuSpec⟩ := boundedWeight_iff.1 hFourA
    have := isLocalRing_localHull_inf (E := G.K L T ξ) h hw
    have key : ∀ V : ValuationSubring 𝕃, unitDenominatorSubring (G.K L T ξ) ev w ⊓ (G.K L T ξ).toSubring ≤ V.toSubring →
        ∃ (η : AuxVar2 g) (D : ℕ) (k : ℤ), 0 < D ∧ (∀ η', V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η')) ≤
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η))) ∧
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η)) ^ D = V.valuation (ξ I.z) ^ k := fun V hV => by
      obtain ⟨ψ, t⟩ := S1.exists_valuation_maxima V.valuation hUSpec (by omega) (valuation_eq_one_of_mul_eq_one7 V (ofNat_mem V 2)
        (hV ⟨mem_localHull_of_unit_mul (k := 2) (by simpa using v2) (by simpa using one_mem (integralHull T)), (G.K L T ξ).inv_mem (ofNat_mem _ 2)⟩)
        (mul_inv_cancel₀ two_ne_zero))
      have base : ∀ o c, ∃ n : ℤ, ψ ((L : ℤ) • toGeometricPoint3 c + (L : ℤ) • (4 : ℤ) • -weightLift g (pairSupportIndicator o)) ^ a' (none, c₁) =
          V.valuation (ξ I.z) ^ n := fun o c => by
        obtain ⟨η, hη⟩ := t.ex ((L : ℤ) • toGeometricPoint3 c + (L : ℤ) • (4 : ℤ) • -weightLift g (pairSupportIndicator o))
        obtain ⟨c', k, hkSpec, hk⟩ := exists_pow_eq_thetaCoord sys hT n0 hκ hLPos.ne' hKappa o (c + (2 : ℤ) • η)
        have eq : V.valuation (G.U' L ((L : ℤ) • toGeometricPoint3 (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -weightLift g (pairSupportIndicator o))) =
            V.valuation (ξ (I.u (o, c'))) := valuation_eq_of_pow_eq _ hkSpec (G.j.injective (by
          rw [map_pow, map_pow, (hRoot _).2, hk, ← hTy1]; exact congrArg (· ^ k) (rat _).2.symm))
        rw [show (L : ℤ) • toGeometricPoint3 c + (L : ℤ) • (4 : ℤ) • -weightLift g (pairSupportIndicator o) + (2 * L : ℤ) • toGeometricPoint3 η =
          (L : ℤ) • toGeometricPoint3 (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -weightLift g (pairSupportIndicator o) by (try simp only [to_geometric_point_add, embed_sub, embed_neg2, embed_zsmul, to_geometric_point_zero]) <;> module, eq] at hη
        have nz : (o, c') ∉ Z' := fun m => t.ne _ (by rw [← hη, hTy2 _ m, map_zero])
        refine ⟨a' (o, c'), ?_⟩
        rw [← hη, ← map_pow, (hρ _ nz).1, map_mul, map_pow,
          valuation_eq_one_of_mul_eq_one7 V (hV ⟨x _, hXiMem _⟩) (hV ⟨x _, hXiMem _⟩) (hρ _ nz).2, mul_one, zpow_natCast]
      obtain ⟨D', D_one_pos, hD⟩ := t.span_bounded_elements_eq_top (by exact_mod_cast hL) (by omega) ((4 : ℤ) • -weightLift g (pairSupportIndicator o))
        ((Valuation.ne_zero_iff _).2 hXiNe) _ fun c => ⟨by
          simpa only [weightVector_none_eq_zero, neg_zero, smul_zero, add_zero] using base none c, base o c⟩
      obtain ⟨k, hk⟩ := hD (pp ((4 : ℤ) • a)) (-μ) (by rwa [abs_neg])
      rw [t.congr (b := (4 : ℤ) • a)
        (by simp only [map_add, map_smul, map_neg, pp_embed, pp_weightVector, neg_zero, smul_zero, add_zero])
        (by rw [hMuSpec]; simp only [map_add, map_smul, map_neg, wt_embed, wt_weightVector]; module)] at hk
      obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • a)
      exact ⟨η, _, k, Nat.mul_pos D_one_pos a0, fun η' => (t.le _ η').trans hη.ge, by rw [hη, hk]⟩
    let ι := {φ : G.K L T ξ →ₐ[baseKernel T] 𝕃 // ∃ σ : 𝕃 ≃ₐ[baseKernel T] 𝕃, upper_companion (G.K L T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      IsValuationCompatible T (G.K L T ξ) ev w (uniformHeightOrSubspace.bracket2 O σ)}
    choose σ s1 s2 hBaseBlock using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, hZSpec⟩⟩
    obtain ⟨η, D', k, D_one_pos, f, f1, f2, hEtaSpec, hFSpec⟩ := exists_unit_mul_pow_eq_of_valuations _ hXiNe _ key (fun i : ι => uniformHeightOrSubspace.bracket2 O (σ i))
      (fun i => le_trans inf_le_left (unitDenominatorSubring_le (basis_mem_conj_valuationSubring hO _) (hBaseBlock i))) (fun i => (valuation_comap_lt_one_iff O _ _).2 (s2 i)) fun η D k hi => by
        have hDivMem := (G.K L T ξ).div_mem (pow_mem (e2 _ (hShift η)) D) (zpow_mem (hXiMem I.z) k)
        have u1 : T 0 ^ X ^ c * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η) ∈ unitDenominatorSubring (G.K L T ξ) ev w :=
          mem_localHull_of_unit_mul hValOne (hMulMem2 (hU _ (hShift η) _ (.inr le_rfl)).2)
        obtain ⟨j, hj⟩ : ∃ j : ℕ, T 0 ^ j / ξ I.z ^ k ∈ unitDenominatorSubring (G.K L T ξ) ev w := by
          obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · refine ⟨j, ?_⟩
            rw [zpow_natCast, ← div_pow, div_eq_of_eq_mul hXiNe (hDiv.trans (mul_comm _ _))]
            exact pow_mem (FrobeniusProjectiveFiltration.aeval_mem _ x Q) j
          · refine ⟨0, ?_⟩
            rw [_root_.zpow_neg, zpow_natCast, pow_zero, div_inv_eq_mul, one_mul]; exact pow_mem (x _) j
        refine ⟨mem_of_pow_mul_mem_of_galois H h hw hO hDivMem (k := X ^ c * D + j) ?_ fun ρ t => ?_, hDivMem⟩
        · have := mul_mem (pow_mem u1 D) hj
          rw [mul_pow, ← pow_mul] at this
          rw [pow_add]; convert this using 1; ring
        · have le := unitDenominatorSubring_le (basis_mem_conj_valuationSubring hO ρ) t
          rcases (((uniformHeightOrSubspace.bracket2 O ρ).valuation_le_one_iff _).2 (le (x I.z))).eq_or_lt with c | c
          · obtain ⟨η', D', k', D1, top, eq⟩ := key _ (le_trans inf_le_left le)
            rw [c, _root_.one_zpow, pow_eq_one_iff_of_nonneg zero_le' D1.ne'] at eq
            refine ((uniformHeightOrSubspace.bracket2 O ρ).valuation_le_one_iff _).1 ?_
            rw [map_div₀, map_zpow₀, c, _root_.one_zpow, div_one, map_pow]
            exact pow_le_one' ((top η).trans eq.le) D
          · have c' := (valuation_comap_lt_one_iff O _ _).1 c
            have e := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c', t⟩) ⟨_, hDivMem⟩
            exact (congrArg (· ∈ O) e).mp (hi ⟨_, ρ, rfl, c', t⟩)
    have le := unitDenominatorSubring_le (coord_mem_of_over hO) hZSpec
    refine ⟨η, D', k, ⟨D_one_pos, ?_⟩, hq a η D' k ha ⟨D_one_pos, ?_⟩⟩
    · rw [← map_pow, ← hFSpec, map_mul, map_zpow₀, valuation_eq_one_of_mul_eq_one7 O (le f1.1) (le f2.1) (mul_inv_cancel₀ hEtaSpec), one_mul]
    · obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, k = i - j := ⟨k.toNat, (-k).toNat, (Int.toNat_sub_toNat_neg k).symm⟩
      have hMulMem := mul_mem (pow_mem (hAuxHyp _ (hShift η)).2 D') (pow_mem (hAux I.z) j)
      have hMulMem3 := mul_mem (pow_mem (pow_mem hFiltration e) D') (pow_mem (hAux I.z) i)
      have e' : f * ((T 0 ^ e) ^ D' * ξ I.z ^ i) =
          (T 0 ^ e * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η)) ^ D' * ξ I.z ^ j := by
        rw [mul_pow, ← hFSpec, zpow_sub₀ hXiNe, zpow_natCast, zpow_natCast]; field_simp
      have := le_antisymm (valuation_le_of_mul_eq2 h hw f1.1 hMulMem hMulMem3 e') (valuation_le_of_mul_eq2 h hw f2.1 hMulMem3 hMulMem (by rw [← e', inv_mul_cancel_left₀ hEtaSpec]))
      rw [FrobeniusProjectiveFiltration.val_mul52 _ (pow_mem (hAuxHyp _ (hShift η)).2 D') (pow_mem (hAux I.z) j),
        FrobeniusProjectiveFiltration.val_mul52 _ (pow_mem (pow_mem hFiltration e) D') (pow_mem (hAux I.z) i), FrobeniusProjectiveFiltration.valuation_pow2 _ (hAuxHyp _ (hShift η)).2,
        FrobeniusProjectiveFiltration.valuation_pow2 _ (pow_mem hFiltration e), FrobeniusProjectiveFiltration.valuation_pow2 _ hFiltration, FrobeniusProjectiveFiltration.valuation_pow2 _ (hAux _), FrobeniusProjectiveFiltration.valuation_pow2 _ (hAux _), h.ev_eq_matrix_expression,
        (gt.2 _ (hShift η)).2, mul_pow, mul_assoc, map_mul, map_mul w.valuation (_ ^ D') (_ ^ i),
        mul_right_inj' ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ (pow_ne_zero _ t0))), map_mul, map_pow, map_pow,
        map_pow] at this
      have s0 := (Valuation.ne_zero_iff w.valuation).2 D.ne
      rw [zpow_sub₀ s0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ s0), this]

end MixedShimura2.ValuationGaloisDescent
