/- Reading edition
Compares valuations under specializations over a transcendence basis and constructs kernel
test bounds from branch data. Assembles these with the growth lift to prove the uniform
order statement.
-/

import P.PureShimura.P.PolynomialGrowthLiftSubrings
import P.PureShimura.D.DerivationValuationOrders
import P.Siegel.T.TranscendenceInputAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.IsNoetherNormal
open Siegel2.FrobeniusProjectiveFiltration PureShimura2.N
variable {σ K L : Type} [Field K] [Field L] [CharZero L] [IsAlgClosed L] [Fintype σ] {n : ℕ} {T : σ → L}
  {W : ValuationSubring ℂ} {q : integralHull T →+* ℂ} {V : ValuationSubring L}

theorem composeLeft (hT : IsTranscendenceBasis ℚ T) (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1))
    {α β : L} (ha : α ∈ integralHull T) (hb : β ∈ integralHull T) (exists_injective_family_of_distinct_fibers : W.valuation (val q β) ≠ 0)
    (h : ∀ O, thetaChar (intPolyEval T) V O → O.valuation α ≤ O.valuation β) : W.valuation (val q α) ≤ W.valuation (val q β) ∧
      (W.valuation (val q α) = W.valuation (val q β) → ∀ O, thetaChar (intPolyEval T) V O → O.valuation α = O.valuation β) := by
  have := hT.isAlgebraic_field
  have hBetaNeZero : β ≠ 0 := fun e => exists_injective_family_of_distinct_fibers (by rw [e, val_zero2, map_zero])
  obtain ⟨w, hwCond, hWidthBound, hwAux⟩ := lower_of_forall_mem (has_small_quotient_adjoin hT.1) (aeval_mem V fun i => (hq ⟨_, var_mem_integral_hull T i⟩).2.1) (f := α / β) fun O t =>
    O.mem_of_valuation_le_one _ (map_div₀ O.valuation α β ▸ div_le_one_of_le₀ (h O t) zero_le)
  have a1 := mem_integral_hull_iff_integral.2 hwCond
  have a2 := mem_integral_hull_iff_integral.2 hwAux
  have e : w * α = w * (α / β) * β := by field_simp
  have e' := congrArg (fun b => W.valuation (val q b)) e
  simp only [val_mul52 q a1 ha, val_mul52 q a2 hb, map_mul] at e'
  rw [val_of_cleared_denominator q a1, (valuation_le_one_of_mem4 (hq _).1).eq_or_lt.resolve_right fun l => ((hq ⟨w, a1⟩).2.2.2 l).ne hWidthBound, one_mul, val_of_cleared_denominator q a2] at e'
  refine ⟨e'.trans_le (mul_le_of_le_one_left' (valuation_le_one_of_mem4 (hq _).1)), fun p O t => ?_⟩
  have := congrArg O.valuation e
  rwa [map_mul, map_mul, (valuation_le_one_of_mem4 (thetaChar.mem_of_mem_polyImage t a1)).eq_or_lt.resolve_right fun l => (t.2 _ hwCond l).ne hWidthBound,
    (valuation_le_one_of_mem4 (thetaChar.mem_of_mem_polyImage t a2)).eq_or_lt.resolve_right fun l => ((hq ⟨_, a2⟩).2.2.1 (t.2 _ hwAux l)).ne
      (mul_right_cancel₀ exists_injective_family_of_distinct_fibers (by rw [← e', p, one_mul])), one_mul, one_mul] at this

theorem hcLe2 (key_lemma_holds : InertiaAutomorphismRoot) (fac : InertiaFixedValuationPower) {j : K →+* L} {Ψ : Finset K} {N e A E : ℕ} {a : K → ℕ} {t : Fin n → K} {i₀ : σ} {f : Fin n → σ}
    (hT : IsTranscendenceBasis ℚ T) (e0 : 0 < e) (hEPos6 : 0 < E) (hΨ : ∀ ψ ∈ Ψ, N * ψ ∈ integralHull t)
    (he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ)
    (hf : ∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i))
    (hq : ∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) (q0 : val q (T i₀) ≠ 0)
    (hValLtOne14 : W.valuation (val q (T i₀)) < 1) (hN : W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1)
    (ha : ∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) :
    KernelTestBounds j {O | thetaChar (intPolyEval T) V O} (T i₀ ^ (e * E)) A N a t Ψ := by
  have := hT.isAlgebraic_field
  have : Nonempty σ := ⟨i₀⟩
  have hCoordMem := var_mem_integral_hull T i₀
  have p0 : 0 < W.valuation (val q (T i₀)) := zero_lt_iff.2 (W.valuation.ne_zero_iff.2 q0)
  have pl := fun a b : ℕ => pow_le_pow_iff_right_of_lt_one₀ (m := a) (n := b) p0 hValLtOne14
  have az : ∀ ψ ∈ Ψ, N * j ψ ∈ integralHull T := fun ψ m => mem_integral_hull_iff.2 fun O o => by
    have := mem_integral_hull_iff.1 (hΨ ψ m) (O.comap j) fun i => show j _ ∈ O from (hf i).2 ▸ mul_mem (pow_mem (o _) _) (o _)
    rwa [ValuationSubring.mem_comap, map_mul, map_natCast] at this
  rw [Nat.cast_mul, map_mul] at hN
  have hValOneTransfer : ∀ m : ℕ, W.valuation m = 1 → V.valuation m = 1 := fun m h => (valuation_natCast_le_one20 _ m).eq_or_lt.resolve_right fun l =>
    ((hq m).2.2.1 l).ne (by rwa [map_natCast])
  have n1 : ∀ O, thetaChar (intPolyEval T) V O → O.valuation N = 1 := fun O t => (valuation_natCast_le_one20 _ N).eq_or_lt.resolve_right fun l =>
    (t.2 _ (mem_integral_hull_iff_integral.1 (natCast_mem _ N)) l).ne (hValOneTransfer N (eq_one_of_mul_eq_one_of_le (valuation_natCast_le_one20 _ _) (valuation_natCast_le_one20 _ _) hN))
  have hValMulN : ∀ O, thetaChar (intPolyEval T) V O → ∀ b, O.valuation (N * b) = O.valuation b := fun O t b => by rw [map_mul, n1 O t, one_mul]
  have hValPowMul : ∀ (O : ValuationSubring L) c, O.valuation (T i₀ ^ (e * E)) ^ c = O.valuation (T i₀ ^ (e * E * c)) := fun O c => by
    rw [pow_mul _ (e * E), map_pow _ _ c]
  have qp : ∀ c, W.valuation (val q (T i₀ ^ c)) = W.valuation (val q (T i₀)) ^ c := fun c => by rw [valuation_pow2 q hCoordMem, map_pow]
  have u1 : ∀ ψ ∈ Ψ, (∀ O, thetaChar (intPolyEval T) V O → O.valuation (j ψ) ≤ O.valuation (T i₀ ^ (e * E * a ψ))) →
      WittMultiIndex j {O | thetaChar (intPolyEval T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m h O t => by
    rw [hValPowMul, ← hValMulN O t]
    exact (composeLeft hT hq (az ψ m) (pow_mem hCoordMem _) (qp _ ▸ pow_ne_zero _ p0.ne') fun O t => (hValMulN O t _).trans_le (h O t)).2
      ((ha ψ m).2.trans (qp _).symm) O t
  have hValPowerTransfer : ∀ ψ ∈ Ψ, ∀ c, (∀ O, thetaChar (intPolyEval T) V O → O.valuation (j ψ) = O.valuation (T i₀ ^ c)) →
      WittMultiIndex j {O | thetaChar (intPolyEval T) V O} (T i₀ ^ (e * E)) (a ψ) ψ := fun ψ m c h => u1 ψ m fun O t => by
    have := (composeLeft hT hq (pow_mem hCoordMem c) (az ψ m) ((ha ψ m).2 ▸ pow_ne_zero _ p0.ne') fun O t => ((hValMulN O t _).trans (h O t)).ge).1
    rw [qp, (ha ψ m).2, pl] at this
    rw [h O t, map_pow, map_pow]
    exact pow_le_pow_of_le_one zero_le (valuation_le_one_of_mem4 (thetaChar.mem_of_mem_polyImage t hCoordMem)) this
  refine ⟨fun O t => valuation_le_one_of_mem4 (thetaChar.mem_of_mem_polyImage t (pow_mem hCoordMem _)), fun O t => O.mem_of_valuation_le_one _ (by rw [map_inv₀, n1 O t, inv_one]),
    fun O t i => ?_, fun ψ m => (ha ψ m).1, fun ψ m h => u1 ψ m fun O t => hValPowMul O _ ▸ h O t,
    fun ψ m c h => hValPowerTransfer ψ m _ fun O t => (h O t).trans (hValPowMul O c), fun ψ m ψ' m' d l => ?_, fun ψ m u h => ?_⟩
  · rw [hValPowMul, (hf i).2, map_mul]
    exact mul_le_of_le_one_right' (valuation_le_one_of_mem4 (thetaChar.mem_of_mem_polyImage t (var_mem_integral_hull T _)))
  · have := W.valuation.map_sub_le (ha ψ m).2.le ((ha ψ' m').2.trans_le ((pl _ _).2 (Nat.mul_le_mul_left _ l)))
    rw [← val_sub19 q (az ψ m) (az ψ' m'), ← mul_sub, ← map_sub, (ha _ d).2, pl] at this
    exact Nat.le_of_mul_le_mul_left this (mul_pos e0 hEPos6)
  refine (fac σ L T hT i₀ V (j ψ) (e * E * A) (fun i => (hq ⟨_, var_mem_integral_hull T i⟩).2.1)
    (fun z => pow_ne_zero _ p0.ne' (by rw [← (ha ψ m).2, z, mul_zero, val_zero2, map_zero]))
    (hValOneTransfer _ (eq_one_of_mul_eq_one_of_le (valuation_natCast_le_one20 _ _) (valuation_natCast_le_one20 _ _) ((mul_comm _ _).trans hN))) (fun O t => ⟨mem_of_unit_mul_mem4 (n1 O t) (thetaChar.mem_of_mem_polyImage t (az ψ m)),
      fun g hg => ?_⟩) fun O t => O.mem_of_valuation_le_one _ (map_div₀ O.valuation _ _ ▸ div_le_one_of_le₀ (hValPowMul O A ▸ h O t) zero_le)).elim
    fun c h => hValPowerTransfer ψ m c fun O t => (h.2 O t).trans (map_pow _ _ _).symm
  obtain z | l := (valuation_le_one_of_mem4 (thetaChar.mem_of_mem_polyImage t hCoordMem)).eq_or_lt
  · obtain ⟨π, hπ, o⟩ := t.1
    exact u O t (by rw [map_pow, z, one_pow]) g.toRingEquiv (mem_inertia_of_over (has_small_quotient_adjoin hT.1) hπ o hg) fun i => show g _ = _ by
      rw [(hf i).2, map_mul, map_pow, alg_equiv_fixes_var, alg_equiv_fixes_var]
  · obtain ⟨κ, hKappaCond, hKappaAddTwo, -, hLower⟩ := key_lemma_holds σ L T hT i₀ e O {j ψ} g.toRingEquiv e0 (thetaChar.over t l) (alg_equiv_fixes_var g) fun b hb => hg b (mem_integral_hull_iff_integral.1 hb)
    exact (hLower _ (Finset.mem_singleton_self _)).trans (he κ (fun i => by
      rw [(hf i).2, mul_assoc, pow_mul, map_mul, map_pow, hKappaCond, hKappaAddTwo _ (hf i).1]) ψ m)

theorem growth_lift_assembly : TowerCompletionAssembly := by
  intro key_lemma_holds fac sh n K _ _ _ x Φ hx hΦ
  classical
  obtain ⟨Ψ, B, N, sub, hNPos, hΨ, hB, H⟩ := polynomialGrowthLift_of_algebraicIndependent sh n x Φ hx hΦ
  obtain ⟨M, M0, hM⟩ := exists_uniformizer8 ((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ (Ψ ∪ B)) Prod.fst Prod.snd
  choose! s _ hs using fun (t : Fin n → K) b (h : b ∈ integralHull t) => conj h
  have hNMPos := mul_pos hNPos M0
  refine ⟨Ψ, _, (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial, sub, hNMPos,
    Nat.factorial_pos _, hΨ, fun a => (H a).imp fun t htSpec => ?_⟩
  have hMemTransfer : ∀ b ∈ integralHull x, b ∈ integralClosureSubring t := fun b h => mem_rational_hull_iff.2 fun O o r => mem_integral_hull_iff.1 h O (htSpec.int O o (by simpa using r (N : ℚ)⁻¹))
  have mt := Fintype.mem_piFinset.2 htSpec.mem
  have az : ∀ b ∈ Ψ ∪ B, (N * M : ℕ) * b ∈ integralHull t := fun b h => by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ N) (hM (t, b) (Finset.mem_product.2 ⟨mt, h⟩)
      (hMemTransfer b ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b))))
  have hLeftFamily := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨algebraicIndependent_of_integral_closure hx fun i => hMemTransfer _ (var_mem_integral_hull x i), htSpec.mem, hLeftFamily, fun L _ _ _ j => ?_⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (((Fintype.piFinset fun _ : Fin n => Ψ) ×ˢ Ψ).sup
      fun p => (s p.1 ((N * M : ℕ) * p.2)).card).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    have := remaining_condition ((s t ((N * M : ℕ) * ψ)).image j) (fun i => Finset.mem_image.2 (hs t _ (hLeftFamily ψ m) L j (ι ^ i) fun k => pow_apply_eq_self (h k) i))
      (Finset.card_image_le.trans (Finset.le_sup (f := fun p : (Fin n → K) × K => (s p.1 ((N * M : ℕ) * p.2)).card)
        (b := (t, ψ)) (Finset.mem_product.2 ⟨mt, m⟩)))
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hNMPos.ne') this
  refine ⟨fun ι h => ⟨he ι h, (htSpec.exists_iterated_contraction L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E hT hEPos6 hf hq q0 hValLtOne14 hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact htSpec.ord L j _ _ A ((hcLe2 key_lemma_holds fac hT (Nat.factorial_pos _) hEPos6 hLeftFamily he hf hq q0 hValLtOne14 hN ha).mono hNMPos (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

theorem statement_holds : TowerCompletionExists := growth_lift_assembly key_lemma_holds valuation_eq_generator_pow everyAtom.shear_to_monic_leading_term

end PureShimura2.H.IsNoetherNormal
