/- Reading edition
Combines holomorphic function hypotheses with reduction, evaluation and positivity inputs
to prove the valuation transfer implication, and similarly assembles the Hecke valuation
decay implication from its constituent statements.
-/

import P.PureShimura.N.NilpotentCurvesAndBlockBounds
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.P.PadicExpansionStatementInterfaces
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Q
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K Filter Topology
open Transfer4 (CoordDual digitIndex logT)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ}
variable [Fact p.Prime] {e : Environment D C p}
theorem valuation_transfer_proof (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) : valuationTransferImplication := fun red ln hLocalData hEvalBounded pos tensorEval li nb D C g selectionMatrix => by
  obtain ⟨c₁, h, red⟩ := red D C g selectionMatrix
  obtain ⟨c₂, -, pos⟩ := pos D C g selectionMatrix
  obtain ⟨c₃, -, tensorEval⟩ := tensorEval D C g selectionMatrix
  obtain ⟨c₄, -, li⟩ := li D C g selectionMatrix
  obtain ⟨extraConst, -, nb⟩ := nb D C g selectionMatrix
  refine ⟨c₁ + c₂ + c₃ + c₄ + extraConst, by omega, fun p _ e o c M k Λ P Δ ρ U ev g y E U' altEval g' y' E' m r u a u' a' => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M k
  replace nb := (nb p e o (by omega) Λ P Δ).2 ρ
  obtain ⟨-, P₀, n0, a0⟩ := Δ.properties_of_route
  obtain ⟨i, f₀, cd, -⟩ := e.approxData.fn 3 Δ.c a0.1
  replace tensorEval := tensorEval p e o (by omega) M k P₀ Δ.c _ _ ((MvPowerSeries.map e.ι).comp Δ.F) m a0 i f₀ cd
  obtain ⟨-, e2, hEvalAux⟩ := hEvalBounded p e.toLoc Δ.m
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 fact_prime.pos
  have hrZeroCond := (inv_pos.2 p0).trans_le r
  have hEvalCoord : ∀ (v : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) i,
      v.toRingHom.comp (MvPowerSeries.map e.ι) (.X i) = v (.X i) := fun v i => congrArg v (MvPowerSeries.map_X _ _)
  have hAuxEstimate : ∀ κ f, CoordDual C e.v M κ f → ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, ActiveKeysBounded e.H e.μ Λ Z → Condition e B Z → SlotIndex U g Z Q →
      HasLocalFactorNetwork M k Q x F → budget C e.v κ f x ≤ p ^ (-A)) → ∀ U' altEval g' y' E', Δ.On2 ρ U' altEval g' → HasLocalFactorNetwork M k U' y' E' →
        budget C e.v κ f y' ≤ ρ ^ (A / B) := fun κ f b A B importedConstantZero h U' altEval g' y' E' u' a' => by
    obtain ⟨G, hG⟩ := tensorEval κ f b
    have v : ∀ (w : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) Q g x F, Δ.On2 ρ Q (w.toRingHom.comp
        (MvPowerSeries.map e.ι)) g → HasLocalFactorNetwork M k Q x F → budget C e.v κ f x = e.v.ν (w G).1 := fun w Q g x F u a => by
      have := hG w Q _ x F (((red _ _).2 ((red _ _).2 n0.1).1).2.1 Q (.inl u.1)) u.2.2.2.2.2 a
      rw [budget_eq_valuation_quotient this.1, this.2]
    obtain ⟨w, rfl⟩ := e2 ev u.2.1
    obtain ⟨w', rfl⟩ := e2 altEval u'.2.1
    refine (v w' _ _ _ _ u' a').trans_le (hEvalAux G w w' A ρ B importedConstantZero ((pow_le_of_le_one (inv_pos.2 p0).le (r.trans u.2.2.2.1.le)
      importedConstantZero.ne').trans r) u.2.2.2.1 (fun i => ((congrArg e.v.ν (sub_eq_add_neg _ _)).trans_le (e.v.add7 _ _)).trans (max_le
        (hEvalCoord w' i ▸ u'.2.2.1 i) ((e.v.ν.map_neg _).trans_le (hEvalCoord w i ▸ u.2.2.1 i)))) fun w'' d => ?_)
    obtain ⟨Z, Q, g'', l, s, q, n⟩ := ((nb U _ g u).2 r).2 B (w''.toRingHom.comp (MvPowerSeries.map e.ι)) importedConstantZero
      (fun x => (congrArg w'' (MvPowerSeries.map_C _ _)).trans (w''.commutes _)) fun i => by rw [hEvalCoord, hEvalCoord]; exact d i
    obtain ⟨x, F, b⟩ := (p1 M k U y E m a).2.1 Q q.1.1 n.2.2.2.2.2.2.1
    exact (v w'' _ _ _ _ n b).symm.trans_le (h Z Q x F l s q b)
  have hYData := (p2 U g (nb U ev g u).1).1 M k y E a
  have hBaseCoord := fun i => ((ho D).2.1 _ ((C.base 3 three_pos dvd_rfl).1.holomorphic i).1).1
  have t1 : ∀ κ f, CoordDual C e.v M κ f → ∀ n : ℕ, (∀ Z w, ActiveKeysBounded e.H e.μ Λ Z → IsNilpotentFrameCurve e.toTaggedSlotIndex (g⁻¹ * E) Z w →
      (fun z => f (w z)) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ n) → ∀ U' altEval g' y' E', Δ.On2 ρ U' altEval g' → HasLocalFactorNetwork M k U' y' E' →
        budget C e.v κ f y' ≤ ρ ^ n := fun κ f b n h U' altEval g' y' E' u' a' => by
    have l := (Real.continuousAt_const_rpow hrZeroCond.ne').tendsto.comp
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (n : ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [one_mul, Real.rpow_natCast] at l
    refine ge_of_tendsto' l fun B => (hAuxEstimate κ f b ((B + 1) * n : ℕ) (1 + (B + 1)) (by positivity) (fun Z Q x F l s q d => ?_)
      U' altEval g' y' E' u' a').trans_eq (congrArg (ρ ^ ·) (by simp only [Function.comp]; push_cast; ring))
    obtain ⟨Z, s₀, rfl⟩ := exists_scaled_of_blockBound_add s
    obtain ⟨w, t⟩ := exists_nilpotentCurve ln hYData s₀.1
    obtain ⟨i, ch, hS⟩ := li U g y E Z w m (nb U ev g u).1 a s₀ t
    obtain ⟨S, s1, s2⟩ := hS κ f b
    obtain ⟨v, hVSpec⟩ := exists_eval_at_prime_pow hEvalBounded e.toLoc B
    obtain ⟨S, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 fun j (q : j < n) => Subtype.ext (coeff_eq_zero_of_isBigO_pow s1 (by
      simpa only [div_eq_mul_inv, mul_one, Function.comp_apply] using (h Z w (fun i z => l i (mul_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.2 fact_prime.ne_zero)) z)) t).mul (((((hBaseCoord i y ch.1).tendsto.comp (nilpotentCurve_tendsto ln hYData t)).pow κ).inv₀
          (pow_ne_zero κ ch.2.1)).isBigO_one ℝ)) j q)
    have := s2 v Q x F (hVSpec ▸ q) d
    rw [budget_eq_valuation_quotient this.1, this.2, map_mul, map_pow, Real.rpow_neg p0.le, Real.rpow_natCast, ← inv_pow, ← e.v.hp.2, pow_mul,
      ← map_pow e.v.ν, ← hVSpec, ← map_pow e.v.ν]
    exact (map_mul _ _ _).trans_le (mul_le_of_le_one_right (e.v.ν.nonneg _) (valuation_le_one_of_mem6 (v S)))
  refine ⟨fun S cl h Z w l t => ?_, fun κ f b => ⟨fun n o => t1 κ f b n (fun Z w _ t => (o.comp_tendsto
    (nilpotentCurve_tendsto ln hYData t)).trans ((nilpotentCurve_sub_isBigO ln hYData t).norm_norm.pow n)) U' altEval g' y' E' u' a',
      fun A B importedConstantZero h => hAuxEstimate κ f b A B importedConstantZero h U' altEval g' y' E' u' a'⟩⟩
  have hOtherLocal := (nb U' altEval g' u').1
  have hOtherYData := (p2 U' g' hOtherLocal).1 M k y' E' a'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  refine (eventually_mem_and_vanishing ln ho hOtherYData t).mono fun z q => by_contra fun n => ?_
  obtain ⟨κ, f, b, hFCond, f1⟩ := (hLocalData D C p e.v k₀ M wt m.1 m.2.1).2.2.1 S cl _ q.1 n
  obtain ⟨j, hj⟩ := exists_prime_pow_scaled_small e.toLoc Z (pow_pos (inv_pos.2 p0) 1)
  have s : Condition e 1 ((p : ℂ) ^ j • Z) := ⟨scheme_bound_of_valuation_and_height t.1 _, hj⟩
  obtain ⟨i, ch, hS⟩ := li U' g' y' E' _ _ m hOtherLocal a' s (nilpotentCurve_smul t _)
  obtain ⟨T, s1, s2⟩ := hS κ f b
  obtain rfl : T = 0 := powerSeries_eq_zero_of_eval_eq_zero hEvalBounded fun v _ => by
    obtain ⟨Q, q⟩ := ((p2 U' g' hOtherLocal).2 _ (blockBound_smul_integral s (v .X))).1
    obtain ⟨_, _, n⟩ := ((nb U' altEval g' u').2 r).1 _ Q (blockBound_smul_integral s (v .X)) q fun i z => (activeKeys_smul (activeKeys_smul l _) _ i z).2
    obtain ⟨x, F, d⟩ := (p1 M k U' y' E' m a').2.1 Q q.1.1 n.2.2.2.2.2.2.1
    have := s2 v Q x F q d
    exact Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hrZeroCond.le u.2.2.2.1) fun j =>
      ((budget_eq_valuation_quotient this.1).trans (congrArg _ this.2)).symm.trans_le (t1 κ f b j (fun Z w l t => (Asymptotics.isBigO_zero _ _).congr'
        ((h Z w l t).mono fun z m => (f1 _ m).symm) .rfl) Q _ _ x F n d)).antisymm (e.v.ν.nonneg _)))
  have hComplexPPowNeZero : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 fact_prime.ne_zero)
  exact hFCond (q.2 f b.1.1 (((((continuous_id.div_const ((p : ℂ) ^ j)).tendsto' 0 0 (zero_div _)).eventually
    ((eventually_zero_iff_series_zero s1).2 (map_zero _))).and (((hBaseCoord i y' ch.1).tendsto.comp (nilpotentCurve_tendsto ln hOtherYData t)).eventually_ne ch.2.1)).mono
      fun z d => (div_eq_zero_iff.1 (by simpa only [id, div_mul_cancel₀ z hComplexPPowNeZero, Function.comp_apply] using d.1)).resolve_right (pow_ne_zero κ d.2)))
theorem valuation_decay_proof : valuationDecayImplication := fun red _ pr pos nb hConst8 hk D C g selectionMatrix => by
  obtain ⟨c₁, h, red⟩ := red D C g selectionMatrix
  obtain ⟨c₂, -, pos⟩ := pos D C g selectionMatrix
  obtain ⟨c₃, -, nb⟩ := nb D C g selectionMatrix
  obtain ⟨c₄, -, hConst8⟩ := hConst8 D C g selectionMatrix
  obtain ⟨extraConst, -, hk⟩ := hk D C g selectionMatrix
  refine ⟨2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + extraConst), by omega, fun p _ e o c M k k' Λ P P' Δ Δ' r j a A U U' A' v₁ v₂ v₃ hInputCond
    g₁ g₂ g₃ g₄ y E y' E' m hrZeroCond hb u₁ secondSeq u₃ u₄ mv b a₁ a₄ κ f n F or => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  replace hConst8 := hConst8 p e o (by omega) M
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 fact_prime.one_lt
  have p0 := one_pos.trans p1'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hrZeroCond
  have ρ : (p : ℝ)⁻¹ ≤ p ^ (-1 / r : ℝ) := (Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le p1'.le (by
    rw [neg_div, neg_le_neg_iff]; exact div_le_self zero_le_one r1))
  have rr : ∀ {P A U : CoordinateFamily e}, IntegralChangeOfBasis P A → IntegralChangeOfBasis P U → IntegralChangeOfBasis A U := fun a b => ((red _ _).2 ((red _ _).2 a).1).2.1 _ (.inl b)
  obtain ⟨x, G, a₂⟩ := (p1 M k A y E m a₁).2.1 U (rr u₁.1 secondSeq.1) secondSeq.2.2.2.2.2.2.1
  obtain ⟨x', G', a₃⟩ := (p1 M k' A' y' E' m a₄).2.1 U' (rr u₄.1 u₃.1) u₃.2.2.2.2.2.2.1
  obtain ⟨α, hAlphaPointwise, hAlphaBound, hAlphaAux⟩ := (p1 M k' U' x' G' m a₃).2.2 j U k x G mv a₂
  obtain ⟨N, Ψ, hPsiBound, hThetaHeight, hFirstThetaCoord, hSecondThetaCoord⟩ := pr D C p e.v j a M κ f _ m hb F ⟨α, hAlphaPointwise⟩
  have l₂ := ((nb P Δ).2 _ U v₂ g₂ secondSeq).1
  have l₃ := ((nb P' Δ').2 _ U' v₃ g₃ u₃).1
  have q := TriBits.bounded_mul4 (TriBits.nonsing_inv (isLatticeAutomorphism_of_mem_group secondSeq.2.2.2.2.1)) (isLatticeAutomorphism_of_mem_group u₃.2.2.2.2.1)
  have hXMem : ∀ {k Q h x G}, HasCompatibleGaloisLift Q h → HasLocalFactorNetwork M k Q x G → x ∈ D.X := fun l a => ((p2 _ _ l).1 M _ _ _ a).1
  have s := ((hConst8 k' Λ P' Δ' _ U' v₃ g₃ x' G' A' hInputCond g₄ y' E' m ρ u₃ a₃ u₄ a₄).2 _ Ψ hFirstThetaCoord).2 (n / r) (2 + j) (by omega)
    fun Z Q' z' F' l s t' d' => by
      have s' := blockBound_mulVec s q.1 b
      obtain ⟨Q, t⟩ := ((p2 U g₂ l₂).2 _ (block_of_block_add (j := 1) s')).1
      obtain ⟨_, _, w⟩ := (((nb P Δ).2 _ U v₂ g₂ secondSeq).2 ρ).1 _ Q (block_of_block_add (j := 1) s') t (mulVec_mem_weightSupported q.2 fun i z => (l i z).2)
      obtain ⟨z, F₀, d⟩ := (p1 M k U x G m a₂).2.1 Q t.1.1 w.2.2.2.2.2.2.1
      obtain ⟨γ, hGammaBound, δ, hDeltaBound, rfl⟩ := hk p e o (by omega) M k' k U' U Q' Q g₃ g₂ x' G' x G _ α Z z' F' z F₀ m l₃ l₂ a₃ a₂ hAlphaPointwise.1
        hAlphaBound hAlphaAux (block_of_block_add s) s' t' t d' d
      have := ((hConst8 k Λ P Δ _ A v₁ g₁ y E Q _ _ _ F₀ m ρ u₁ a₁ w d).2 κ f F).1 n or
      rw [← mulVec_castInt_eq, ← mulVec_castInt_eq, ← rational_action_mul, ← rational_action_mul, ← Real.rpow_mul_natCast p0.le] at this
      exact (((hSecondThetaCoord z' (hXMem (((p2 U' g₃ l₃).2 Z (block_of_block_add (j := 1 + j) (add_assoc 1 1 j ▸ s))).2 Q' t').1 d')).1 _
        (mul_mem_diagonalEqualizer_of_congruence fact_prime hAlphaPointwise hDeltaBound hGammaBound)).1.trans this).trans_eq (congrArg _ (by ring))
  obtain ⟨β, hBetaPointwise, hBetaAux⟩ := (hSecondThetaCoord y' (hXMem ((nb P' Δ').2 _ A' hInputCond g₄ u₄).1 a₄)).2
  refine ⟨β, hBetaPointwise, le_of_pow_le_pow_left₀ hPsiBound.ne' (by positivity) ((hBetaAux.trans (mul_le_mul_of_nonneg_left s
    (by positivity))).trans ?_)⟩
  rw [← Real.rpow_mul p0.le, ← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  have w : (N * (2 + j : ℕ) : ℝ) ≤ p ^ ((2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + extraConst)) * (j + 1)) := by
    exact_mod_cast (Nat.mul_le_mul hThetaHeight ((add_comm 2 j).trans_le (Nat.lt_pow_self (n := j + 1) fact_prime.one_lt))).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right fact_prime.pos (by
        nlinarith [Nat.mul_le_mul_right (j + 1) (show 1 ≤ c₁ + c₂ + c₃ + c₄ + extraConst by omega)])))
  have N2 : (0 : ℝ) < N := Nat.cast_pos.2 hPsiBound
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left n.cast_nonneg (by positivity)
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ r ^ 2))) N2.le
  rw [show (n : ℝ) / (r ^ 2 * (N * (2 + j : ℕ))) * N = -(-1 / r * (n / r / (2 + j : ℕ))) by field_simp] at this
  push_cast at this ⊢
  linarith
end PureShimura2.TangentSymplecticCorrespondence.Q
