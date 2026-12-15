/- Reading edition
States and proves that a commuting non-semisimple element yields an infinite sequence of
Frobenius-fixed lifts that are pairwise inequivalent under commuting group elements, using
bounded fiber witnesses.
-/

import P.PureShimura.P.ParabolicReductionForNonSemisimpleElements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.C.CrystalChartTransportAxioms
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Polynomial FiniteGrowthAlgebra
open PadicFrobeniusLift (InDoubleCoset)
section
variable {n : ℕ} {Lt : LieLattice2 n} {F : Type} [Field F] [CharZero F]
variable {l : ℕ} {H : Transfer4.WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : SquareMatrix n F}
end
def InfiniteInequivalentLifts : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ x b j : SquareMatrix e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.modularRelationBound ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ tripleNormLimit x → ∃ h : ℕ → SquareMatrix e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.modularRelationBound ⊤ e.μ b (h i) ∧ e.sameIntegralCoset (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.sameIntegralCoset (h i) (g * h i')
theorem infinite_inequivalent_lifts_of_witnesses (output : boundedFiberWitnesses) : InfiniteInequivalentLifts := fun s => by
  obtain ⟨c, c0, hConstantSpec⟩ := s.hH.1.exists_good_ring_bound
  refine ⟨c, c0, fun p e hNegS hc x b j x1 hxAux hbCondition hSum hIndexCondition hCubic hCost hFirstCond hFinalCond => ?_⟩
  subst hNegS
  have σ := e.hH.1
  have hUniformizerData := (output.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := hUniformizerData.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : SquareMatrix e.s.N e.K, y.map e.σ = y → ∃ y₀ : SquareMatrix e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : SquareMatrix e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.nu2 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := hConstantSpec c le_rfl _ (isUnit_natCast_of_inv_mem e.W.toSubring c.factorial_ne_zero ((e.hMemIff14 _).2 u))
  obtain ⟨x, rfl⟩ := up x hxAux
  obtain ⟨k₀, hkBaseMem, ν, z, z0, p1, p2, hDecompSpec⟩ := exists_parabolic_fixed_vector (O := e.W.comap F.subtype) (hConstantSpec c le_rfl _ (isUnit_natCast_of_inv_mem
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.hMemIff14 _).2 u))).2 (automorphism_of_map_field _ ((exists_constant_bound σ _).mem_lieAut_of_mem_G x1)) (mt (tripleNormLimit.map _) hFinalCond)
  have hkMapMem : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := map_mem_group2 two_ne_zero.isUnit _ (fun _ h => h) hkBaseMem
  have hkMapFixed : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have hFixedCommute : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      isWeightTriangular e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (isUnit_of_mem_group σ hkBaseMem), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have hWeightPosOfNeZero : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at hkMapMem hkMapFixed hFixedCommute hWeightPosOfNeZero
  obtain ⟨i0, hkCondition, hkSpec⟩ := inv_mem_and_mul_inv σ hkMapMem
  have hScaledInvMul : ∀ ν, k⁻¹ * e.H.scale2 (-ν) e.ϖ * (e.H.scale2 ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, torusElt_neg_mul, Matrix.one_mul, hkSpec]
  have hσ : ∀ ν, (k⁻¹ * e.H.scale2 ν e.ϖ).map e.σ = k⁻¹ * e.H.scale2 ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (isUnit_of_mem_group σ hkMapMem) e.σ.toRingHom).trans (congrArg _ hkMapFixed)) ((mapMatrix_tensorPow e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.scale2 (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (G_mono2 le_rfl le_top i0) (T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _)), ?_⟩,
    ⟨_, conj_tensorPow_mem2 δ hϖ (mul_mem (mul_mem hkMapMem hFirstCond) i0) (hFixedCommute i j hSum hCubic), ?_⟩, fun i' lt g g1 g2 hgAux ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := hCost
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := conj_preserves_cartan_coset (μ := e.μ) γ δ hUniformizerData (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem hkMapMem a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (hFixedCommute i b hbCondition hIndexCondition)
    rw [hσ, inv_eq_right_inv (hScaledInvMul _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← hScaledInvMul ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [hDecompSpec g (automorphism_of_map_field _ ((exists_constant_bound σ _).mem_lieAut_of_mem_G g1)) (cm hgAux)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.scale2 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.scale2 (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, Transfer4.WeightedLieData.scale2, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (hWeightPosOfNeZero a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.perm_apply_eq_of_fixes_torsion (Loc.S.mul (G_entries_mem δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.lowerTail.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.scale2 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (hScaledInvMul ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), hScaledInvMul, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← hScaledInvMul ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]
end PureShimura2.LatticeModel
