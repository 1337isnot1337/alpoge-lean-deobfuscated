/- Reading edition
Raises a transcendence basis coordinate to a power, shows integral hull stability under
fixing automorphisms, and studies local product expansions whose Galois symmetries act on
slot values through a finite group.
-/

import P.PureShimura.I.IntegralHullValuationTools
import P.PureShimura.Z.ZilberPinkReductionStatementsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.LocalExpansionGalois
open MvPolynomial PureShimura2.H.SpecializationSeparation PureShimura2.H.ConjugateThetaCoordinates PureShimura2.Datum2 Siegel2.FrobeniusProjectiveFiltration
open PureShimura2.N (thetaChar Support2)
open Siegel2.F (embed2)
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m l Y n : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]

def up (T : Fin 1 ⊕ Fin n → L) (E : ℕ) : Fin 1 ⊕ Fin n → L := Sum.elim (fun _ => T (.inl 0) ^ E) fun r => T (.inr r)
section
variable {T : Fin 1 ⊕ Fin n → L} {E : ℕ}
theorem up_mem_adjoin (s) : up T E s ∈ integralHull T := by
  rcases s with s | s
  exacts [pow_mem (var_mem_integral_hull T _) E, var_mem_integral_hull T _]
theorem mem_adjoin_up (hEPos7 : 0 < E) (s) : T s ∈ integralHull (up T E) := by
  rcases s with s | s
  exacts [Subsingleton.elim 0 s ▸ mem_integralHull_of_pow_mem hEPos7 (var_mem_integral_hull (up T E) (.inl 0)), var_mem_integral_hull (up T E) (.inr s)]
theorem map_mem_integralHull (hEPos7 : 0 < E) (g : L ≃ₐ[baseKernel (up T E)] L) (a : L) (h : a ∈ integralHull T) : g a ∈ integralHull T :=
  map_mem_integralHull_of_gens (.id L) up_mem_adjoin (integral_hull_map (g : L →+* L) (alg_equiv_fixes_var g) (map_mem_integralHull_of_gens (.id L) (mem_adjoin_up hEPos7) h))
theorem isTranscendenceBasis_up (hEPos7 : 0 < E) (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis ℚ (up T E) := isTranscendenceBasis_of_mem_integralClosure hT fun s => rational_hull_of_integral (mem_adjoin_up hEPos7 s)
theorem powAct (hEPos7 : 0 < E) (hT : IsTranscendenceBasis ℚ T) {F : Type} [Field F] (φ : integralHull T →+* F) (s : F →+* F)
    (h : ∀ r, s (val φ (up T E r)) = val φ (up T E r)) : ∃ g : L ≃ₐ[baseKernel (up T E)] L, ∀ b ∈ integralHull T, s (val φ b) = val φ (g b) := by
  have := (isTranscendenceBasis_up hEPos7 hT).isAlgebraic_field
  obtain ⟨g, hg⟩ := PureShimura2.N.exists_galois_conjugate_hom (map_mem_integralHull hEPos7) φ (s.comp φ) fun b ⟨k, e⟩ => by
    obtain ⟨f, hf⟩ := (has_small_quotient_adjoin (isTranscendenceBasis_up hEPos7 hT).1).exists_preimage_of_isIntegral (b := k) (e ▸ mem_integral_hull_iff_integral.1 (map_mem_integralHull_of_gens (.id L) (mem_adjoin_up hEPos7) b.2))
    rw [← val_coe φ, ← val_coe (s.comp φ), ← e, ← hf]
    exact (val_aeval6 φ up_mem_adjoin f).trans (.trans (by simp only [val_comp, h]) (val_aeval6 _ up_mem_adjoin f).symm)
  exact ⟨g, fun b hb => by rw [val_of_cleared_denominator φ hb, val_of_cleared_denominator φ (map_mem_integralHull hEPos7 g b hb)]; exact hg ⟨b, hb⟩⟩
end

structure HasLocalProductExpansion (Λ : BoxOutputIndex C ζ m l Y) (c₀ : Fin (C.r 3)) (p : Vec2 D.n ℝ) (Ψ : Finset K) (t : Fin n → K) (N e M ν : ℕ) (a : K → ℕ)
    (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L) (u : Option (Fin (C.r 3)) → L) (V : Λ.A → L) : Prop where
  hm : SlotPermutationRigidity
  hz : zFamily C ζ
  hp : p ∈ D.X
  p0 : C.θ 3 p c₀ ≠ 0
  tow : IsAdaptedTower Ψ N e a t
  bas : IsTranscendenceBasis ℚ T
  mon : ∀ r, i (t r) = T (.inl 0) ^ (e * Nat.card Λ.G * a (t r)) * T (.inr r)
  M0 : 0 < M
  e0 : 0 < e * Nat.card Λ.G
  ju : ∀ o, J (u o) = zetaThetaCoord C ζ c₀ p o ∧ (u o = 0 ∨ ∃ ψ ∈ Ψ, M * u o = i ψ)
  v_spec : ∀ x, J (V x) = Λ.U c₀ p x ∧ ν * V x ∈ integralHull T
variable {Λ : BoxOutputIndex C ζ m l Y} {c₀ : Fin (C.r 3)} {p : Vec2 D.n ℝ} {Ψ : Finset K} {t : Fin n → K} {N e M ν : ℕ} {a : K → ℕ}
  {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  (S : HasLocalProductExpansion Λ c₀ p Ψ t N e M ν a i J T u V) {W : ValuationSubring L}
include S

theorem HasLocalProductExpansion.act2 (ι : L →+* L) (h : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ) : ∃ g, ∀ x, ι (V x) = Λ.slotDegree g V x := by
  have v : ∀ y, val ((J.comp ι).comp (⊤ : Subring L).subtype) y = J (ι y) := fun y => val_of_cleared_denominator _ (Subring.mem_top y)
  refine (spec S.hm S.hz Λ S.hp S.p0 S.hp S.p0 J (fun o => (S.ju o).1) (fun x => (S.v_spec x).1) _ (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) fun o => (v _).trans (.trans (congrArg J ?_) (S.ju o).1)).imp fun g e x =>
      J.injective (((v _).symm.trans (e x)).trans (S.v_spec _).1.symm)
  obtain e | ⟨ψ, b, e⟩ := (S.ju o).2
  · rw [e, map_zero]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.2 S.M0.ne') (by rw [e, ← h ψ b, ← e, map_mul, map_natCast])
theorem HasLocalProductExpansion.tower_mem_integralHull (r) : i (t r) ∈ integralHull T := S.mon r ▸ mul_mem (pow_mem (var_mem_integral_hull T _) _) (var_mem_integral_hull T _)
theorem HasLocalProductExpansion.mul_mem_integralHull {ψ} (h : ψ ∈ Ψ) : N * i ψ ∈ integralHull T := by simpa using map_mem_integralHull_of_gens i S.tower_mem_integralHull (S.tow.2.2.1 ψ h)
theorem HasLocalProductExpansion.fixes_tower_of_fixes_up (ι : L ≃+* L) (h : ∀ s, ι (up T (e * Nat.card Λ.G) s) = up T (e * Nat.card Λ.G) s) (r) : ι (i (t r)) = i (t r) := by
  rw [S.mon, pow_mul, map_mul, map_pow]
  exact congrArg₂ (· ^ _ * ·) (h (.inl 0)) (h (.inr r))
theorem HasLocalProductExpansion.hPairEq (ι : L ≃+* L) (h : ∀ r, ι (i (t r)) = i (t r)) (P : L → Prop) (mul : ∀ x ∈ integralHull T, ∀ y ∈ integralHull T, P x → P (x * y))
    (h1 : ∀ ψ ∈ Ψ, P (ι (N * i ψ) - N * i ψ)) (h2 : ∀ ψ ∈ Ψ, ¬ P (N * (N * i ψ))) : ∀ ψ ∈ Ψ, ι (i ψ) = i ψ := by
  refine ((S.tow.2.2.2 L i).1 ι h).2.resolve_right fun ⟨ψ, b, ψ', b', c, d, e⟩ => h2 ψ' b' ?_
  have := mul _ (sub_mem (by simpa using map_mem_integralHull_of_gens (ι.toRingHom.comp i) (fun r => (h r).symm ▸ S.tower_mem_integralHull r) (S.tow.2.2.1 ψ b)) (S.mul_mem_integralHull b)) _
    (map_mem_integralHull_of_gens i S.tower_mem_integralHull d) (h1 ψ b)
  rwa [map_mul, map_natCast, ← mul_sub, mul_assoc, e] at this

theorem HasLocalProductExpansion.exists_poly_derivation_extends (key_lemma_holds : PureShimura2.N.InertiaAutomorphismRoot) (hψ : ∀ O, thetaChar (intPolyEval T) W O → ∀ ψ ∈ Ψ, ∃ k, O.valuation (i ψ) = O.valuation (T (.inl 0)) ^ k) {NF : ℕ}
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, embed2 (C.θ 3) c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ p (a, ω) - Λ.U c₀ p (a, ω')) < 1) → ω = ω')
    (un : W.valuation ((N * M * ν * NF : ℕ) : L) = 1) (x) : IsFixedByInertia T W (ν * V x) := fun O hO2 => by
  classical
  obtain ⟨π, hπ, o⟩ := hO2.1
  have hSubsetO : ∀ b ∈ integralHull T, b ∈ O := fun b h => (mem_all_valuation_iff_integral _).1 (mem_integral_hull_iff_integral.1 h) O fun f => (o f).1
  have le := fun b h => (O.valuation_le_one_iff b).2 (hSubsetO b h)
  refine ⟨hSubsetO _ (S.v_spec x).2, fun g hg => ?_⟩
  rw [map_mul, map_natCast]
  refine congrArg _ ?_
  obtain h | h := (le _ (var_mem_integral_hull T (.inl 0))).eq_or_lt
  swap
  · obtain ⟨κ, hKappaSpec, hKappaAux, -, hKappaConclusion⟩ := key_lemma_holds _ L T S.bas (.inl 0) _ O {V x} g S.e0 (o.of_dvd5 hπ X_prime
      (hπ.associated_of_dvd X_prime ((o _).2.1 (by simpa using h))).symm.dvd) (alg_equiv_fixes_var g) fun b h => hg b (mem_integral_hull_iff_integral.1 h)
    obtain ⟨γ, hγ⟩ := S.act2 (κ ^ e).toRingHom ((S.tow.2.2.2 L i).1 κ (S.fixes_tower_of_fixes_up κ (Sum.forall.2 ⟨fun _ => hKappaSpec, fun _ => hKappaAux _ nofun⟩))).1
    have : ∀ k x, ((κ ^ e) ^ k) (V x) = Λ.slotDegree (γ ^ k) V x := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun x => by rw [pow_succ, pow_succ]; exact (congrArg ((κ ^ e) ^ k) (hγ x)).trans (ih _)
    exact (hKappaConclusion _ (Finset.mem_singleton_self _)).trans (by rw [pow_mul, this, pow_card_eq_one']; rfl)
  have u1 : O.valuation ((N * M * ν * NF : ℕ) : L) = 1 := (le _ (natCast_mem _ _)).eq_or_lt.resolve_right fun l =>
    (hO2.2 _ (mem_integral_hull_iff_integral.1 (natCast_mem _ _)) l).ne un
  have hNUnit := isUnit_of_dvd2 (a := N) ⟨M * ν * NF, by ring⟩ u1
  have hPsiValOne : ∀ ψ ∈ Ψ, O.valuation (i ψ) = 1 := fun ψ b => (hψ O hO2 ψ b).elim fun k e => by rw [e, h, one_pow]
  obtain ⟨γ, hγ⟩ := S.act2 g (S.hPairEq g (fun r => by rw [S.mon]; simp [alg_equiv_fixes_var]) (O.valuation · < 1)
    (fun x _ y b c => by rw [mul_comm, map_mul]; exact PureShimura2.N.mul_lt_one_of_le_one2 (le y b) c) (fun ψ b => hg _ (mem_integral_hull_iff_integral.1 (S.mul_mem_integralHull b)))
    fun ψ b => by simp [hNUnit, hPsiValOne ψ b])
  obtain ⟨O', hO⟩ := hermitianDomain2 (J.comp O.subtype) (J.injective.comp Subtype.val_injective) O.subtype O fun x => x.2
  have one : ∀ y, O.valuation y = 1 → O'.valuation (J y) = 1 := fun y e => by
    have := hO ⟨y, (O.valuation_le_one_iff _).1 e.le⟩
    exact ((O'.valuation_le_one_iff _).2 this.1).eq_or_lt.resolve_right fun l => (this.2.1 l).ne e
  have hCoeffValOne : ∀ c, embed2 (C.θ 3) c₀ p c ≠ 0 → O'.valuation (embed2 (C.θ 3) c₀ p c) = 1 := fun c ne => by
    obtain ⟨e, z | ⟨ψ, b, z⟩⟩ := S.ju (some c)
    · exact (ne (e.symm.trans (by rw [z, map_zero]))).elim
    refine (congrArg _ e.symm).trans (one _ ?_)
    rw [← hPsiValOne ψ b, ← z, map_mul, isUnit_of_dvd2 (a := M) ⟨N * ν * NF, by ring⟩ u1, one_mul]
  obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := (standardProductBasis C).model.ratIndicator p S.hp
  refine (hγ x).trans (congrArg (fun ω => V (x.1, ω)) (fr O' (map_natCast J NF ▸ one _ (isUnit_of_dvd2 (dvd_mul_left _ _) u1)) (fun c => ?_)
    ⟨Q, cartanForm_map_one, ?_⟩ _ _ fun b => ?_))
  · exact (eq_or_ne (embed2 (C.θ 3) c₀ p c) 0).elim (fun e => e ▸ zero_mem _) fun e => (O'.valuation_le_one_iff _).1 (hCoeffValOne c e).le
  · rw [map_prod]
    exact Finset.prod_eq_one fun c h => hCoeffValOne c (div_ne_zero (Finset.prod_ne_zero_iff.1 complement_mul_add c h) S.p0)
  have := hg _ (mem_integral_hull_iff_integral.1 (S.v_spec (b, x.2)).2)
  rw [map_mul, map_natCast, ← mul_sub, map_mul, isUnit_of_dvd2 (a := ν) ⟨N * M * NF, by ring⟩ u1, one_mul] at this
  have := (hO ⟨_, (O.valuation_le_one_iff _).1 this.le⟩).2.2 this
  rw [← (S.v_spec _).1, ← (S.v_spec _).1, ← map_sub]
  exact (congrArg (fun y => O'.valuation (J (y - V (b, x.2)))) (hγ (b, x.2))).symm.trans_lt this

def HasLocalProductExpansion.H (W : ValuationSubring L) : Subgroup ((L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L) × Λ.G) where
  carrier := {z | (∀ b ∈ integralHull T, W.valuation (z.1 b - b) < 1) ∧ ∀ x, z.1 (V x) = Λ.slotDegree z.2 V x}
  one_mem' := ⟨by simp, fun _ => rfl⟩
  mul_mem' := fun {y z} ⟨a, b⟩ ⟨c, d⟩ => ⟨fun x h => by
    simpa using W.valuation.map_add_lt (a _ (map_mem_integralHull S.e0 z.1 x h)) (c x h), fun x => (congrArg y.1 (d x)).trans (b _)⟩
  inv_mem' := fun {z} ⟨a, b⟩ => ⟨fun x h => by
    rw [W.valuation.map_sub_swap]; simpa using a _ (map_mem_integralHull S.e0 z.1⁻¹ x h), fun x => z.1.symm_apply_eq.2 (by
      simpa [BoxOutputIndex.slotDegree] using (b (x.1, z.2.1⁻¹ x.2)).symm)⟩
theorem HasLocalProductExpansion.ratio_pow_card_eq_one (g : L ≃ₐ[baseKernel (up T (e * Nat.card Λ.G))] L) : (g (T (.inl 0)) / T (.inl 0)) ^ (e * Nat.card Λ.G) = 1 := by
  rw [div_pow, ← map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.bas.1.ne_zero _))).2 (alg_equiv_fixes_var g (.inl 0))
theorem HasLocalProductExpansion.pow_eq_of_valuation_lt_one (pu : DifferenceCoefficientValuationBound) (hT : ∀ s, T s ∈ W) (un : ∀ x, IsFixedByInertia T W (ν * V x)) (hValOne19 : W.valuation ((e * Nat.card Λ.G : ℕ) : L) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (intPolyEval T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ ¬ W.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ : ℤ) : L) < 1)
    {y z} (hy : y ∈ S.H W) (hz : z ∈ S.H W) {k s : ℕ}
    (h : W.valuation ((y.1 (T (.inl 0)) / T (.inl 0)) ^ k - (z.1 (T (.inl 0)) / T (.inl 0)) ^ s) < 1) : y.2 ^ k = z.2 ^ s := by
  have hRootsEqOfClose : ∀ {x x' : L}, x ^ (e * Nat.card Λ.G) = 1 → x' ^ (e * Nat.card Λ.G) = 1 → W.valuation (x - x') < 1 → x = x' := fun a b c => by
    have r1 := Siegel2.ValuationGaloisDescent.valuation_eq_one_of_root_of_unity W.valuation S.e0.ne' b
    have hValArgNeZero := W.valuation.ne_zero_iff.1 (r1.trans_ne one_ne_zero)
    exact (div_eq_one_iff_eq hValArgNeZero).1 (Siegel2.ValuationGaloisDescent.root_of_unity_eq_one_of_valuation_sub_lt W.valuation hValOne19 (by rw [div_pow, a, b, div_one])
      (by rwa [div_sub_one hValArgNeZero, map_div₀, r1, div_one]))
  have hPowAction : ∀ z ∈ S.H W, ∀ k : ℕ, (z.1 ^ k) (T (.inl 0)) = (z.1 (T (.inl 0)) / T (.inl 0)) ^ k * T (.inl 0) := fun z hz k => by
    have f := hRootsEqOfClose (by rw [← map_pow, S.ratio_pow_card_eq_one, map_one]) (S.ratio_pow_card_eq_one z.1) (hz.1 _ (mem_integralHull_of_pow_mem S.e0 (S.ratio_pow_card_eq_one z.1 ▸ one_mem _)))
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, f, pow_succ, mul_assoc, div_mul_cancel₀ _ (S.bas.1.ne_zero _)]
  obtain ⟨d1, d2⟩ := mul_mem (inv_mem (pow_mem hz s)) (pow_mem hy k)
  obtain ⟨g, hg⟩ := Siegel2.uniformHeightOrSubspace.encodedChartWitness.exists_algEquiv_compose S.bas (.id L) (((z ^ s)⁻¹ * y ^ k).1 : L →+* L) (Sum.forall.2 ⟨fun r =>
    Subsingleton.elim 0 r ▸ (z.1 ^ s).symm_apply_eq.2 ((hPowAction y hy k).trans (.trans (congrArg (· * _) (hRootsEqOfClose
      (by rw [pow_right_comm, S.ratio_pow_card_eq_one, one_pow]) (by rw [pow_right_comm, S.ratio_pow_card_eq_one, one_pow]) h)) (hPowAction z hz s).symm)), fun r =>
      alg_equiv_fixes_var (T := up T _) _ (.inr r)⟩)
  refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun ω => eq_of_forall_U_eq Λ S.hp S.p0 fun b => ?_))).symm
  rw [← (S.v_spec _).1, ← (S.v_spec _).1]
  refine congrArg J (by_contra fun ne => ?_)
  obtain ⟨Q, μ, cartanForm_map_one, complement_mul_add, hTopConclusion⟩ := top _ _ ne
  refine hTopConclusion (pu _ L T S.bas W g _ Q μ hT (fun b h => (congrArg (fun y => W.valuation (y - b)) (hg b)).trans_lt (d1 b (mem_integral_hull_iff_integral.2 h)))
    (un (b, ω)) (.trans (congrArg (Q.eval₂ (intPolyEval T)) ?_) cartanForm_map_one) complement_mul_add)
  rw [map_mul, map_natCast, ← mul_sub]
  exact congrArg (fun y => (ν : L) * (y - V (b, ω))) ((hg _).trans (d2 (b, ω)))

end PureShimura2.H.LocalExpansionGalois
