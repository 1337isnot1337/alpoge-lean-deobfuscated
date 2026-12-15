/- Reading edition
Defines the subring of complex multivariate power series with coefficients in a valuation
ring and its reduction to residue-field series, then shows smallness behaves well under
products, sums, constants and substitution.
-/

import P.PureShimura.C.CoefficientIntegralityViaEtaleness
import P.PureShimura.M.ModPFrobeniusLiftReductionSteps

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open MvPowerSeries PureShimura2.MatrixGroup IsLocalRing
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

section
variable {σ : Type} (V : ValuationSubring ℂ) {F G : MvPowerSeries σ ℂ}
def integralPowerSeries (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
def residueReduction : integralPowerSeries V σ →+* MvPowerSeries σ (ResidueField V) := (map (residue V)).comp (RingEquiv.ofBijective (map V.subtype).rangeRestrict
  ⟨fun _ _ e => ext fun a => Subtype.ext (congrArg (coeff a) (congrArg Subtype.val e)), RingHom.rangeRestrict_surjective _⟩).symm.toRingHom
variable {V}
theorem integral_iff_mem : rescaleRange V F ↔ F ∈ integralPowerSeries V σ := ⟨fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩, fun ⟨G, e⟩ a => e ▸ (coeff a G).2⟩
theorem residueReduction_map_subtype (F : MvPowerSeries σ V) : residueReduction V ⟨map V.subtype F, F, rfl⟩ = map (residue V) F :=
  congrArg (map (residue V)) (RingEquiv.symm_apply_apply _ F)
theorem small_iff_reduction_eq_zero (F : integralPowerSeries V σ) : Condition V F.1 ↔ residueReduction V F = 0 := by
  obtain ⟨_, F, rfl⟩ := F
  rw [residueReduction_map_subtype, MvPowerSeries.ext_iff]
  exact forall_congr' fun a => (residue_eq_zero_iff8 (coeff a F)).symm
theorem integral_mul3 (h : rescaleRange V F) (h' : rescaleRange V G) : rescaleRange V (F * G) := integral_iff_mem.2 (mul_mem (integral_iff_mem.1 h) (integral_iff_mem.1 h'))
theorem integral_sub6 (h : rescaleRange V F) (h' : rescaleRange V G) : rescaleRange V (F - G) := fun a => sub_mem (h a) (h' a)
theorem integral_C {c : ℂ} (h : c ∈ V) : rescaleRange V (C c : MvPowerSeries σ ℂ) := integral_iff_mem.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem integral_of_small (h : Condition V F) : rescaleRange V F := fun a => mem_of_valuation_lt_one (h a)
theorem small_add2 (h : Condition V F) (h' : Condition V G) : Condition V (F + G) := fun a => V.valuation.map_add_lt (h a) (h' a)
theorem small_sub (h : Condition V F) (h' : Condition V G) : Condition V (F - G) := fun a => V.valuation.map_sub_lt (h a) (h' a)
theorem small_mul_iff_of_integral (h : rescaleRange V F) (h' : rescaleRange V G) : Condition V (F * G) ↔ Condition V F ∨ Condition V G := by
  have := small_iff_reduction_eq_zero ((⟨F, integral_iff_mem.1 h⟩ : integralPowerSeries V σ) * ⟨G, integral_iff_mem.1 h'⟩)
  rwa [map_mul, mul_eq_zero, ← small_iff_reduction_eq_zero, ← small_iff_reduction_eq_zero] at this
theorem small_mul_integral (h : Condition V F) (h' : rescaleRange V G) : Condition V (F * G) := (small_mul_iff_of_integral (integral_of_small h) h').2 (.inl h)
theorem subst_preserves_integral_small {σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, rescaleRange V (a i)) :
    (rescaleRange V F → rescaleRange V (subst a F)) ∧ (Condition V F → Condition V (subst a F)) := by
  have k : ∀ d : σ →₀ ℕ, rescaleRange V (d.prod fun s e => a s ^ e) := fun d => integral_iff_mem.2 (prod_mem fun i _ => pow_mem (integral_iff_mem.1 (h i)) _)
  refine ⟨fun f μ => ?_, fun f μ => ?_⟩ <;> rw [coeff_subst s]
  · exact finsum_induction (· ∈ V) (zero_mem _) (fun _ _ => add_mem) fun d => mul_mem (f d) (k d μ)
  · exact finsum_induction (V.valuation · < 1) (by simp) (fun _ _ => V.valuation.map_add_lt) fun d => small (f d) (k d μ)
end

variable {T : AuxiliaryBounds} {m m' : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : LayeredIndex m} {x : T.X}
theorem pderiv_C_add_X {σ R : Type} [CommRing R] [DecidableEq σ] (i b : σ) (a : R) :
    pderiv i (C a + X b : MvPowerSeries σ R) = if b = i then 1 else 0 := by
  obtain rfl | n := eq_or_ne b i
  · simp
  · first | simp [n, n.symm] | simp [n, pderiv_X_of_ne n] | simp [n, pderiv_X_of_ne n.symm]
theorem exists_unit_term {L ι : Type} [Field L] {O : ValuationSubring L} {s : Finset ι} {a b : ι → L} (h : ∀ i, a i ∈ O ∧ b i ∈ O)
    (e : O.valuation (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, O.valuation (b i) = 1 := by_contra fun n =>
  (O.valuation.map_sum_lt one_ne_zero fun i k => mul_comm (b i) _ ▸ small (valuation_lt_one_of_ne_one (h i).2 fun z => n ⟨i, k, z⟩) (h i).1).ne e
theorem chart2 (G : TaggedIndex m V p) {L : Type} [Field L] (ψ : m.A V ⊤ →+* L) {O : ValuationSubring L} (h : ∀ a, ψ a ∈ O) :
    (∀ c ∈ m.χ, O.valuation (ψ ⟨_, m.monomial_mem2 V c⟩) = 1 → ∃ I, O.valuation (ψ ⟨_, monomial_mem3 G c I⟩) = 1) ∧
    ∀ i, m.MonomialRadical V → O.valuation (ψ (intCastMatrixHom m V i)) = 1 → ∃ c ∈ m.χ, O.valuation (ψ ⟨_, m.monomial_mem2 V c⟩) = 1 := by
  refine ⟨fun c hc e => ?_, fun i k e => ?_⟩
  · obtain ⟨K, π, s, -, g⟩ := G.2
    obtain ⟨N, a, q⟩ := g.gen.2 c hc
    obtain ⟨I, -, u⟩ := exists_unit_term (s := .univ) (a := fun I => ψ ⟨_, m.A_le_A_top (a I).2⟩)
      (b := fun I => ψ ⟨_, mul_mem (m.z_mem2 V (I 0)) (jacobian_mem_coordAlgebra G I)⟩) (fun _ => ⟨h _, h _⟩) (by
        simp only [← map_mul, ← map_sum]
        exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa using q.symm)))).trans
          (show O.valuation (ψ (⟨_, m.monomial_mem2 V c⟩ ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))
    exact ⟨I, (congrArg O.valuation (map_mul ψ ⟨_, m.monomial_mem2 V c⟩ ⟨_, mul_mem (m.z_mem2 V (I 0)) (jacobian_mem_coordAlgebra G I)⟩)).trans (by
      rw [map_mul, e, u, mul_one])⟩
  · obtain ⟨N, a, q⟩ := k i
    exact exists_unit_term (a := fun c => ψ (a c)) (fun _ => ⟨h _, h _⟩) (by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa [intCastMatrixHom] using q.symm)))).trans
        (show O.valuation (ψ (intCastMatrixHom m V i ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))

theorem hNonzero (h : V.valuation (T.ev x (logHeight2 m c I)) = 1) : T.ev x (logHeight2 m c I) ≠ 0 ∧ logHeight2 m c I ≠ 0 :=
  ⟨(valuation_eq_one_iff6.1 h).1, fun e => (valuation_eq_one_iff6.1 h).1 (by rw [e, map_zero])⟩

theorem ev_mul_coeff_eq_of_relation (G : TaggedIndex m V p) (hc : c ∈ m.χ) (h : T.ev x (logHeight2 m c I) ≠ 0) {Θ τ} (t : thetaChar m V c I Θ) (k : InputCodeIndex m x I τ) (f : T.R) (a) (h' g : T.R)
    (e : T.ι h' * coeff a (Θ (T.ι f)) = T.ι g) : T.ev x h' * coeff a (τ f) = T.ev x g := by
  obtain ⟨τ', k', q⟩ := t.ev x h
  rw [jet_row_reconstruction_of_inputs G hc h τ τ' k.1 k'.1 fun b => (k.2 b).trans (k'.2 b).symm]
  exact q f a h' g e

theorem inj (ge : PrimeToPTorsionGeneration) : GoodPointStatement := by
  intro T m V p G x
  refine ⟨fun h => ?_, fun I τ ⟨h, ⟨c, hc, u⟩, t⟩ => ?_⟩
  · obtain ⟨c, hc, u⟩ := h.2
    obtain ⟨I, u⟩ := (chart2 G ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) fun a => m.ev_mem_of_coords_mem h.1 a a.2).1 c hc u
    obtain ⟨Θ, t⟩ := exceptionRateNNReal T m V p G c hc I (hNonzero u).2
    exact ⟨I, (t.ev x (hNonzero u).1).imp fun τ a => ⟨h, ⟨c, hc, u⟩, a.1⟩⟩
  obtain ⟨Θ, θ⟩ := exceptionRateNNReal T m V p G c hc I (hNonzero u).2
  have hTauProperty : ∀ a : m.A V ⊤, rescaleRange V (τ a.1) := fun a μ => by
    obtain ⟨N, g, e, b⟩ := θ.reg a μ
    have := congrArg V.valuation (ev_mul_coeff_eq_of_relation G hc (hNonzero u).1 θ t _ _ _ _ e)
    rw [map_mul, map_pow, map_pow, u, one_pow, one_mul] at this
    exact (V.valuation_le_one_iff _).1 (this ▸ valuation_aeval_le_one (m.ev_mem_of_coords_mem h.1 g (b a.2)))
  let ρ := (residueReduction V).comp (((τ : T.R →+* productCoeff T ℂ).comp (m.A V ⊤).subtype).codRestrict _ fun a => integral_iff_mem.1 (hTauProperty a))
  have e : ∀ a, Condition V (τ a.1) ↔ ρ a = 0 := fun a => small_iff_reduction_eq_zero ⟨_, integral_iff_mem.1 (hTauProperty a)⟩
  have sp : m.toFamily2 V ⊤ ≤ RingHom.ker ρ := Ideal.span_le.2 fun a ⟨b, l, q⟩ => (e a).1 fun μ => by
    classical
    rw [q, AlgHom.commutes, algebraMap_eq_C7, coeff_C]
    split_ifs
    exacts [l, by simp]
  have i := IsFractionRing.injective (productCoeff T (ResidueField V)) (FractionRing (productCoeff T (ResidueField V)))
  refine fun a => ⟨hTauProperty a, (e a).trans ⟨fun z => ge T m V p G _ ((algebraMap _ (FractionRing (productCoeff T (ResidueField V)))).comp ρ)
    (intCastMatrixHom m V ∘ I) I (fun _ => rfl)
    (fun a b => (congrArg _ (sp b)).trans (map_zero _)) (fun P q μ => ?_) a ((congrArg _ z).trans (map_zero _)), fun b => sp b⟩⟩
  obtain ⟨hp, K, π, s, -, g⟩ := G
  have := Fact.mk hp
  have := residue_eq_zero_iff10 hp g.exists_poly_derivation_extends.1
  let χ := MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp (ZMod.castHom dvd_rfl (ResidueField V))) fun b => ρ (intCastMatrixHom m V (I b))
  have y : ∀ b, ρ (intCastMatrixHom m V (I b)) = C (residue V ⟨_, h.1 (I b)⟩) + X b := fun b =>
    (congrArg (residueReduction V) (Subtype.ext ((t.2 b).trans (by simp)))).trans ((residueReduction_map_subtype (C ⟨_, h.1 (I b)⟩ + X b)).trans (by simp))
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      have : χ (MvPolynomial.pderiv j (.X l)) = pderiv j (χ (.X l)) := by
        rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite χ, map_one, map_zero, MvPolynomial.eval₂Hom_X', y, pderiv_C_add_X]
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a, this]
  have := MvPolynomial.ext_iff.1 (eq_zero_of_pderiv_stable_prime (RingHom.ker χ) ⟨RingHom.ker_ne_top χ, fun h => mul_eq_zero.1
    ((map_mul χ _ _).symm.trans h)⟩ (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun
      (f := χ.comp (MvPolynomial.map _)) (g := ρ.comp (MvPolynomial.aeval (intCastMatrixHom m V ∘ I)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) (i (q.trans (map_zero _).symm)))) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem rescaleUnit {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} (h : LevelFunction r) (b : κ) : ∃ a a', r a' ≠ 0 ∧ b * r a' = r a := by
  obtain ⟨a, a', rfl⟩ := h.2 b
  by_cases z : r a' = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨a, a', z, div_mul_cancel₀ _ z⟩

theorem chain_of_normal (G : TaggedIndex m' V p) {s g Φ I' τ'} {τ : T.R →ₐ[AlgNumbers] productCoeff T ℂ} (b : encodedChartWitness s g Φ) (t : ∀ f, constantCoeff (τ f) = T.ev x f)
    (k : IsGoodPoint4 m' V (s • g • x) I' τ') (h : ∀ j, rescaleRange V (τ (Φ (m'.z j)))) (f : T.R) :
    (rescaleRange V (τ' f) → rescaleRange V (τ (Φ f))) ∧ (Condition V (τ' f) → Condition V (τ (Φ f))) := by
  obtain ⟨k, ⟨c, hc, u⟩, t'⟩ := k
  have e : ∀ f, constantCoeff (τ (Φ f)) = T.ev (s • g • x) f := fun f => (t _).trans (b x f)
  rw [show τ (Φ f) = _ from sub2 T m' V p G c hc _ I' τ' (hNonzero u).1 t' _ (τ.comp Φ) e f]
  exact subst_preserves_integral_small (hasSubst_of_constantCoeff_zero fun j => by simp [e]) fun j => integral_sub6 (h _) (integral_C (k.1 _))

theorem composeLeft (hInjective28 : GoodPointStatement) : HolomorphicCoordinateHeightComparison := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' m'' indexType _ r'' s g Φ φ x I τ Φ' φ' I' τ' b k c k' c' a''
  have ch := chain_of_normal G' b k.2.2.1 k' fun j => (c (intCastMatrixHom m' V j)).1
  have i := (hInjective28 T m V p G x).2 I τ k
  have u := (ch _).1 (c' a'').1
  refine ⟨u, fun a b e => ?_⟩
  obtain ⟨a₁, b₁, z₁, e₁⟩ := rescaleUnit R' (φ' (r'' a''))
  obtain ⟨a₂, d, z₂, e₂⟩ := rescaleUnit R (φ (r' a₁))
  obtain ⟨b₂, d', z₃, e₃⟩ := rescaleUnit R (φ (r' b₁))
  have s0 := (i (a₂ * b * d' - a * b₂ * d)).2.2 ((R.1 _).1 (by
    simp only [map_sub, map_mul, ← e₂, ← e₃, ← e₁, ← e, RingHom.comp_apply]; ring))
  refine ((small_mul_iff_of_integral (i (b₂ * d)).1 (by rw [map_sub, map_mul]; exact integral_sub6 (integral_mul3 u (i b).1) (i a).1)).1 ?_).resolve_left
    fun z => mul_ne_zero (e₃ ▸ mul_ne_zero ((map_ne_zero φ).2 z₁) z₃) z₂ ((map_mul r _ _).symm.trans ((R.1 _).2 ((i _).2.1 z)))
  convert small_add2 (small_sub (small_add2 (small_mul_integral ((ch _).2 ((c' a'').2 _ _ e₁)) (i (d * d' * b)).1) (small_mul_integral ((c a₁).2 _ _ e₂) (i (d' * b)).1))
    (small_mul_integral ((c b₁).2 _ _ e₃) (integral_mul3 u (i (d * b)).1))) s0 using 1
  simp only [map_sub, map_mul, Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.trans_apply]
  ring

end PureShimura2.ModPFrobenius.P
