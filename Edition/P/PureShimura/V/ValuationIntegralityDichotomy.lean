/- Reading edition
Proves an integral element lying in every prime-dominated valuation ideal has a power
divisible by that prime, an idempotent integrality dichotomy, and that smallness of an
idempotent valuation is independent of the dominating valuation.
-/

import P.PureShimura.A.AffineChartValuationRings
import P.PureShimura.V.ValuationSubringComapCriteria

set_option autoImplicit false

namespace PureShimura2.AsympMonotone.T
open MvPolynomial

theorem exists_pow_valuation_lt2 {k : Type*} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] (V : ValuationSubring k) {c : k}
    (hc : V.valuation c < 1) (ε : k) (ε0 : ε ≠ 0) : ∃ m : ℕ, V.valuation (c ^ m) < V.valuation ε := by
  by_cases c0 : c = 0
  · exact ⟨1, by simpa [c0] using V.valuation.pos_iff.mpr ε0⟩
  set K := IntermediateField.adjoin ℚ ({c, ε} : Set k)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K := {}
  set U := V.comap (algebraMap K k)
  let c' : U := ⟨⟨c, IntermediateField.subset_adjoin _ _ (.inl rfl)⟩, (V.valuation_le_one_iff c).mp hc.le⟩
  have h : U.valuation c' < 1 := (comap_valuation_lt_one_iff9 V _ _).mpr hc
  have := isDiscreteValuationRing_of_ne_top2 U fun e => (U.mem_nonunits_iff_or.mp h).elim (fun z => c0 (congrArg Subtype.val z)) (· (e.ge trivial))
  rcases le_or_gt 1 (V.valuation ε) with l | l
  · exact ⟨1, by rw [pow_one]; exact hc.trans_le l⟩
  let ε' : U := ⟨⟨ε, IntermediateField.subset_adjoin _ _ (.inr rfl)⟩, (V.valuation_le_one_iff ε).mp l.le⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible U
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := ε') (fun z => ε0 (congrArg (·.1.1) z)) hπ
  obtain ⟨b, hb⟩ := hj.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp
    (hπ.maximalIdeal_eq.le ((U.valuation_lt_one_iff c').mpr h))) j)
  refine ⟨j + 1, ?_⟩
  rw [pow_succ, show c ^ j = ε * b.1.1 from congrArg (·.1.1) hb, map_mul, map_mul, mul_assoc]
  exact mul_lt_of_lt_one_right (V.valuation.pos_iff.mpr ε0)
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr b.2)).trans_lt hc)

theorem exists_pow_factor {G Ω : Type*} [CommRing G] [Field Ω] [Algebra G Ω] {y : Ω} (hy : IsIntegral G y) (p : G)
    (h : ∀ U : ValuationSubring Ω, (∀ a, algebraMap G Ω a ∈ U) → U.valuation (algebraMap G Ω p) < 1 → U.valuation y < 1) :
    ∃ (N : ℕ) (g : Ω), IsIntegral G g ∧ y ^ (N + 1) = algebraMap G Ω p * g := by
  have : (⟨y, hy⟩ : integralClosure G Ω) ∈ (Ideal.span {algebraMap G _ p}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal _) ⟨l, hP⟩
    obtain ⟨U, m, loc⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (M := P.primeCompl)
      (S := Localization.AtPrime P) (g := (integralClosure G Ω).val.toRingHom)
      fun s => Ne.isUnit fun e => s.2 ((Subtype.ext e : s.1 = 0) ▸ P.zero_mem))
    have k : ∀ a : integralClosure G Ω, a.1 ∈ U ∧ (U.valuation a.1 < 1 ↔ a ∈ P) := fun a => by
      have m' := m (algebraMap _ _ a)
      have := (U.valuation_lt_one_iff ⟨_, m'⟩).symm.trans ((isUnit_map_iff (RingHom.codRestrict _ U.toSubring m) _).not.trans
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P a))
      simp only [IsLocalization.lift_eq] at this m'
      exact ⟨m', this⟩
    exact (k _).2.mp (h U (fun a => (k (algebraMap G _ a)).1) ((k (algebraMap G _ p)).2.mpr (l (Ideal.mem_span_singleton_self _))))
  obtain ⟨N, hN⟩ := this
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hN
  exact ⟨N, g * y, g.2.mul hy, by rw [pow_succ, ← mul_assoc]; exact congrArg (·.1 * y) hg⟩

theorem idempotent_dichotomy_integral {k σ F Ω : Type*} [Field k] {V : ValuationSubring k} [Field F] [Algebra (MvPolynomial σ k) F]
    [IsFractionRing (MvPolynomial σ k) F] [Algebra k F] [IsScalarTower k (MvPolynomial σ k) F] [Finite σ] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {i i' : σ} (ne : i ≠ i') {π : k} (hPiNe5 : π ≠ 0) (hPiMem5 : π ∈ V)
    (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε) {e e' : Ω} (he : IsIntegral (chartBound_scale V F i) e)
    (hIntegral55 : IsIntegral (chartBound_scale V F i') e') (h : IsIntegral (gaussValuationSubring2 σ V F).toSubring (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral (gaussValuationSubring2 σ V F).toSubring (π⁻¹ • (e - e'))) :
    IsIntegral (gaussValuationSubring2 σ V F).toSubring (π⁻¹ • e) ∨ IsIntegral (gaussValuationSubring2 σ V F).toSubring (π⁻¹ • (e - 1)) := by
  have := algebraRat.charZero k
  have : CharZero F := (algebraMap k F).charZero_iff (algebraMap k F).injective |>.mp inferInstance
  set L := IntermediateField.adjoin F ({e, e'} : Set Ω)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl); exacts [he.tower_top, hIntegral55.tower_top])
  have hIntegralIff : ∀ (S : Subring F) (y : L), IsIntegral S y ↔ IsIntegral S y.1 := fun S y =>
    (isIntegral_algHom_iff (L.val.restrictScalars S) Subtype.val_injective).symm
  exact (localPairing (L := L) (e := ⟨e, IntermediateField.subset_adjoin _ _ (.inl rfl)⟩)
    (e' := ⟨e', IntermediateField.subset_adjoin _ _ (.inr rfl)⟩) ne hPiNe5 hPiMem5 arch ((hIntegralIff _ _).mpr he) ((hIntegralIff _ _).mpr hIntegral55)
    ((hIntegralIff _ _).mpr h) ((hIntegralIff _ _).mpr h')).imp (hIntegralIff _ _).mp (hIntegralIff _ _).mp

variable {k σ Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (V : ValuationSubring k) (x : σ → Ω)
def IsGaussExtension (w : ValuationSubring Ω) : Prop := (∀ c, V.valuation c < 1 → w.valuation (algebraMap k Ω c) < 1) ∧
  ∀ q, IsPrimitive5 V q → w.valuation (aeval x q) = 1
variable {V x}

theorem IsGaussExtension.aeval_mem4 {w : ValuationSubring Ω} (h : IsGaussExtension V x w) {q : MvPolynomial σ k} (hq : HasIntegralCoeffs3 V q) : aeval x q ∈ w := by
  classical
  rw [q.as_sum, map_sum]
  refine sum_mem fun d _ => (w.valuation_le_one_iff _).mp ?_
  rcases ((V.valuation_le_one_iff _).mpr (hq d)).eq_or_lt with l | l
  · refine (h.2 _ ⟨?_, d, by rwa [coeff_monomial, if_pos rfl]⟩).le
    rw [← mul_one (q.coeff d), ← smul_eq_mul, ← smul_monomial]; exact (primitive_monomial d).1.smul (hq d)
  · rw [← mul_one (q.coeff d), ← C_mul_monomial, map_mul, map_mul, h.2 _ (primitive_monomial d), aeval_C, mul_one]; exact (h.1 _ l).le

theorem valuation_small_independent_of_dominant [IsAlgClosed k] [CharZero k] [Finite σ] (hx : AlgebraicIndependent k x) {p : k} (p0 : p ≠ 0) (hp : V.valuation p < 1)
    (rk : ∀ c, V.valuation c < 1 → ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (c ^ m) < V.valuation ε) (e : σ → Ω)
    (he : ∀ i, IsIntegral (Subring.closure (algebraMap k Ω '' V ∪ Set.range (x · / x i))) (e i)) (i : σ)
    (h : ∀ w, IsGaussExtension V x w → w.valuation (e i ^ 2 - e i) < 1 ∧ ∀ j, w.valuation (e i - e j) < 1) {w w' : ValuationSubring Ω}
    (hw : IsGaussExtension V x w) (hw' : IsGaussExtension V x w') (l : w.valuation (e i) < 1) : w'.valuation (e i) < 1 := by
  have tr : ∀ {R : Type _} [CommRing R] [Algebra R Ω] {S : Subring Ω} {y : Ω}, IsIntegral S y → S ≤ (algebraMap R Ω).range →
      IsIntegral R y := fun hy l => isIntegral_of_valuation fun U hU => mem_valuation_subring_of_integral3 hy U fun a => (l a.2).elim fun b hb => hb.subst (hU b)
  by_cases s : ∀ j, j = i
  · obtain ⟨c, hc⟩ : e i ∈ (algebraMap k Ω).range := by
      refine minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible
        (isIntegral_of_valuation fun U hU => mem_valuation_subring_of_integral3 (he i) U fun a => (Subring.closure_le (t := U.toSubring)).mpr ?_ a.2)))
      rintro _ (⟨c, -, rfl⟩ | ⟨j, rfl⟩)
      · exact hU c
      · simp [s j, hx.ne_zero i]
    rw [← hc] at l ⊢
    refine hw'.1 c (V.mem_nonunits_iff_or.mpr ((w.mem_nonunits_iff_or.mp l).imp (by simp) fun n m => n ?_))
    simpa [Algebra.smul_def] using hw.aeval_mem4 ((primitive_monomial 0).1.smul m)
  obtain ⟨j, ne⟩ := not_forall.mp s
  set F := FractionRing (MvPolynomial σ k)
  let _ : Algebra F Ω := (IsFractionRing.liftAlgHom (K := F) hx).toRingHom.toAlgebra
  have : IsScalarTower k F Ω := .of_algebraMap_eq fun c => ((IsFractionRing.liftAlgHom (K := F) hx).commutes c).symm
  have ex : ∀ q, algebraMap F Ω (algebraMap _ F q) = aeval x q := fun q => IsFractionRing.lift_algebraMap hx q
  set G := (gaussValuationSubring2 σ V F).toSubring
  have cG : ∀ c ∈ V, algebraMap k F c ∈ G := fun c hc => by
    rw [Algebra.algebraMap_eq_smul_one, ← map_one (algebraMap (MvPolynomial σ k) F), ← embed_smul2]
    exact embed_mem_gauss_iff.mpr ((primitive_monomial 0).1.smul hc)
  have hIntegral55 : ∀ i, IsIntegral (chartBound_scale V F i) (e i) := fun i => tr (he i) (Subring.closure_le.mpr (by
    rintro _ (⟨c, hc, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨_, mem_chart_ring_iff.mpr ⟨0, c • 1, (primitive_monomial 0).1.smul hc, (totalDegree_smul_le ..).trans totalDegree_one.le, rfl⟩⟩,
        (map_div₀ (algebraMap F Ω) _ _).trans (by simp [ex, Algebra.smul_def])⟩
    · exact ⟨⟨_, mem_chart_ring_iff.mpr ⟨1, X j, (primitive_monomial _).1, (totalDegree_X j).le, rfl⟩⟩,
        (map_div₀ (algebraMap F Ω) _ _).trans (by simp [ex])⟩))
  have hIntegralE : ∀ i, IsIntegral G (e i) := fun i => isIntegral_of_le6 (inf_le_left.trans inf_le_left) (hIntegral55 i)
  have up : ∀ U : ValuationSubring Ω, (∀ a : G, algebraMap G Ω a ∈ U) →
      U.valuation (algebraMap F Ω (algebraMap k F p)) < 1 → IsGaussExtension V x U := fun U hU l => by
    refine ⟨fun c hc => ?_, fun q hq => le_antisymm ((U.valuation_le_one_iff _).mpr (ex q ▸ hU ⟨_, embed_mem_gauss_iff.mpr hq.1⟩)) ?_⟩
    · obtain ⟨m, hm⟩ := rk c hc p p0
      have : U.valuation (algebraMap F Ω (algebraMap k F (c ^ m / p))) ≤ 1 := (U.valuation_le_one_iff _).mpr
        (hU ⟨_, cG (c ^ m / p) ((V.valuation_le_one_iff _).mp (by rw [map_div₀]; exact div_le_one_of_le₀ hm.le zero_le'))⟩)
      replace := (mul_le_of_le_one_left' this).trans_lt l
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← map_mul U.valuation, ← map_mul (algebraMap k Ω),
        div_mul_cancel₀ _ p0, map_pow, map_pow] at this
      exact not_le.mp fun k => this.not_ge (one_le_pow₀ k)
    · have : U.valuation (algebraMap F Ω (algebraMap _ F (1 : MvPolynomial σ k) / algebraMap _ F q)) ≤ 1 :=
        (U.valuation_le_one_iff _).mpr (hU ⟨_, div_mem_gauss_ring (primitive_monomial 0).1 hq⟩)
      rw [map_div₀ (algebraMap F Ω), ex, ex, map_div₀ U.valuation] at this
      simpa using (div_le_one₀ (U.valuation.pos_iff.mpr ((map_ne_zero_iff _ hx).mpr hq.ne_zero9))).mp this
  obtain ⟨N, g, gi, hg⟩ := exists_pow_factor (((hIntegralE i).pow 2).sub (hIntegralE i)) ⟨_, cG p ((V.valuation_le_one_iff _).mp hp.le)⟩
    fun U a b => (h U (up U a b)).1
  obtain ⟨N', g', hgProp, hg'⟩ := exists_pow_factor ((hIntegralE i).sub (hIntegralE j)) ⟨_, cG p ((V.valuation_le_one_iff _).mp hp.le)⟩
    fun U a b => (h U (up U a b)).2 j
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq p (Nat.succ_pos (N + N'))
  have hPiNe5 : π ≠ 0 := fun z => p0 (by simp [← hπ, z])
  have hValPiLt : V.valuation π < 1 := not_le.mp fun k => hp.not_ge (by rw [← hπ, map_pow]; exact one_le_pow₀ k)
  have hIntegralComb : ∀ {y g : Ω} {a b : ℕ}, a + b = N + N' → IsIntegral G y → IsIntegral G g →
      y ^ (a + 1) = algebraMap F Ω (algebraMap k F p) * g → IsIntegral G (π⁻¹ • y) := fun {y g a b} hPow7 hy hg e => by
    refine .of_pow (Nat.succ_pos (N + N')) ?_
    rw [smul_pow, inv_pow, hπ, ← hPow7, ← Nat.succ_add, pow_add, e, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      smul_mul_assoc, inv_smul_smul₀ p0]
    exact hg.mul (hy.pow b)
  have fin : ∀ {U y}, IsGaussExtension V x U → IsIntegral G (π⁻¹ • y) → U.valuation y < 1 := fun {U y} hU hy => by
    have := (U.valuation_le_one_iff _).mpr (mem_valuation_subring_of_integral3 hy U fun ⟨f, a, b, ha, hb, e⟩ => (U.valuation_le_one_iff _).mp (by
      have := (U.valuation_le_one_iff _).mpr (hU.aeval_mem4 ha)
      rwa [← ex, ← e, map_mul, map_mul, ex, hU.2 b hb, mul_one] at this))
    rw [← smul_inv_smul₀ hPiNe5 y, Algebra.smul_def π, map_mul]
    exact (mul_le_of_le_one_right' this).trans_lt (hU.1 π hValPiLt)
  refine (idempotent_dichotomy_integral (Ne.symm ne) hPiNe5 ((V.valuation_le_one_iff _).mp hValPiLt.le) (rk π hValPiLt) (hIntegral55 i) (hIntegral55 j)
    (hIntegralComb rfl (((hIntegralE i).pow 2).sub (hIntegralE i)) gi hg) (hIntegralComb (add_comm ..) ((hIntegralE i).sub (hIntegralE j)) hgProp hg')).elim (fin hw') fun k => ?_
  simpa using w.valuation.map_sub_lt l (fin hw k)

end PureShimura2.AsympMonotone.T
