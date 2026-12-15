/- Reading edition
Lifts a residue map on the coordinate algebra to a polynomial-valued map recording
homogeneous components, then characterizes elements of fixed weight via monomial
factorizations and roots of graded relations.
-/

import P.PureShimura.V.ValuationTransportAndChartWitnesses

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open MvPowerSeries PureShimura2.MatrixGroup
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

theorem restrictedStabilizer {Ω σ : Type} [Field Ω] [CharZero Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π : Ω} (d : HasSpanningSetOfCard K L N)
    (h : isUniformizerFor K w π) {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (cs : Θ π = C π)
    (k : ∀ μ, ∀ a ∈ K, a ∈ w → coeff μ (Θ a) ∈ w) (e : ∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y - a) ≤ w.valuation π)
    (μ : σ →₀ ℕ) : ∀ y ∈ L, y ∈ w → coeff μ (Θ y) ∈ w := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    obtain rfl | hMuNe4 := eq_or_ne μ 0
    · exact fun y _ b => by rwa [coeff_zero_eq_constantCoeff_apply, c0]
    obtain ⟨n, hn⟩ := boundedStepPoints Ω K L w π N d h (.mk' (fun y => coeff μ (Θ y)) fun x y => by simp only [map_add])
      (fun a x b y z u => coeff_mul_sub_mem c0 w.toSubring hMuNe4 (fun ν l => ih ν l a x z) fun ν l => ih ν l b y u) (k μ)
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      refine ih' fun y a b => ?_
      obtain ⟨c, c1, c2⟩ := e y a b
      have := add_mem (mul_mem (pow_mem (mem_of_valuation_lt_one h.2.2.1) n) (k μ c c1 (sub_sub_cancel y c ▸ sub_mem b (mem_of_valuation_lt_one (c2.trans_lt h.2.2.1)))))
        (hn _ (div_mem (sub_mem a (d.1 c1)) (d.1 h.1)) (coordWeight c2))
      rwa [pow_succ, mul_assoc, ← mul_add, AddMonoidHom.mk'_apply, ← coeff_C_mul, ← cs, ← map_mul, mul_div_cancel₀ _ h.2.1,
        ← map_add, ← map_add, add_sub_cancel] at this

variable {T : AuxiliaryBounds} {m m' : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {Φ : T.R ≃ₐ[AlgNumbers] T.R}
theorem isIntegral_map_of_generators (h : ∀ i, IsIntegral (m'.A V ⊤) (Φ (m.z i))) {f : T.R} (a : f ∈ m.A V ⊤) : IsIntegral (m'.A V ⊤) (Φ f) :=
  m.aLeM (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (Φ : T.R →+* T.R)) (fun c k => show IsIntegral _ (Φ _) by
    rw [Φ.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.algebraMap_mem5 k⟩ : m'.A V ⊤))) h a

theorem reg2 (binaryEncode : totalVGram) (le : uniformGeneralTypeBound) : GramDeterminantAndGenerationBounds := by
  intro T m m' V p s g Φ ⟨⟨_, G, G', _⟩, ⟨b, _⟩, _⟩ int f hf H x I τ ⟨h, ⟨c, hc, u⟩, t⟩ h' μ
  obtain ⟨Θ, θ⟩ := exceptionRateNNReal T m V p G c hc I (hNonzero u).2
  obtain ⟨N, g₀, e, -⟩ := θ.reg f μ
  obtain ⟨j, hj⟩ := ((binaryEncode T m' V p G').2.1 (Φ.symm g₀)).1
  obtain ⟨M, hM⟩ := ((binaryEncode T m' V p G').2.1 _).2.2 (isIntegral_map_of_generators int (monomial_mem3 G c I))
  have := m'.mem_of_isIntegral (T.ev (s • g • x) : T.R →+* ℂ) V (m'.ev_mem_of_coords_mem h'.1) (((binaryEncode T m' V p G').2.1
    (Φ.symm (logHeight2 m c I ^ (M * j) * g₀))).2.1 fun w' u' => by
      by_cases q : w'.valuation (T.ι (Φ.symm (m.z (I 0)))) < 1
      · have := mul_mem (pow_mem (coordWeight ((map_pow _ _ M).trans_le (hM w' u' (by
          rw [logHeight2, mul_left_comm, map_mul, map_mul]
          exact small q (u'.int (isIntegral_map_of_generators int (mul_mem (m.monomial_mem2 V c) (jacobian_mem_coordAlgebra G I)))))))) j) (u'.int hj)
        simp only [map_mul, map_pow, map_natCast, div_pow, ← mul_assoc, pow_mul] at this ⊢
        rwa [div_mul_cancel₀ _ (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero))] at this
      obtain ⟨v, hv, size2⟩ := H (scaledBoxBudget Φ.symm w') ((pullback_symm_pullback (Φ := Φ.symm) (w := w')).symm ▸ u')
        ⟨_, (valuation_aeval_le_one (mem_pullback_iff.2 (u'.int (int _)))).eq_of_not_lt (mt pullback_val_lt_one_iff.1 q)⟩
      rw [← mem_pullback_iff, map_mul, ← e]
      generalize scaledBoxBudget Φ.symm w' = w at v hv size2
      have hw := fun n => (v ⟨_, pow_mem (monomial_mem3 G c I) n⟩).1
      obtain ⟨K, π, ⟨⟨d, q⟩, size2⟩, hSpec⟩ := le.1 T V p _ G.1 (valuation_prime_lt_one2 G) (boxInput_and (le.2 T m V p G _ (conj_comap_mem_open (m' := m') g) (traceOrthogonalCenter m' Φ) (by
        rintro _ ⟨i, rfl⟩ γ q; exact fixed_of_mem_invariant b q (m'.z_mem_invariants i)) (Set.finite_range _)) size2) 1 _ _ fun _ => hf
      refine mul_mem (hw _) (mul_mem (hw _) (restrictedStabilizer d (q w v).1 θ.c0 (θ.cs π) (fun ν y hyMem y2 => ?_) size2 μ _ (hSpec 0) hv))
      have hCoeffMem : ∀ ν (a : m.A V ⊤), coeff ν (Θ (T.ι a.1)) ∈ w := fun ν a => by
        obtain ⟨N, g, e, q⟩ := θ.reg a ν
        exact mem_of_mul_mem_of_valuation_eq_one2 (a := T.ι (logHeight2 m c I ^ N)) (by
          rw [map_pow, map_pow, v.eq_one_of_unit (a := ⟨_, monomial_mem3 G c I⟩) fun n => (val_ev_lt_one_of_mem_ideal h.1 n).ne u, one_pow]) (e ▸ (v ⟨g, q a.2⟩).1)
      obtain ⟨a, a', hScaledBound, hTagCapacity⟩ := (q w v).2 y hyMem y2
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        obtain rfl | hNuNe2 := eq_or_ne ν 0
        · rwa [coeff_zero_eq_constantCoeff_apply, θ.c0]
        have := coeff_mul_sub_mem θ.c0 w.toSubring hNuNe2 ih fun ν _ => hCoeffMem ν a'
        rw [hTagCapacity] at this
        exact mem_of_mul_mem_of_valuation_eq_one2 (v.eq_one_of_unit hScaledBound) (sub_sub_cancel _ (T.ι a'.1 * _) ▸ sub_mem (sub_mem (hCoeffMem ν a) (mul_mem y2 (hCoeffMem ν a'))) this))
  rw [RingHom.coe_coe, ← b, Φ.apply_symm_apply, map_mul, ← ev_mul_coeff_eq_of_relation G hc (hNonzero u).1 θ t _ _ _ _ e, ← mul_assoc] at this
  exact mem_of_mul_mem_of_valuation_eq_one2 (by simp [u]) this

end PureShimura2.ModPFrobenius.P
namespace PureShimura2.ModPFrobenius.P
open Polynomial PureShimura2.MatrixGroup
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {a : m.A V ⊤} {j l : ℕ} {y y' : κ}
theorem exists_graded_poly_hom (r : m.A V ⊤ →+* κ) : ∃ γ : m.A V ⊤ →+* κ[X], ∀ a n, (γ a).coeff n = r ⟨_, m.coeff_torusCoaction_mem_A a.2 n⟩ := by
  have i := map_injective (m.A V ⊤).subtype Subtype.val_injective
  choose P e using fun a : m.A V ⊤ => (lifts_iff_coeff_lifts (f := (m.A V ⊤).subtype) (T.indicatorWeight a.1)).2 fun n => ⟨⟨_, m.coeff_torusCoaction_mem_A a.2 n⟩, rfl⟩
  replace e : ∀ a, (P a).map (m.A V ⊤).subtype = T.indicatorWeight a.1 := e
  exact ⟨(mapRingHom r).comp ⟨⟨⟨P, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩,
    fun a n => (coeff_map _ n).trans (congrArg r (Subtype.ext ((coeff_map _ n).symm.trans (congrArg (·.coeff n) (e a)))))⟩
def polynomialExtension (r : m.A V ⊤ →+* κ) : m.A V ⊤ →+* κ[X] := (exists_graded_poly_hom r).choose
theorem gradedPoly_coeff (a : m.A V ⊤) (n : ℕ) : (polynomialExtension r a).coeff n = r ⟨_, m.coeff_torusCoaction_mem_A a.2 n⟩ := (exists_graded_poly_hom r).choose_spec a n
theorem gradedPoly_of_homogeneous (h : T.extendedDegree j a.1) : polynomialExtension r a = monomial j (r a) := Polynomial.ext fun n => by
  rw [gradedPoly_coeff, coeff_monomial, ← map_zero r, ← apply_ite r]
  exact congrArg r (Subtype.ext (by rw [apply_ite Subtype.val]; exact (congrArg (·.coeff n) (torusCoaction_homogeneous h)).trans coeff_monomial))
theorem ringHom_ext_of_const_and_generators {S : Type} [Ring S] {f g : m.A V ⊤ →+* S} (c : ∀ a, a.1 ∈ T.constantLift V ⊤ → f a = g a) (z : ∀ i, f (intCastMatrixHom m V i) = g (intCastMatrixHom m V i))
    (a : m.A V ⊤) : f a = g a := by
  obtain ⟨b, h, e⟩ := m.aLeM (S := (f.eqLocus g).map (m.A V ⊤).subtype) (fun b k => ⟨⟨_, m.algebraMap_mem5 k⟩, c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨_, z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem degree_zero_of_mem_constantLift (h : a.1 ∈ T.constantLift V ⊤) : T.extendedDegree 0 a.1 := h.elim fun c e => e.2 ▸ homogeneous_algebraMap c
theorem gradedPoly_eval_one (a : m.A V ⊤) : (polynomialExtension r a).eval 1 = r a := ringHom_ext_of_const_and_generators (f := (evalRingHom 1).comp (polynomialExtension r))
  (fun a h => by simp [gradedPoly_of_homogeneous (degree_zero_of_mem_constantLift h)]) (fun i => by simp [gradedPoly_of_homogeneous (a := intCastMatrixHom m V i) (m.hOneLeZ2 i)]) a
variable (R : LevelFunction r)
include R
theorem gradedPoly_congr {a b : m.A V ⊤} (h : r a = r b) : polynomialExtension r a = polynomialExtension r b := by
  have : m.toFamily2 V ⊤ ≤ RingHom.ker (polynomialExtension r) := Ideal.span_le.2 fun a ⟨c, l, e⟩ => show polynomialExtension r a = 0 by
    rw [gradedPoly_of_homogeneous (e ▸ homogeneous_algebraMap c), (R.1 a).2 (termModel.mem_ideal_of_const_valuation_lt_one l a e), map_zero]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (this ((R.1 _).1 (by rw [map_sub, h, sub_self]))))
theorem weightedRatio_iff_monomial_mul : iteratedPderiv4 r j y ↔ ∀ a a', y * r a' = r a → polynomialExtension r a = monomial j y * polynomialExtension r a' := by
  refine ⟨fun ⟨d, b, b', h1, h2, h3, h4⟩ a a' e => mul_left_cancel₀ (a := monomial d (r b')) (by simpa) ?_, fun h => ?_⟩
  · rw [← mul_assoc, monomial_mul_monomial, mul_comm _ y, h4, ← gradedPoly_of_homogeneous h1, ← gradedPoly_of_homogeneous h2, ← map_mul, ← map_mul]
    exact gradedPoly_congr R (by rw [map_mul, map_mul, ← e, ← h4]; ring)
  · obtain ⟨a, a', z, e⟩ := rescaleUnit R y
    obtain ⟨d, k⟩ := not_forall.1 (mt Polynomial.ext (show polynomialExtension r a' ≠ 0 from fun q => z (by rw [← gradedPoly_eval_one, q, eval_zero])))
    exact ⟨d, ⟨_, m.coeff_torusCoaction_mem_A a.2 (d + j)⟩, ⟨_, m.coeff_torusCoaction_mem_A a'.2 d⟩, coeff_torusCoaction_homogeneous _ _, coeff_torusCoaction_homogeneous _ _, gradedPoly_coeff (r := r) a' d ▸ k, by
      rw [← gradedPoly_coeff, ← gradedPoly_coeff, h a a' e, coeff_monomial_mul]⟩
theorem weightedRatio_of_monomial_mul {a a'} (z : r a' ≠ 0) (e : y * r a' = r a) (h : polynomialExtension r a = monomial j y * polynomialExtension r a') : iteratedPderiv4 r j y :=
  (weightedRatio_iff_monomial_mul R).2 fun b b' e' => mul_left_cancel₀ (show polynomialExtension r a' ≠ 0 from fun q => z (by rw [← gradedPoly_eval_one, q, eval_zero])) (by
    rw [← mul_assoc, mul_comm (polynomialExtension r a') (monomial j y), ← h, ← map_mul, ← map_mul]
    exact gradedPoly_congr R (by rw [map_mul, map_mul, ← e, ← e']; ring))
theorem exists_weightedProjectiveTriple_ne_zero (G : TaggedIndex m V p) : ∃ i, r (intCastMatrixHom m V i) ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h⟩ := g.ratIndicator
  exact (exists_valuation_eq_one h).imp fun i e z => (val_ev_lt_one_of_mem_ideal h.1 ((R.1 _).1 z)).ne e
theorem weightedRatio_one_of_graded_relation (G : TaggedIndex m V p) {N : ℕ} (c : ℕ → m.A V ⊤) (h : ∀ i, T.extendedDegree (N - i) (c i).1) (z : ∃ i ≤ N, r (c i) ≠ 0)
    (e : ∑ i ∈ Finset.range (N + 1), r (c i) * y ^ i = 0) : iteratedPderiv4 r 1 y := by
  classical
  obtain ⟨i, hi⟩ := exists_weightedProjectiveTriple_ne_zero R G
  have : Infinite κ := .of_injective (fun n : ℕ => r (intCastMatrixHom m V i ^ n)) fun a b e => by
    have := congrArg natDegree (gradedPoly_congr R e)
    simpa [gradedPoly_of_homogeneous (a := intCastMatrixHom m V i) (m.hOneLeZ2 i), hi] using this
  obtain ⟨a, a', z', q⟩ := rescaleUnit R y
  have hSumNe : (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))) ≠ 0 := z.elim fun i k n => k.2 (by
    simpa [coeff_monomial, k.1] using congrArg (·.coeff i) n)
  have k := gradedPoly_congr R (a := ∑ i ∈ Finset.range (N + 1), c i * a ^ i * a' ^ (N - i)) (b := 0) (by
    rw [map_zero, ← zero_mul (r a' ^ N), ← e, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i k => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← q, mul_pow, mul_assoc, mul_assoc, mul_assoc, pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k)])
  have v0 : X * polynomialExtension r a' ≠ 0 := mul_ne_zero X_ne_zero fun q => z' (by rw [← gradedPoly_eval_one, q, eval_zero])
  obtain ⟨ρ, -, t⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (Polynomial.funext (q := 0) (p := X * polynomialExtension r a' *
    ∏ ρ ∈ (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))).roots.toFinset, (polynomialExtension r a - C ρ * (X * polynomialExtension r a'))) fun t => by
      rw [eval_mul, eval_zero, mul_eq_zero, or_iff_not_imp_left, eval_prod]
      refine fun n => Finset.prod_eq_zero (i := (polynomialExtension r a).eval t / (X * polynomialExtension r a').eval t) (Multiset.mem_toFinset.2
        ((mem_roots hSumNe).2 (mul_right_cancel₀ (pow_ne_zero N n) (.trans ?_ ((congrArg (eval t) k).trans (by simp))))))
        (by rw [eval_sub, eval_C_mul, div_mul_cancel₀ _ n, sub_self])
      rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i k => ?_
      rw [← pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k), eval_monomial, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow,
        div_mul_cancel₀ _ n]
      simp [gradedPoly_of_homogeneous (h i)]
      ring)).resolve_left v0)
  rw [sub_eq_zero] at t
  obtain rfl : y = ρ := mul_right_cancel₀ z' (q.trans (by simpa [gradedPoly_eval_one] using congrArg (eval 1) t))
  exact weightedRatio_of_monomial_mul R z' q (by rw [t, ← mul_assoc, C_mul_X_eq_monomial])

end PureShimura2.ModPFrobenius.P
