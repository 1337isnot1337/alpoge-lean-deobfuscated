/- Reading edition
Proves monotonicity lemmas for algebraic size, coordinate height, opposite representation, and
independent derivations. Under assumed specialization transfer, product formula, lift, place
residue, local volume, derivation determinant, Jacobian defect sum, and local volume comparison
inputs, it sums finitely supported local log inequalities over rational places. The result is the
first integral height bound.
The input names `val`, `gate`, and `quot` are place residue, Jacobian defect sum, and local volume
comparison inputs. The name `GaussianRayAgreement` states no Gaussian, ray, or agreement. The name
`hIndexJ` binds both a nonnegativity fact and a growth bound for `J`, with no index pair.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7.stages2 Function
open ArithmeticCore.V.AbcCriteria.stages2 (ProductFormulaProperties)

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ g)

private theorem alg_of_size_one {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (1 : K) := by
  classical
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Option τ → ℤ)) h
    simp at this
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hg
    · simp
  · have hsub : (MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one] at ha
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      split_ifs at ha with h1 h2 <;> simp_all [eq_comm]
    calc _ ≤ ∑ a ∈ ({Finsupp.single none 1, 0} : Finset _),
          ((MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have hZeroNeSingle : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
            (Finsupp.single_ne_zero.2 one_ne_zero).symm
          simp [hZeroNeSingle]
      _ ≤ 2 ^ g := Nat.le_self_pow (by omega) 2

private theorem size_mono {X : GaussianRayAgreement} {g g' : ℕ} (h : X.Size2 g) (hg : g ≤ g') : X.Size2 g' := by
  unfold GaussianRayAgreement.Size2 at h ⊢
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_of_size_mono2 (h.size.1 j) hg,
    fun l => alg_of_size_mono2 (h.size.2.1 l) hg, fun i => alg_of_size_mono2 (h.size.2.2 i) hg⟩

private theorem coordinate_height_bound_mono {X : GaussianRayAgreement} {g g' : ℕ} {J : ℝ} (h : X.CoordinateHeightBound g J) (hg : g ≤ g')
    (hIndexJ : 0 ≤ J) : X.CoordinateHeightBound g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hIndexJ
  unfold GaussianRayAgreement.CoordinateHeightBound at h ⊢
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

private theorem represents_with_opposite_mono {X : GaussianRayAgreement} {g g' : ℕ} {Φ : Finset X.K} (h : X.RepresentsWithOpposite g Φ)
    (hg : g ≤ g') : X.RepresentsWithOpposite g' Φ := by
  unfold GaussianRayAgreement.RepresentsWithOpposite IsAdmissible8 at h ⊢
  exact ⟨⟨h.1.1.trans hg, fun x hx => alg_of_size_mono2 (h.1.2 x hx) hg⟩, h.2⟩

private theorem bounded_independent_derivations_mono {X : GaussianRayAgreement} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.IndependentVerticalDerivations g v) (hg : g ≤ g') : X.IndependentVerticalDerivations g' v := by
  unfold GaussianRayAgreement.IndependentVerticalDerivations at h ⊢
  exact ⟨h.1, h.2.1, fun a i => alg_of_size_mono2 (h.2.2 a i) hg⟩

private theorem bounded_independent_coord_derivations (X : GaussianRayAgreement) {g : ℕ} (hg : 1 ≤ g) : X.IndependentVerticalDerivations g X.D := by
  unfold GaussianRayAgreement.IndependentVerticalDerivations
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hc) (X.T j)
    rw [map_sum, Finset.sum_apply] at h
    simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h
  · rw [X.dual]
    split_ifs
    · exact alg_of_size_one _ hg
    · exact alg_of_size_zero _ hg

private theorem finsum_infinite_and_selected_primes (a : ℝ) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    (support fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0).Finite ∧
      (∑ᶠ w : Option Nat.Primes, w.elim a fun q => if q ∈ S then f q else 0) =
        a + ∑ q ∈ S, f q := by
  have hsub :
      support (fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0) ⊆
      ↑(insert none (S.map Function.Embedding.some)) := by
    rintro (_ | q) hw
    · simp
    · by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq] at hw
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

private theorem finsum_add_le_of_pointwise {A B c g e p : Option Nat.Primes → ℝ}
    (h : ∀ w, A w + c w ≤ B w + g w + e w + p w) (hA : (support A).Finite)
    (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤
      ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have hSuppAddFinite : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have hSuppBgeFinite : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have hSuppBgepFinite : (support fun w => B w + g w + e w + p w).Finite :=
    (hSuppBgeFinite.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib hSuppBgeFinite hp]
  exact finsum_le_finsum hSuppAddFinite hSuppBgepFinite h

theorem global_height_bound_of_local_estimates : GlobalHeightBoundReduction := by
  intro specialization_growth_transfer place G G' hL val volume hDerivationDetCriterion gate quot X E Φ r g v J hStronglyAdmissible hΦ hIndependentDerivations
    ⟨b, t, hbValid, ht, htSpec, hvt⟩
  have hG := hL.1
  have hIndexJ : ((G^[99] g : ℕ) : ℝ) ≤ J := by
    obtain ⟨g', hg', hgPrimeBound, -⟩ := hStronglyAdmissible.2.2
    exact le_trans (by exact_mod_cast (hG.iterate_growth_le_tower le_rfl hg').trans (hL.2 g')) hgPrimeBound.1
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hIndexJ
  have hgLeGg : g ≤ G g := (hG.lowerTail g).le
  have hGgLeGGg : G g ≤ G (G g) := (hG.lowerTail _).le
  have hAdmissible : X.StronglyAdmissible G (G (G g)) J :=
    specialization_growth_transfer G G' X g (G (G g)) 2 J hG (hgLeGg.trans hGgLeGGg) le_rfl
      (fun b _ => (hG.iterate_growth_le_tower (by norm_num) le_rfl).trans (hL.2 b)) hStronglyAdmissible
  have hRealizableAux := (val X (G (G g)) J).1 hAdmissible
  have hAdmissibleFour : X.Admissible4 (G g) (G (G g)) J := by
    unfold GaussianRayAgreement.Admissible4 at hRealizableAux ⊢
    exact ⟨size_mono hStronglyAdmissible.1 hgLeGg, coordinate_height_bound_mono hStronglyAdmissible.2.1 hgLeGg hJNonneg, hRealizableAux.2.2.1, hRealizableAux.2.2.2⟩
  have hOneLeGg : 1 ≤ G g := le_trans (by omega) (hG.add_two_le_growth g)
  obtain ⟨D, hDFirst, hDSecond⟩ := (hDerivationDetCriterion X g hStronglyAdmissible.1).2 b t htSpec ht
  obtain ⟨Δ, hΔ, hloc⟩ := quot X E Φ b r (G g) t D v J hAdmissibleFour (represents_with_opposite_mono hΦ hgLeGg) hbValid ht
    (fun k => alg_of_size_mono2 (htSpec k) hgLeGg) hDFirst hDSecond (bounded_independent_derivations_mono hIndependentDerivations hgLeGg) hvt
  choose τ hTauSize hτ heSmall using hloc
  obtain ⟨hGateFirst, hGateSecond⟩ := gate X b (G (G g)) t D J τ hAdmissible ht
    (fun k => alg_of_size_mono2 (htSpec k) (hgLeGg.trans hGgLeGGg)) hDFirst fun w => ⟨hTauSize w, hτ w⟩
  have hRepresentsWithOpposite := represents_with_opposite_mono hΦ hgLeGg
  have hVolumeD := volume X E Φ (G g) (Fin X.s) X.D J hAdmissibleFour hRepresentsWithOpposite (bounded_independent_coord_derivations X hOneLeGg)
  have hVolumeV := volume X E Φ (G g) (Fin r) v J hAdmissibleFour hRepresentsWithOpposite (bounded_independent_derivations_mono hIndependentDerivations hgLeGg)
  obtain ⟨hPlaceBound5, hPlaceSpec, -⟩ := place.2.2 Δ hΔ
  obtain ⟨P, hP, hcard⟩ : ∃ P : Finset Nat.Primes,
      (∀ q : Nat.Primes, q ∈ P ↔ (q : ℕ) ≤ G (G g)) ∧ P.card ≤ G (G g) + 1 := by
    refine ⟨(Finset.range (G (G g) + 1)).subtype Nat.Prime, fun q => ?_, ?_⟩
    · exact (Finset.mem_subtype (p := Nat.Prime) (a := q)).trans
        (Finset.mem_range.trans Nat.lt_succ_iff)
    · exact ((Finset.card_subtype Nat.Prime _).trans_le (Finset.card_filter_le _ _)).trans
        (Finset.card_range _).le
  obtain ⟨he, hESpec12⟩ := finsum_infinite_and_selected_primes (G (G g) : ℝ) P fun _ => (G (G g) : ℝ)
  obtain ⟨hp, hPSpec16⟩ := finsum_infinite_and_selected_primes 0 E fun q => Real.log (q : ℕ)
  have hLogSumLe : ∀ w, Real.log (X.localVolume E Φ X.D w) + Real.log (placeNorm w Δ) ≤
      Real.log (X.localVolume E Φ v w) + placeJacobianDefect X D (τ w) w +
        (w.elim (G (G g) : ℝ) fun q => if q ∈ P then (G (G g) : ℝ) else 0) +
        (w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) := by
    intro w
    have h := heSmall w
    rcases w with _ | q
    · simp only [Option.elim] at h ⊢
      linarith
    · simp only [Option.elim, hP] at h ⊢
      linarith
  have hsum := finsum_add_le_of_pointwise hLogSumLe hVolumeD.2.1 hVolumeV.2.1 hPlaceBound5 hGateFirst he hp
  rw [hESpec12, hPSpec16, hPlaceSpec, Finset.sum_const, nsmul_eq_mul] at hsum
  have hN2 : 2 * (g + 1) ≤ G g := by
    have := (Nat.pow_le_pow_right (by omega : 0 < g + 2) (by omega : 2 ≤ g + 2)).trans (hG.2 g)
    nlinarith
  have hM : G (G g) * (G (G g) + 2) * (2 * (g + 1)) ≤ G^[99] g := by
    have a : G (G g) ≤ G^[2] g := le_rfl
    have two : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
    have c : G (G g) + 2 ≤ G^[3] g := hG.val_add_le a two
    have d : G (G g) * (G (G g) + 2) ≤ G^[4] g := hG.val_prod_le_add (hG.up a (by norm_num)) c
    have e : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 1) hN2 (by norm_num)
    exact hG.up (hG.val_prod_le_add d e) (by norm_num)
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hTwoMulLeGG : (2 : ℝ) * (g + 1) ≤ G (G g) + 1 := by
    exact_mod_cast (by omega : 2 * (g + 1) ≤ G (G g) + 1)
  have hMr : ((G (G g) : ℝ) * (G (G g) + 2)) * (2 * (g + 1)) ≤ J :=
    le_trans (by exact_mod_cast hM) hIndexJ
  have h1 : J / (G (G g) + 1) ≤ J / (2 * (g + 1)) :=
    div_le_div_of_nonneg_left hJNonneg (by positivity) hTwoMulLeGG
  have h2 : (G (G g) : ℝ) * G (G g) + 2 * G (G g) ≤ J / (2 * (g + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hMr]
  have h3 : J / (2 * (g + 1)) * 2 = J / (g + 1) := by field_simp
  have h4 : (P.card : ℝ) * G (G g) ≤ G (G g) * G (G g) + G (G g) := by
    have : (P.card : ℝ) ≤ G (G g) + 1 := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]
  unfold GaussianRayAgreement.symmetricTowerExcess GaussianRayAgreement.volume3
  rw [mass2]
  linarith

end ArithmeticCore.V.Main7.Main9
