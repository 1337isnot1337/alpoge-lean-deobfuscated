/- Reading edition
Bounds the recursive approximation counts by explicit tower functions, identifies two
formulations of bounded algebraic relations, and assembles the local logarithmic
approximation and separation statement.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.V.ValuationExtensionAndApproximationTower
set_option autoImplicit false

namespace ValuationHeights3.Val
open BoundContext SupplementaryConsequences DerivationHeights DerivationHeights.LogJacobianApprox
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem rowCount_le (n g : ℕ) : rowSchedule (T 8) n g ≤ T (31 * n) g := by
  induction n generalizing g with
  | zero => exact le_trans (by decide : 1 ≤ 65536) (large_T _ _)
  | succ n ih =>
    have x : ∀ {j}, Le j (T 0 g) g := .pairSub (self_le_T _ _)
    have a1 : Le 4 (T 0 g) (selfPowerBound2 g) := .add (.mul (.pow x x) x) .discriminant_estimates_le_bound
    have a2 : Le 18 (T 0 g) (degreeBound4 (T 8) g) := .add (Le.T 8 (j := 8) (.add (.mul x (.pow a1 x)) x)) .discriminant_estimates_le_bound
    have a3 : Le 21 (T 0 g) (sampleDegrees (T 8) g) := .add (.mul (.mul a1.mono a2) a2.mono) .discriminant_estimates_le_bound
    have a : hbStep (T 8) g ≤ T 28 g := boostedConfig 28 0 (.add (Le.T 8 a2) (.add x (.add (.mul a1.mono a2.mono) (.mul a3.mono a3.mono))))
    have b : Le 0 (T (31 * n + 28 + 1) g) _ := .pairSub ((ih _).trans (T_comp_le a))
    have a' : Le 0 (T (31 * n + 28 + 1) g) _ := .pairSub (a.trans (T_mono (by omega) le_rfl))
    exact boostedConfig 2 _ (.add (.mul a' b) (.add a' b)) (by omega)

theorem bounded_algebraic_iff {k L τ : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} {y : τ → L} {a : L} : firstCoordsSubmodule k g y a ↔ HasBoundedAlgebraicRelation4 k g y a := .rfl
theorem closure_bound_T_eight (alg : AlgebraicDependenceBound4) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] : flagWeightsSatisfy k L (T 8) := by
  refine ⟨self_le_T 8, fun τ κ _ _ g y u P i l o a d => bounded_algebraic_iff.2 ?_⟩
  refine (alg k L τ κ g y u ⟨i, l, fun l => bounded_algebraic_iff.1 (a l)⟩).1 (Polynomial.X - Polynomial.C P) (MvPolynomial.aeval u P)
    ((Polynomial.natDegree_X_sub_C_le P).trans o) (fun i => ?_) ((Polynomial.monic_X_sub_C P).map _).ne_zero ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
    exacts [MvPolynomial.totalDegree_one.trans_le g.zero_le, MvPolynomial.totalDegree_zero.trans_le g.zero_le, d,
      MvPolynomial.totalDegree_zero.trans_le g.zero_le]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _
theorem discriminant_estimates_le_bound {n g B z : ℕ} (b : B ≤ T (31 * n) g) (h : n ≤ g) (o : 0 < n) (l : z ≤ B) : z * B ^ n ≤ T (50 * g) g ∧ B ≤ T (50 * g) g :=
  ⟨boostedConfig 3 (31 * n) (.mul (.pairSub (l.trans b)) (.pow (.pairSub b) (.pairSub (h.trans (self_le_T _ g))))) (by omega), b.trans (T_mono (by omega) le_rfl)⟩
attribute [local irreducible] T rowSchedule
theorem compare_of_coordinate_dependence (alg : AlgebraicDependenceBound4) (jacobian_frame_cover : JacobianFrameCover) : ValuationHeights3.LocalLogApproximationAndSeparation := fun k L _ _ _ _ _ n D y c g A f => by
  classical
  have hCardLe : n + 1 + A.card ≤ g := by simpa using f.2.1
  obtain ⟨Z, hTraceBounds, hTopGram, hRatio⟩ := gauss_norm_mul (closure_bound_T_eight alg k L) (n + 1) y g A c.tb.1 hCardLe fun a m => f.2.2 ⟨a, m⟩
  choose U u1 hTransBound twoCoordinateWittTriple using fun z : Z => jacobian_frame_cover k L n D y c _ z.1 (hTopGram z.1 z.2)
  obtain ⟨hScaled, hTag⟩ := discriminant_estimates_le_bound (rowCount_le (n + 1) g) (by omega) n.succ_pos ((Fintype.card_coe Z).trans_le hTraceBounds)
  refine ⟨Finset.univ.biUnion U, (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => u1 z).trans hScaled, fun u m => ?_,
    fun O o ⟨a, a1, a2, a3⟩ => ?_⟩
  · obtain ⟨z, -, m⟩ := Finset.mem_biUnion.1 m
    exact ⟨(hTransBound z u m).1, fun i => ((hTransBound z u m).2 i).trans hTag⟩
  obtain ⟨z, m, Ω, _, W, e, φ, rfl, hWidth, hGeodesic, hReg⟩ := hRatio O
  obtain ⟨u, m', q⟩ := twoCoordinateWittTriple ⟨z, m⟩ _ o
  refine ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m'⟩, fun γ mγ r l s hs ms reg => ?_⟩
  obtain ⟨z', t1, t2⟩ := logJacobian_approx_holds k L n D y c γ r l s hs reg (W.comap φ) (fun c => (congrArg (· ∈ W) (hWidth c)).mpr (o c)) fun t => by
    have : ∀ p q : L, q ≠ 0 → W.valuation (φ p) ≤ W.valuation (φ q) := fun p q z =>
      (comap_valuation_le_iff13 W φ p q).1 ((app_le_app_iff _ p q).2 ⟨(absurd · z), t ▸ ValuationSubring.mem_top _⟩)
    have p := this a 1 one_ne_zero
    have q := this 1 a a2
    rw [hGeodesic a a1, map_one φ, ← map_one e, ← comap_valuation_le_iff13, map_one] at p q
    exact a3 (le_antisymm p q)
  obtain ⟨i, -, t2⟩ := Finset.lt_sup_iff.1 t2
  rw [← map_pow, ← not_le, comap_valuation_le_iff13, hGeodesic _ (ms i), not_le] at t2
  replace t2 : (W.comap e).valuation ((γ * ∏ j, z j) ^ r) < (W.comap e).valuation (s i) := not_le.1 fun t => t2.not_ge (((comap_valuation_le_iff13 W e _ _).1 t).trans (by
    simp only [map_pow, map_mul, map_prod, hGeodesic γ mγ]
    exact pow_le_pow_left' (mul_le_mul_right (Finset.prod_le_prod' fun j _ => by simpa only [sub_sub_cancel] using hReg j _ (t1 j).2) _) _))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (t2.trans_le (Finset.le_sup (f := fun i => (W.comap e).valuation (s i))
    (Finset.mem_univ i))) (pow_pos ((Valuation.pos_iff _).2 (hTransBound _ u m').1) r))
  rw [map_pow, ← mul_pow, map_mul, mul_comm, mul_assoc]
  exact pow_le_pow_left' (le_mul_of_one_le_right' q) r

end ValuationHeights3.Val
