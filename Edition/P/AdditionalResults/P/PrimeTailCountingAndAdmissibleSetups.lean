/- Reading edition
Studies homogeneous polynomials vanishing on dynamically bounded points and the primes
containing them. It bounds their number and pushes them through the endomorphism to
extract an admissible setup with controlled level.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.E.EffectiveAlgebraBoundsViaAckermann
import P.AdditionalResults.C.ChainDegreeAndTowerIndexLemmas
import P.AdditionalResults.T.TranscendenceClosureAndGenericSpecialization
set_option autoImplicit false

namespace ValuationHeights3.G
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences SupplementaryConsequences.C Function
open BoundContext.Generation2 (exists_limit_of_approx mem_defect_ideal_iff)
open SupplementaryConditions.K (growthRate Top On2 AlgIndependent)
open DerivationHeights.MinpolyAux (upperRay upperRay_eval upperRay_coeff)
open DerivationHeights.IntegralChangeOfBasis (weightedCopies eval_bind4)
attribute [local irreducible] slotDegree
variable {M δ e n x r : ℕ} {p : Ideal (FinSuccPolynomial M Qbar)} {S : IntegralBasis.IntegralChangeOfBasis.RationalOrbitConfiguration (M := M) algebraicTupleLogHeight δ e n} {Ω : Type} [Field Ω] [Algebra Qbar Ω] {z : Fin (M + 1) → Ω}

def V (S : IntegralBasis.IntegralChangeOfBasis.RationalOrbitConfiguration (M := M) algebraicTupleLogHeight δ e n) (x : ℕ) : Set (FinSuccPolynomial M Qbar) :=
  {P | ∃ e ≤ x, P.IsHomogeneous e ∧ ∀ a ∈ S.S, BoxRow (weightedCopies S.g) δ x a → eval a P = 0}
def tailComplementSum (S : IntegralBasis.IntegralChangeOfBasis.RationalOrbitConfiguration (M := M) algebraicTupleLogHeight δ e n) (x r : ℕ) : Set (Ideal (FinSuccPolynomial M Qbar)) :=
  {p | p.IsPrime ∧ V S x ⊆ p ∧ ∃ u : Fin r → Fin (M + 1), ∀ P, rename u P ∈ p → P = 0}
theorem tailComplementSum.lower_left_trace_eq_zero {x' : ℕ} (h : x ≤ x') : tailComplementSum S x' r ⊆ tailComplementSum S x r := fun _ a => ⟨a.1, fun _ ⟨e, b, c, d⟩ =>
  a.2.1 ⟨e, b.trans h, c, fun y u v => d y u (v.mono h)⟩, a.2.2⟩
theorem vanishing_polys_degree_bounded : SupplementaryConditions.K.filtrationScore (V S x) x := fun _ ⟨_, a, b, _⟩ => b.totalDegree_le.trans a
theorem algebraicIndependent_iff2 {u : Fin r → Fin (M + 1)} : AlgIndependent (z ∘ u) ↔ ∀ P, rename u P ∈ defectIdeal Qbar z → P = 0 :=
  algebraicIndependent_iff.trans (forall_congr' fun P => by rw [← aeval_rename]; rfl)
theorem kernel_mem_tail_iff_on_and_rank : defectIdeal Qbar z ∈ tailComplementSum S x r ↔ On2 (V S x) z ∧ (r : ℕ∞) ≤ growthRate Qbar z := by
  refine (and_iff_right (RingHom.ker_isPrime _)).trans (and_congr Iff.rfl ⟨fun ⟨u, h⟩ => (SupplementaryConditions.K.algIndep_iff_card_le_rank.1 (algebraicIndependent_iff2.2 h)).trans
    (Matroid.eRk_mono _ (Set.range_comp_subset_range _ _)), fun h => ?_⟩)
  obtain ⟨I, a, b, c⟩ := (Matroid.le_eRk_iff).1 h
  have := (Set.finite_of_encard_eq_coe c).to_subtype
  have ε : I ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, c]; rfl)
  choose u hu using fun i => a (ε.symm i).2
  exact ⟨u, algebraicIndependent_iff2.1 (by
    rw [show z ∘ u = Subtype.val ∘ ε.symm from funext hu]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 b) _ ε.symm.injective)⟩
theorem top (h : tailComplementSum S x (r + 1) = ∅) (m : defectIdeal Qbar z ∈ tailComplementSum S x r) : Top (V S x) z := ⟨(kernel_mem_tail_iff_on_and_rank.1 m).1, fun _ _ _ _ z' o _ =>
  le_trans (Order.le_of_lt_add_one (not_le.1 fun k => h.le (kernel_mem_tail_iff_on_and_rank.2 ⟨o, by exact_mod_cast k⟩))) (kernel_mem_tail_iff_on_and_rank.1 m).2⟩
theorem scale2 {c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := boostedConfig 6 0 ((Le.pairSub (self_le_T _ _)).pow (.of_le2 h
  ((((Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (self_le_T _ _))).of_le2 h').add Le.discriminant_estimates_le_bound).pow ((Le.mul (a := 1024) (b := 1024) Le.discriminant_estimates_le_bound Le.discriminant_estimates_le_bound).of_le2 (by norm_num)))))
theorem encard_tailComplementSum_le (l : M + 2 ≤ x) (h : tailComplementSum S x (r + 1) = ∅) : (tailComplementSum S x r).encard ≤ (T 6 x : ℕ) := by
  obtain ⟨c, b, g⟩ := SupplementaryConditions.K.FirstAuxIndex.minimalPrime_count_T_bound (Fin (M + 1))
  obtain ⟨Ps, a, g, -⟩ := g x _ (by omega) (vanishing_polys_degree_bounded (S := S))
  refine (Set.encard_le_encard (t := Ps) fun p m => ?_).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.2 (a.trans (scale2 b (by rw [Fintype.card_fin]; omega)))))
  obtain ⟨L, _, _, z, rfl, -⟩ := exists_limit_of_approx p m.1
  exact g L z (top h m)
theorem sector_and_auxiliary_inputs (l : M + 2 ≤ x) (t : Top (V S x) z) : ∃ ρ : FinSuccPolynomial M Qbar, ρ.totalDegree ≤ T 6 x ∧ aeval z ρ ≠ 0 ∧
    ∀ (L : Type) [Field L] [Algebra Qbar L] (w : Fin (M + 1) → L), On2 (V S x) w → upperRay w ρ ≠ 0 → ∀ P ∈ defectIdeal Qbar z, upperRay w P = 0 := by
  obtain ⟨c, b, g⟩ := SupplementaryConditions.K.FirstAuxIndex.effectiveGenericSpecialization_holds (Fin (M + 1))
  obtain ⟨ρ, a, g1, g2⟩ := g x _ Ω z (by omega) vanishing_polys_degree_bounded t
  refine ⟨ρ, a.trans (scale2 b (by rw [Fintype.card_fin]; omega)), g1, fun L _ _ w o n P m => ?_⟩
  have k : P * ρ ∈ (Ideal.span (V S x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
    exact fun a h => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 fun n =>
      g2 a (fun q u => h q (Ideal.subset_span u)) n m))
  replace k := RingHom.mem_ker.1 ((RingHom.ker_isPrime (aeval (R := Qbar) fun i => Polynomial.C (w i) * Polynomial.X)).radical_le_iff.2
    (Ideal.span_le.2 fun q u => by
      obtain ⟨_, -, v, -⟩ := id u
      exact (aeval_scaled_X_of_homogeneous w v).trans (by rw [o q u, map_zero, zero_mul])) k)
  rw [map_mul] at k
  exact (mul_eq_zero.1 k).resolve_right n
theorem aeval_eq_zero_of_upperRay_eq_zero {P : FinSuccPolynomial M Qbar} (h : upperRay z P = 0) : aeval z P = 0 := by
  simpa [h] using (upperRay_eval (x := z) P 1).symm
theorem hom (l : M + 2 ≤ x) (t : Top (V S x) z) : Hom (defectIdeal Qbar z) := fun P m j =>
  let ⟨_, _, a, b⟩ := sector_and_auxiliary_inputs l t
  (upperRay_coeff P j).symm.trans (by rw [b Ω z t.1 (mt aeval_eq_zero_of_upperRay_eq_zero a) P m, Polynomial.coeff_zero])

variable (A : IntegralBasis.IntegralChangeOfBasis.RationalOrbitConfiguration (M := M) algebraicTupleLogHeight δ e n)
theorem auxNode (l : e ≤ x) {a : ValuationHeights3.ProjCoords M} (o : On2 (V A x) a) (h : weightedCopies A.g a = 0) : a = 0 := by_contra fun k =>
  let ⟨P, b, c, d⟩ := A.nd a k h
  d (o P ⟨e, l, b, fun y u _ => c y u⟩)
theorem push (two : 2 ≤ δ) (l : M + δ + e ≤ x) (h : tailComplementSum A x (r + 1) = ∅) (m : p ∈ tailComplementSum A (δ * x) r) :
    p.comap (bind₁ A.g) ∈ tailComplementSum A x r := by
  obtain ⟨L, _, _, z, rfl, -⟩ := exists_limit_of_approx p m.1
  have t := top h (tailComplementSum.lower_left_trace_eq_zero (Nat.le_mul_of_pos_left _ (by omega)) m)
  rw [show (defectIdeal Qbar z).comap (bind₁ A.g) = defectIdeal Qbar (map_mem2 A.g z) from Ideal.ext fun P => Eq.congr_left (aeval_bind₁ z A.g P)]
  refine kernel_mem_tail_iff_on_and_rank.2 ⟨fun P ⟨d, a, b, c⟩ => (aeval_bind₁ z A.g P).symm.trans (m.2.1 ⟨_, Nat.mul_le_mul_left _ a, b.aeval _ A.hom,
    fun y u v => (eval_bind4 _ _ _).trans (c _ (A.mem y u).2.2 (v.next (by omega)))⟩), (kernel_mem_tail_iff_on_and_rank.1 m).2.trans (SupplementaryConditions.K.rank_le_of_range_subset_closure ?_)⟩
  obtain ⟨N, g, c⟩ := Compatibility.exists_power_combination_mem (I := defectIdeal Qbar z) (F := A.g) fun a o => auxNode A (by omega) fun q u => o (t.1 q u)
  rintro _ ⟨i, rfl⟩
  refine SupplementaryConditions.K.mem_closure_iff_is_algebraic_adjoin.2 (BoundContext.Generation2.integral_of_mem_all_valuation_rings _ fun O o k => (O.valuation_le_one_iff _).1 ?_).isAlgebraic
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  exact (Compatibility.valuation_le_max_valuation O z i).trans ((pow_le_one_iff (by omega)).1 ((Compatibility.exists_prime_valuation_of_not_integral (hom (by omega) t) A.hom c O
    (fun _ _ _ => (O.valuation_le_one_iff _).2 (o _)) le_rfl z0).trans ((one_mul _).trans_le (Finset.sup_le fun j _ =>
      (O.valuation_le_one_iff _).2 (k _ (Algebra.subset_adjoin ⟨j, rfl⟩))))))
theorem unmatched_card_bound_of_mixing (l : M + 2 ≤ x) (l' : x ≤ n + 1) (h : tailComplementSum A x 2 = ∅) : n < T 6 x := by
  let w : Fin (n + 1) → Fin (M + 1) → RatFunc Qbar := fun a => (RatFunc.X : RatFunc Qbar) • (algebraMap Qbar _ ∘ (A.u a).1)
  have ev : ∀ a {P : FinSuccPolynomial M Qbar} {d}, P.IsHomogeneous d → (P ∈ defectIdeal Qbar (w a) ↔ eval (A.u a).1 P = 0) := fun a P d u => by
    rw [mem_defect_ideal_iff, ArithmeticBackground.aeval_smul_of_is_homogeneous u, aeval_algebraMap_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ RatFunc.X_ne_zero), map_eq_zero]
    rfl
  choose i hi using fun a => Function.ne_iff.1 (A.mem _ (A.u a).2).1
  have := (Set.encard_le_encard_of_injOn (s := Set.univ) (t := tailComplementSum A x 1) (f := fun a => defectIdeal Qbar (w a)) (fun a _ => ⟨RingHom.ker_isPrime _,
    fun P ⟨d, _, b, c⟩ => (ev a b).2 (c _ (A.u a).2 (BoxRow.mono l' ((A.scaleChain a).imp fun _ s => by exact_mod_cast s))),
    fun _ => i a, algebraicIndependent_iff2.1 (algebraicIndependent_unique_type_iff.2 fun k =>
      RatFunc.transcendental_X (by
        have := k.mul (isAlgebraic_algebraMap ((A.u a).1 (i a))⁻¹)
        rwa [map_inv₀, show (w a ∘ fun _ : Fin 1 => i a) default = RatFunc.X * algebraMap Qbar _ ((A.u a).1 (i a)) from rfl,
          mul_inv_cancel_right₀ ((map_ne_zero _).2 (hi a))] at this))⟩) fun a _ b _ k => A.inj a b ((A.u a).1 (i b) / (A.u b).1 (i b))
      (funext fun j => by
        have u := (isHomogeneous_C_mul_X ((A.u b).1 (i b)) j).sub (isHomogeneous_C_mul_X ((A.u b).1 j) (i b))
        have := (ev a u).1 (k.ge ((ev b u).2 (by simp [mul_comm])))
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hi b)]
        linear_combination this)).trans (encard_tailComplementSum_le l h)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.cast_le.1 this
theorem ultrafilterProd (l : ℕ) : ∃ g : Fin (M + 1) → FinSuccPolynomial M Qbar, (∀ j, (g j).IsHomogeneous (δ ^ l)) ∧ weightedCopies g = (weightedCopies A.g)^[l] ∧
    ∀ p : Ideal (FinSuccPolynomial M Qbar), (Ideal.comap (bind₁ A.g))^[l] p = p.comap (bind₁ g) := by
  induction l with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X Qbar j, funext fun _ => funext fun j => eval_X j,
      fun p => Ideal.ext fun P => by simp⟩
  | succ l ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨fun j => bind₁ g (A.g j), fun j => (A.hom j).aeval g a, funext fun y => ?_, fun p => Ideal.ext fun P => ?_⟩
    · rw [iterate_succ_apply', ← b]
      exact funext fun j => eval_bind4 g y (A.g j)
    · rw [iterate_succ_apply', c]
      exact Iff.of_eq (congrArg (· ∈ p) (bind₁_bind₁ A.g g P))

theorem rankStructure (cut : EquationHeightBound) (two : 2 ≤ δ) (l : M + δ + e ≤ x) {G : ℕ} (hG : T 40 x ≤ G) (h : tailComplementSum A x (r + 2 + 1) = ∅)
    (ne : (tailComplementSum A (T 12 G) (r + 2)).Nonempty) : ∃ (κ δ' : ℕ) (D : depth4 M κ δ'), D.withinBounds (T 40 x) G := by
  have x1 := self_le_T 40 x
  have hGLe := hG.trans (self_le_T 9 G)
  have up : ∀ i, T 9 G ≤ δ ^ i * T 9 G := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  have it : ∀ i j, ∀ p ∈ tailComplementSum A (δ ^ (j + i) * T 9 G) (r + 2), (Ideal.comap (bind₁ A.g))^[i] p ∈ tailComplementSum A (δ ^ j * T 9 G) (r + 2) ∧
      ∀ a : ValuationHeights3.ProjCoords M, p ≤ defectIdeal Qbar a → (weightedCopies A.g)^[i] a = 0 → a = 0 := fun i j => by
    induction i with
    | zero => exact fun _ m => ⟨m, fun _ _ => id⟩
    | succ i ih =>
      intro p m
      have := up (j + i)
      have := up (j + (i + 1))
      have k := ih _ (push A two (by omega) (Set.subset_eq_empty (tailComplementSum.lower_left_trace_eq_zero (by omega)) h) (by rwa [← mul_assoc, ← pow_succ']))
      exact ⟨k.1, fun a o v => auxNode A (by omega) (fun q w => o (m.2.1 w)) (k.2 _ (fun P w => (eval_bind4 A.g a P).symm.trans (o w)) v)⟩
  obtain ⟨p, k, st, hPMem, hKPos, hKLe⟩ : ∃ p k, p ∈ tailComplementSum A (δ ^ (0 + k) * T 9 G) (r + 2) ∧ 0 < k ∧ k ≤ T 6 x ∧
      (Ideal.comap (bind₁ A.g))^[k] p = p := by
    obtain ⟨p, m⟩ := ne
    replace m : ∀ i j, j + i ≤ T 6 x → _ := fun i j a => (it i j p (tailComplementSum.lower_left_trace_eq_zero (boostedConfig 3 9 (((Le.pairSub (by omega)).pow
      (Le.pairSub ((le_T_of_le_T a).trans hGLe))).mul (Le.pairSub le_rfl))) m)).1
    by_contra! c
    have q : ∀ a b : Fin (T 6 x + 1), (Ideal.comap (bind₁ A.g))^[a] p = (Ideal.comap (bind₁ A.g))^[b] p → a ≤ b := fun a b u =>
      not_lt.1 fun v => c _ (a - b) (m b _ (by omega)) (by omega) (by omega) (by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), u])
    have := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun (a : Fin (T 6 x + 1)) _ => tailComplementSum.lower_left_trace_eq_zero ((x1.trans hGLe).trans (up 0))
      (m a 0 (by omega))) fun a _ b _ u => (q a b u).antisymm (q b a u.symm)).trans (encard_tailComplementSum_le (by omega) h)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  have nz := (it k 0 p st).2
  replace st := tailComplementSum.lower_left_trace_eq_zero (up _) st
  have m := tailComplementSum.lower_left_trace_eq_zero (x1.trans hGLe) st
  obtain ⟨g, g1, g2, hgProp⟩ := ultrafilterProd A k
  obtain ⟨L, _, _, z, rfl, -⟩ := exists_limit_of_approx p m.1
  have t := top h m
  have hMDeltaLe : M + δ ^ k ≤ T 40 x := boostedConfig 3 6 ((Le.pairSub (le_tower3 6)).add ((Le.pairSub (le_tower3 6)).pow (Le.pairSub hKPos)))
  obtain ⟨u, hu⟩ := m.2.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg Qbar (FinSuccPolynomial M Qbar ⧸ defectIdeal Qbar z) < _ from trdeg_lt_aleph0_of_finiteType)
  have d2 := AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => Ideal.Quotient.mkₐ Qbar (defectIdeal Qbar z) (X (u i)))
    (algebraicIndependent_iff.2 fun P a => hu P (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at a; rw [rename_eq_aeval]; exact a)))
  rw [hd, Cardinal.mk_fin, Nat.cast_le] at d2
  have mp : ∀ P ∈ defectIdeal Qbar z, bind₁ g P ∈ defectIdeal Qbar z := fun P a => ((hgProp _).symm.trans hKLe).ge a
  rw [← g2] at nz
  refine ⟨d - 1, _, ⟨two.trans (Nat.le_self_pow hPMem.ne' δ), by omega, _, m.1, hom (by omega) t, by rw [hd, Nat.sub_add_cancel (by omega)],
    g, g1, mp, nz⟩, hMDeltaLe, fun a v => ?_, fun a ⟨a0, a1, a2, _⟩ => ⟨1, ?_⟩, fun H ⟨h1, j, hjProp, h2⟩ => by_contra fun c => ?_⟩
  · obtain ⟨c, b, q⟩ := SupplementaryConditions.K.FirstAuxIndex.algebraicDependence_T_bound (Fin (M + 1)) (Option (Fin (r + 2)))
    have r1 : r + 2 ≤ M + 1 := by simpa using Nat.cast_le.1 ((kernel_mem_tail_iff_on_and_rank.1 m).2.trans (SupplementaryConditions.K.rank_le_card2 z))
    refine cut Qbar L _ _ (T 6 x) (z ∘ u) z ⟨algebraicIndependent_iff2.2 hu, by
      rw [Fintype.card_fin, Fintype.card_fin]; exact boostedConfig 1 0 ((Le.pairSub (le_tower3 0)).add (Le.pairSub (le_tower3 0))), fun i => ?_⟩ Qbar a
      fun P w y => v P w (y.trans (LiftConsistency 40 le_rfl))
    obtain ⟨χ, c1, c2, hChiProp⟩ := q x _ L z (fun o => X (o.elim i u)) (by omega) vanishing_polys_degree_bounded t (fun _ => by rw [totalDegree_X]; omega) fun w =>
      h.le ⟨m.1, m.2.1, (fun o => o.elim i u) ∘ _root_.finSuccEquiv (r + 2), algebraicIndependent_iff2.1 (by
        simp only [aeval_X] at w
        exact w.comp _ (_root_.finSuccEquiv (r + 2)).injective)⟩
    refine ⟨χ, c1, c2.trans (scale2 b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)), ?_⟩
    rw [← hChiProp]
    exact congrArg (aeval · χ) (funext fun o => by cases o <;> simp)
  · rw [one_smul]
    refine ⟨fun v => a0 (nz a a1 v), fun P w => (aeval_bind₁ a g P).symm.trans (a1 (mp P w)), fun j => ?_, BoxRow.topPath⟩
    obtain ⟨p', p1, p2⟩ := IntegralChangeOfBasis.exists_rational_homogeneous_approx (g1 j)
    have := a1 (st.2.1 ⟨_, by omega, (g1 j).sub p1, fun y w _ => by
      rw [map_sub, (p2 y (A.mem y w).2.1).2 ((A.mem _ (g2 ▸ Set.MapsTo.iterate (fun y w => (A.mem y w).2.2) k w : weightedCopies g y ∈ A.S)).2.1 j),
        sub_self]⟩)
    rw [mem_defect_ideal_iff, map_sub, sub_eq_zero] at this
    exact (p2 a a2).1.imp fun q v => this.trans v
  obtain ⟨ρ, r1, r2, hRhoProp⟩ := sector_and_auxiliary_inputs (by omega) t
  obtain ⟨i, hIMem, hEvalNe⟩ : ∃ i ∈ Finset.range (ρ.totalDegree + 1), aeval z (homogeneousComponent i ρ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine (m.1.mem_or_mem (st.2.1 ⟨_, boostedConfig 1 0 ((Le.pairSub (le_tower3 0 hjProp)).add (Le.pairSub (le_tower3 0 ((Finset.mem_range_succ_iff.1 hIMem).trans
    ((le_T_of_le_T r1).trans hG))))), h2.mul (homogeneousComponent_isHomogeneous i ρ), fun a v v' => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun w => by_contra fun y => c ⟨a, ⟨(A.mem a v).1, fun P o => aeval_eq_zero_of_upperRay_eq_zero (hRhoProp Qbar a
        (fun _ ⟨_, _, _, s⟩ => s a v (v'.mono (x1.trans hGLe))) (fun s => w ((upperRay_coeff ρ i).symm.trans (by rw [s, Polynomial.coeff_zero]))) P o), (A.mem a v).2.1,
        ?_⟩, y⟩))⟩)).elim h1 hEvalNe
  show BoxRow (weightedCopies g) _ G a
  rw [g2]
  exact (v'.mono (self_le_T 9 G)).ultrafilterProd k

theorem reduce2 (cut : EquationHeightBound) : AdaptedPolynomialBasis := fun G _ le M δ e n k₀ two l hLHyp A => by_contra fun no => by
  have s2 : ∀ i x, x ≤ (iterationDepthBound G)^[i] x := fun i =>
    id_le_iterate_of_id_le (f := iterationDepthBound G) (fun x => (self_le_T 40 x).trans ((le _).trans (self_le_T 12 _))) i
  have step : ∀ x r, k₀ ≤ x → tailComplementSum A x (r + 2 + 1) = ∅ → tailComplementSum A (iterationDepthBound G x) (r + 2) = ∅ := fun x r a h =>
    Set.not_nonempty_iff_eq_empty.1 fun ne =>
      let ⟨κ, δ', D, o⟩ := rankStructure A cut two (l.trans a) (le _) h ne
      no ⟨κ, δ', _, D, o⟩
  have : ∀ i r, i + r = M → tailComplementSum A ((iterationDepthBound G)^[i] k₀) (r + 2) = ∅ := fun i => by
    induction i with
    | zero =>
      refine fun r a => Set.eq_empty_of_forall_notMem fun p m => ?_
      obtain ⟨L, _, _, z, rfl, -⟩ := exists_limit_of_approx p m.1
      have := Nat.cast_le.1 ((kernel_mem_tail_iff_on_and_rank.1 m).2.trans (SupplementaryConditions.K.rank_le_card2 z))
      rw [Fintype.card_fin] at this
      omega
    | succ i ih => exact fun r a => by rw [iterate_succ_apply']; exact step _ r (s2 _ _) (ih (r + 1) (by omega))
  have b := s2 M k₀
  have c : (iterationDepthBound G)^[M] k₀ ≤ (iterationDepthBound G)^[M + 2] k₀ := by rw [add_comm, iterate_add_apply]; exact s2 _ _
  exact (unmatched_card_bound_of_mixing A (by omega) ((c.trans ((self_le_T 9 _).trans hLHyp)).trans n.le_succ) (this M 0 rfl)).not_ge ((T_mono (by omega) c).trans hLHyp)

end ValuationHeights3.G
