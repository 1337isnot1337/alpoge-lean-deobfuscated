/- Reading edition
Uses prescribed pole orders and separation of finitely many places to obtain generators
with a monic polynomial relation and genus-dependent degree bounds.
-/

import P.Arithmetic.B.BivariateEvaluationAndDifferentiation
import P.Arithmetic.H.HypothesisBundleChainSecondHalf

noncomputable section
namespace ArithmeticCore.Pipeline
open Local4 coordinateData.V Polynomial IntermediateField Module WithZero
open scoped Classical Polynomial.Bivariate

namespace BoundedFunctionFieldGenerators
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

theorem weight_le_of_distinct_weights (o : Place2 K L) {ι : Type} {s : Finset ι} {f : ι → L} {w : ι → ℤ} (hw : ∀ i ∈ s, o.1 (f i) = exp (w i))
    (inj : ∀ i ∈ s, ∀ j ∈ s, w i = w j → i = j) {n : ℤ} (h : o.1 (∑ i ∈ s, f i) = exp n) {i : ι} (hi : i ∈ s) :
    w i ≤ n := by
  obtain ⟨j, hj, le⟩ := s.exists_max_image w ⟨i, hi⟩
  rw [o.1.map_sum_eq_of_lt hj, hw j hj, exp_inj] at h
  · exact h ▸ le i hi
  · intro i hi
    obtain ⟨hi, n⟩ := Finset.mem_sdiff.1 hi
    rw [hw i hi, hw j hj, exp_lt_exp]
    exact (le i hi).lt_of_ne fun e => n (Finset.mem_singleton.2 (inj i hi j hj e))

theorem natDegree_coeff_le2 (o : Place2 K L) {a : ℕ} (hx : o.1 x = exp (a : ℤ)) (hy : o.1 y = exp ((a + 1 : ℕ) : ℤ)) {G : K[X][Y]}
    (m : G.Monic) (hd : G.natDegree = a) (hG : aevalAeval x y G = 0) (j : ℕ) : (G.coeff j).natDegree ≤ a + 1 := by
  rcases lt_trichotomy j G.natDegree with l | rfl | l
  swap
  · simp [m.coeff_natDegree]
  swap
  · simp [coeff_eq_zero_of_natDegree_lt l]
  rcases eq_or_ne (G.coeff j) 0 with e | n
  · simp [e]
  have e : ∑ p ∈ (Finset.range a).sigma fun j => (G.coeff j).support,
      algebraMap K L ((G.coeff p.1).coeff p.2) * x ^ p.2 * y ^ p.1 = -y ^ a := by
    rw [m.as_sum, hd] at hG
    rw [Finset.sum_sigma, eq_neg_iff_add_eq_zero, add_comm, ← hG]
    simp only [map_add, map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, ← Finset.sum_mul]
    simp only [aeval_def, eval₂_eq_sum, sum_def]
  have := weight_le_of_distinct_weights o (w := fun p => p.2 * a + p.1 * (a + 1 : ℕ)) (n := a * (a + 1 : ℕ))
    (i := ⟨j, (G.coeff j).natDegree⟩) (fun p hp => ?_) ?_
    (by rw [e, Valuation.map_neg, map_pow, hy, ← exp_nsmul, nsmul_eq_mul])
    (Finset.mem_sigma.2 ⟨Finset.mem_range.2 (hd ▸ l), natDegree_mem_support_of_nonzero n⟩)
  · have a0 : 0 < a := by omega
    refine Nat.le_of_mul_le_mul_left ?_ a0
    dsimp only at this
    push_cast at this
    nlinarith
  · rw [map_mul, map_mul, map_pow, map_pow, hx, hy, o.2.2 _ (Polynomial.mem_support_iff.1 (Finset.mem_sigma.1 hp).2),
      one_mul, ← exp_nsmul, ← exp_nsmul, ← exp_add, nsmul_eq_mul, nsmul_eq_mul]
  · rintro ⟨j, i⟩ h ⟨j', i'⟩ h' e
    have h := Finset.mem_range.1 (Finset.mem_sigma.1 h).1
    have h' := Finset.mem_range.1 (Finset.mem_sigma.1 h').1
    have e : j + (i + j) * a = j' + (i' + j') * a := by
      dsimp only at e
      push_cast at e
      zify
      linarith
    have := congrArg (· % a) e
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this
    subst this
    have := Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel e)
    rw [show i = i' by omega]

theorem le_one_of_ne_pole {o P : Place2 K L} {a : ℕ} (h : x ∈ combinedStageValue (a • point2 o)) (n : P ≠ o) : P.1 x ≤ 1 := by
  simpa [n.symm] using mem_riemann_roch_iff_valuation_le.1 h P

variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem transcendental_of_pole_order {o : Place2 K L} {a : ℕ} (h : x ∈ combinedStageValue ((a + 1) • point2 o)) (hx : o.1 x = exp ((a + 1 : ℕ) : ℤ)) :
    1 < o.1 x ∧ Transcendental K x ∧ finrank K⟮x⟯ L = a + 1 := by
  have l : 1 < o.1 x := by rw [hx, ← exp_zero, exp_lt_exp]; omega
  have t := transcendental_of_val_ne_one o (fun e => by simp [e] at l) l.ne'
  have e : (principalDivisorOfFunction K x)⁻ = (a + 1) • point2 o := Finsupp.ext fun P => by
    rcases eq_or_ne P o with rfl | n
    · simp [negPart_def, principal_divisor_apply, ord_eq_neg_of_valuation_eq_exp hx]; omega
    · simpa [negPart_def, principal_divisor_apply, n.symm] using (P.order_nonneg_iff_valuation_le_one2 x).2 (le_one_of_ne_pole h n)
  have := degree_pole_divisor_eq_finrank t
  rw [e] at this
  exact ⟨l, t, by simp at this; omega⟩

theorem exists_monic_relation_of_generators (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (h : ∀ P : Place2 K L, P.1 x ≤ 1 → P.1 y ≤ 1) :
    ∃ G : K[X][Y], G.Monic ∧ G.natDegree = finrank K⟮x⟯ L ∧ aevalAeval x y G = 0 := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower tr
  have e' : algebraMap K[X] L = (aeval x : K[X] →ₐ[K] L).toRingHom := RingHom.ext e
  obtain ⟨p, m, hp⟩ := isIntegral_of_valuation_bounds (aeval x : K[X] →ₐ[K] L).range (fun P l => h P (l x ⟨X, by simp⟩))
    ⟨x, ⟨X, by simp⟩, tr⟩
  obtain ⟨q, rfl, -, m'⟩ := lifts_and_degree_eq_and_monic (f := (aeval x : K[X] →ₐ[K] L).rangeRestrict.toRingHom)
    (map_surjective _ (AlgHom.rangeRestrict_surjective _) p) m
  have i : IsIntegral K[X] y := ⟨q, m', by rw [eval₂_map] at hp; rwa [e']⟩
  refine ⟨_, minpoly.monic i, ?_, by rw [aeval_aeval_eq_eval_map7, eval_map, ← e']; exact minpoly.aeval _ _⟩
  rw [← finrank_top', ← adjoin_simple_top_of_adjoin_pair_top top, adjoin.finrank i.tower_top, minpoly.isIntegrallyClosed_eq_field_fractions' _ i,
    (minpoly.monic i).natDegree_map]

theorem exists_mem_riemannRoch_exact_pole [CharZero K] (h : LargeDegreeDimensionAndApproximation) {D : Divisor3 K L} (hD : 2 * (genus2 K L : ℤ) ≤ D.degree) (P : Place2 K L) :
    ∃ f ∈ combinedStageValue D, P.1 f = exp (D P) := by
  obtain ⟨f, hf, e⟩ := exists_simultaneous_valuation_eq (A := D) le_rfl {P} fun P _ l => by
    have h₁ := (h K L).1 D (by omega)
    have h₂ := (h K L).1 (D - point2 P) (by simpa using hD)
    have : divisorSpaceDimension D ≤ divisorSpaceDimension (D - point2 P) := Submodule.finrank_mono l
    simp at h₂
    omega
  exact ⟨f, hf, e P (Finset.mem_singleton_self P)⟩

theorem exists_separating_function [CharZero K] (h : LargeDegreeDimensionAndApproximation) {D : Divisor3 K L} (hD : 2 * (genus2 K L : ℤ) + 1 ≤ D.degree) (o : Place2 K L)
    {S : Set (Place2 K L)} (hS : S.Finite) : ∃ f ∈ combinedStageValue D, o.1 f = exp (D o) ∧
      ∀ P ∈ S, ∀ P' ∈ S, P.ev (f * P.u ^ D P) = P'.ev (f * P'.u ^ D P') → P = P' := by
  choose l hl hl' using lead D
  have := hS.to_subtype
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i : Option {p : S × S // p.1.1 ≠ p.2.1} =>
    LinearMap.ker (i.elim (l o) fun p => l p.1.1 - l p.1.2)) (by
      rintro (_ | ⟨⟨P, P'⟩, n⟩) e
      · obtain ⟨f, m, hf⟩ := exists_mem_riemannRoch_exact_pole h (D := D) (by omega) o
        exact not_mem_sub_point_of_valuation_eq hf ((hl' o ⟨f, m⟩).1 (e.ge Submodule.mem_top))
      · obtain ⟨f, m, hf⟩ := exists_mem_riemannRoch_exact_pole h (D := D - point2 P') (by simp; omega) P
        have m' : f ∈ combinedStageValue D := divisor_space_mono (sub_le_self _ (by simp)) m
        have : l P ⟨f, m'⟩ - l P' ⟨f, m'⟩ = 0 := e.ge (Submodule.mem_top (x := (⟨f, m'⟩ : combinedStageValue D)))
        rw [(hl' P' ⟨f, m'⟩).2 m, sub_zero, hl'] at this
        exact not_mem_sub_point_of_valuation_eq (by simpa [Finsupp.single_eq_of_ne n] using hf) this)
  refine ⟨f, f.2, valuation_eq_of_mem_not_mem_sub_point f.2 fun c => hf none ((hl' o f).2 c), fun P m P' m' e => by_contra fun n => ?_⟩
  exact hf (some ⟨(⟨P, m⟩, ⟨P', m'⟩), n⟩) (show l P f - l P' f = 0 by rw [hl, hl, e, sub_self])

end BoundedFunctionFieldGenerators
open BoundedFunctionFieldGenerators

theorem bounded_generators_of_divisor_data (h : HypModelRefinement) : UniformBoundedPlanePresentation := by
  refine fun g m => ⟨2 * g + 1 + 1, ?_⟩
  rintro K L _ _ _ _ _ _ P rfl -
  obtain ⟨o, ho⟩ := (Set.finite_range P).exists_notMem
  have ne : ∀ j, P j ≠ o := fun j e => ho ⟨j, e⟩
  obtain ⟨x, hxMem, hx⟩ := exists_mem_riemannRoch_exact_pole h.hCombination4 (D := (2 * genus2 K L + 1) • point2 o)
    (by rw [map_nsmul]; simp) o
  replace hx : o.1 x = exp ((2 * genus2 K L + 1 : ℕ) : ℤ) := by simpa using hx
  obtain ⟨l, tr, hLift⟩ := transcendental_of_pole_order hxMem hx
  obtain ⟨y, my, hy, sep⟩ := BoundedFunctionFieldGenerators.exists_separating_function h.hCombination4 (D := (2 * genus2 K L + 1 + 1) • point2 o)
    (by rw [map_nsmul]; simp) o
    (finite_evaluation_fibers tr (Set.finite_range fun j => (P j).ev x))
  replace hy : o.1 y = exp ((2 * genus2 K L + 1 + 1 : ℕ) : ℤ) := by simpa using hy
  obtain ⟨-, -, ry⟩ := transcendental_of_pole_order my hy
  have d₁ := finrank_dvd_of_le_left (show K⟮x⟯ ≤ K⟮x, y⟯ from adjoin.mono _ _ _ (by simp))
  have d₂ := finrank_dvd_of_le_left (show K⟮y⟯ ≤ K⟮x, y⟯ from adjoin.mono _ _ _ (by simp))
  have top : K⟮x, y⟯ = ⊤ := finrank_eq_one_iff_eq_top.1 (Nat.dvd_one.1 ((Nat.dvd_add_right d₁).1 (by rwa [hLift, ← ry])))
  have no : ∀ P : Place2 K L, P.1 x ≤ 1 → P ≠ o := fun P hP e => l.not_ge (e ▸ hP)
  obtain ⟨G, mG, hd, hG⟩ := exists_monic_relation_of_generators tr top fun P hP => le_one_of_ne_pole my (no P hP)
  refine ⟨x, y, G, fun j => (P j).ev x, fun j => (P j).ev y, tr, mG, hd,
    ⟨by omega, natDegree_coeff_le2 o hx hy mG (hd.trans hLift) hG⟩, hG, top, fun j P' => ⟨?_, fun ⟨a, b⟩ => ?_⟩⟩
  · rintro rfl
    exact ⟨Place2.valuation_sub_ev_lt_one _ (le_one_of_ne_pole hxMem (ne j)), Place2.valuation_sub_ev_lt_one _ (le_one_of_ne_pole my (ne j))⟩
  · refine sep P' ⟨j, (P'.ev_eq_of_residue a).symm⟩ _ ⟨j, rfl⟩ ?_
    simpa [(ne j).symm, (no P' (val_le_one_of_sub_constant_lt_one P' a)).symm] using P'.ev_eq_of_residue b

end ArithmeticCore.Pipeline
