import P.M46214
import P.M44118
import P.M01690
import P.M81211

/-!
# Factorization and bounded-weight membership for Witt-coordinate polynomials

The coordinate substitution writes the evaluation as a sum of Taylor terms.
At weight at least one, the relation itself supplies the required factor.
Below weight one, the order of vanishing supplies a high power of the chosen
parameter. The estimate on k leaves room for all remaining factors.
-/

noncomputable section
open w439130
open MvPolynomial w357961.w560388.w846893

namespace RationalAbcReading.Original

open w357961.w560388.w846893 renaming
  v973332 → WittCoordIdx,
  w158898 → constDepth,
  v129527 → WittPoly,
  w300491 → WittTuple,
  w695311 → ev_X,
  v174850 → WittExponent,
  w548977 → weightedHomogSubmodule,
  v957260 → multiIndexWeight,
  w595802 → weightedHomog_pow_mem,
  w763942 → multiIndexWeight_add,
  w256183 → weightedHomog_mul_mem,
  w269440 → coordWeight,
  w271546 → weightedDegLe,
  w606670 → mem_weightedDegLe,
  w073840 → multiIndexWeight_nonneg,
  v393700 → ev_add_taylor,
  w968919 → ev_map_eq,
  w780248 → deriv_mem_weightedDegLe,
  w910113 → mem_weightedDegGeOne,
  w423200 → mem_weightedHomogSubmodule,
  w296434 → localJetTuple,
  v514491 → parameterCoord,
  w201001 → mem_vanishingOrder,
  w199037 → frobeniusWittLift,
  w317477 → genericWitt,
  w294710 → weightedDegLe_mul_mem
open w357961.w560388.w846893.w270500 renaming
  w221478 → multiIndexWeight_single,
  w236240 → X_pow_mem_weightedHomog,
  w524617 → exists_X_pow_mul_of_support_le
open w439130.w564828 renaming
  w650546 → FactorMembershipStep,
  w937576 → FactorVar,
  w601466 → relationWittTuple
open w439130 renaming
  w783971 → boundedRelationSubmodule

-- Project 11 · P.M12917 · lines 11–148
namespace SingleCoordinate

variable {K : Type} [Field K] {m : ℕ}

-- Retargets a two-variable Witt coordinate index to a chosen slot among the three
-- relation variables while preserving its Witt level.
def retargetCoord {m : ℕ} (v : Fin 3) (w : WittCoordIdx (constDepth 2 (m + 1))) : WittCoordIdx fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

-- Defines the algebra homomorphism sending coordinates of the chosen input variable
-- to the target relation slot and zeroing the other variable.
def singleCoordHom (m : ℕ) (j : Fin 2) (v : Fin 3) : WittPoly K (constDepth 2 (m + 1)) →ₐ[K] WittPoly K fun _ :
    Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (retargetCoord v w) else 0

-- Evaluating a two-variable polynomial at a single-coordinate Witt vector agrees
-- with evaluating its retargeted image at the full three-variable tuple.
theorem ev_single_eq {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : WittTuple p (Fin 3) S)
    (Q : WittPoly K (constDepth 2 (m + 1))) :
    ev K (constDepth 2 (m + 1)) (Pi.single j (y v) : WittTuple p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (singleCoordHom m j v Q) := by
  have h : (ev K (constDepth 2 (m + 1)) (Pi.single j (y v) : WittTuple p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (singleCoordHom m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, ev_X, singleCoordHom, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, ev_X]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

-- Shows by induction on the exponent multi-index that retargeting a monomial
-- preserves weighted homogeneity and total weight.
theorem singleCoordHom_monomial_mem_homog (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : WittExponent (constDepth 2 (m + 1))) :
    singleCoordHom (K := K) m j v (monomial I 1) ∈ weightedHomogSubmodule p (fun _ : Fin 3 => m + 1) K 1 (multiIndexWeight p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show multiIndexWeight p 1 (0 : WittExponent (constDepth 2 (m + 1))) = 0 from map_zero _]
    simpa using weightedHomog_pow_mem (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : WittPoly K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, multiIndexWeight_add, multiIndexWeight_single]
    refine weightedHomog_mul_mem ?_ ih
    rw [singleCoordHom, aeval_X]
    split_ifs with hw
    · have h := X_pow_mem_weightedHomog (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (retargetCoord v w) n
      have hcoord_weight : coordWeight p (retargetCoord v w) = coordWeight p w := rfl
      simpa [hcoord_weight] using h
    · rw [zero_pow hn]
      exact zero_mem _

end SingleCoordinate
open SingleCoordinate

-- Proves that a bounded-weight polynomial with sufficient vanishing order lies in
-- the product of the lifted factor-plus-relations submodule and the degree-k weight
-- space.
theorem factor_membership : FactorMembershipStep := by
  classical
  intro hparam_sub hev_bounds p _ K _ r m N G k v e g P hk hP hvanish hg
  obtain ⟨ψ, hpsi_param, hpsi_weight, hembed_decomp⟩ := hparam_sub p K r m v e
  obtain ⟨hjet_weight, hrel_weight⟩ := hev_bounds p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have hk_real : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have hN_le_k : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  -- Establishes the arithmetic budget showing that the weighted degrees of the jet
  -- derivative and the perturbation fit inside k.
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : WittPoly K fun _ : FactorVar r => m + 1} {γ γ' : ℝ}, Q ∈ weightedDegLe p _ K 1 γ → γ ≤ γ' →
      Q ∈ weightedDegLe p _ K 1 γ' := fun h hγ => mem_weightedDegLe.2 fun a ha => (mem_weightedDegLe.1 h a ha).trans hγ
  have hI0 : ∀ I : WittExponent (constDepth 2 (m + 1)), 0 ≤ multiIndexWeight p 1 I := fun I => multiIndexWeight_nonneg
      (fun _ => zero_le_one) I
  -- Rewrites the embedded polynomial via the local substitution decomposition and
  -- expands the perturbation using the Witt-vector Taylor formula.
  rw [hembed_decomp P, ev_add_taylor _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← ev_map_eq ψ, ev_single_eq (![0, 1, 0] v) v (relationWittTuple p K r m)]
  have hderiv_mem : D p K I P ∈ weightedDegLe p _ K 1 N :=
    mem_weightedDegLe.2 fun a ha => (mem_weightedDegLe.1 (deriv_mem_weightedDegLe I hP) a ha).trans (by linarith [hI0 I])
  have hjet_deriv_mem := hjet_weight v ((e : ℕ) + 1) N (D p K I P) hN hderiv_mem
  have hmon_homog := singleCoordHom_monomial_mem_homog (K := K) p (![0, 1, 0] v) v I
  -- Splits each Taylor term according to whether the multi-index weight is at least 1
  -- or strictly less than 1.
  by_cases h1 : 1 ≤ multiIndexWeight p 1 I
  · by_cases hIN : multiIndexWeight p 1 I ≤ N
    · have hrel_ideal_mem : ev K _ (relationWittTuple p K r m) (singleCoordHom m (![0, 1, 0] v) v (monomial I 1)) ∈
          boundedRelationSubmodule p K (m + 1) k (relationWittTuple p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (relationWittTuple p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact mem_weightedDegGeOne.2 fun a ha => (mem_weightedHomogSubmodule.1 hmon_homog a ha).symm ▸ h1
        · refine mem_weightedDegLe.2 fun a ha => ?_
          rw [mem_weightedHomogSubmodule.1 hmon_homog a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hrel_ideal_mem)
        (mono (hpsi_weight _ _ (by positivity) hjet_deriv_mem) (by nlinarith))
    -- When the Taylor index weight exceeds N, the derivative vanishes identically
    -- because every remaining monomial would have negative weight.
    · have hz : D p K I P = 0 := by
        by_contra hderiv_ne
        obtain ⟨a, ha⟩ := support_nonempty.2 hderiv_ne
        have h2 := mem_weightedDegLe.1 (deriv_mem_weightedDegLe I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    -- When the Taylor index weight is less than 1, the vanishing order bound forces
    -- every monomial in the evaluated derivative to be divisible by the parameter raised
    -- to p^m G.
    have hM : ∀ a ∈ (ev K _ (localJetTuple p K m v ((e : ℕ) + 1)) (D p K I P)).support,
        p ^ m * G ≤ a (parameterCoord m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * multiIndexWeight p 1 I ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m :=
        mem_vanishingOrder.1 hvanish I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * multiIndexWeight p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (parameterCoord m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    -- Factors out this parameter power, bounds the weighted degree of the quotient and
    -- the relation factor, and maps the parameter power to the lifted G-th factor power
    -- via psi.
    obtain ⟨R, hR⟩ := exists_X_pow_mul_of_support_le hM
    have hquot_mem : R ∈ weightedDegLe p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine mem_weightedDegLe.2 fun b hb => ?_
      have hs : Finsupp.single (parameterCoord m) (p ^ m * G) + b ∈
          (ev K _ (localJetTuple p K m v ((e : ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := mem_weightedDegLe.1 hjet_deriv_mem _ hs
      rw [multiIndexWeight_add] at h5
      linarith [multiIndexWeight_nonneg (p := p) (dep := constDepth 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (parameterCoord m) (p ^ m * G))]
    have hmon_ev_mem : ev K _ (relationWittTuple p K r m) (singleCoordHom m (![0, 1, 0] v) v (monomial I 1)) ∈
        weightedDegLe p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      hrel_weight 1 _ zero_le_one (mem_weightedDegLe.2 fun a ha => (mem_weightedHomogSubmodule.1 hmon_homog a ha).le.trans h1.le)
    have hU : frobeniusWittLift p (fun _ : FactorVar r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, frobeniusWittLift, aeval_X]
      simp [genericWitt, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, hpsi_param, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (weightedDegLe_mul_mem (hpsi_weight _ R (by positivity) hquot_mem) hmon_ev_mem) hbound)

end RationalAbcReading.Original

end
