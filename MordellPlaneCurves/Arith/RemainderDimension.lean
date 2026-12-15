import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import MordellPlaneCurves.Arith.WeightedBivariate
import MordellPlaneCurves.Arith.WeightedRemainder

/-!
# Characteristic-p Multiplication Rank Bound and Nonvanishing Witt-Lift Remainder

Reading edition of project 11 `P.M10611` Layer 3/4 arithmetic witness modules:
- `P.M51532` (lines 1–203): proof of `MulLeftDimensionBoundProp`
  (`mulLeftDimensionBound_holds` / `w940527`), bounding below the rank of multiplication by
  `coeffDeriv G ^ p` in `AdjoinRoot G ⧸ (derivative G ^ p)` using generalized eigenspace
  charpoly divisibility and Smith normal form norms.
- `P.M83091` (lines 1–242): existence of a `WittLiftCongruence` with small-degree remainders
  `(R, R')` and `¬ G ∣ R'` (`exists_wittLiftCongruence_small_remainder` / `w890505`).
- `P.M38861` (lines 1–166): boosting a small-remainder `WittLiftCongruence` via the Jacobian
  bracket and algebraic norm inversion so that `evalBivariate R t0 s0 + evalBivariate R' t0 s0 * t1 ≠ 0`
  (`exists_wittLiftCongruence_eval_ne_zero` / `w706829`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial Module

/-! ### Characteristic-Polynomial Rank Lower Bound (`P.M51532`) -/

section Charpoly

variable {K : Type*} [Field K]

-- Project 11 · P.M51532 · lines 14–124

-- w235325
private lemma maxGenEigenspace_eq_ker_pow {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) (μ : K) {k : ℕ}
    (hk : f.maxGenEigenspaceIndex μ ≤ k) :
    f.maxGenEigenspace μ = LinearMap.ker ((f - μ • 1) ^ k) := by
  refine le_antisymm ?_ fun v hv ↦ (f.mem_maxGenEigenspace μ v).2 ⟨k, hv⟩
  rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat]
  exact fun v hv ↦ Module.End.pow_map_zero_of_le hk hv

-- w868200
private lemma finrank_ker_eq_finrank_quotient_range {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : Module.End K V) :
    Module.finrank K (LinearMap.ker φ) = Module.finrank K (V ⧸ LinearMap.range φ) := by
  have := LinearMap.finrank_range_add_finrank_ker φ
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range φ)
  omega

-- w812076
private lemma charpoly_dvd_of_surjective_semiconj [IsAlgClosed K] {V W : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : Module.End K V) (g : Module.End K W) (π : V →ₗ[K] W) (hπ : Function.Surjective π)
    (h : g ∘ₗ π = π ∘ₗ f) : g.charpoly ∣ f.charpoly := by
  classical
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (LinearMap.charpoly_monic g).ne_zero ?_
  rw [Multiset.le_iff_count]
  intro μ
  rw [count_roots, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  set k := f.maxGenEigenspaceIndex μ + g.maxGenEigenspaceIndex μ
  rw [maxGenEigenspace_eq_ker_pow f μ (k := k) (Nat.le_add_right _ _),
    maxGenEigenspace_eq_ker_pow g μ (k := k) (Nat.le_add_left _ _),
    finrank_ker_eq_finrank_quotient_range, finrank_ker_eq_finrank_quotient_range]
  have hc := Module.End.commute_pow_left_of_commute
    (f := π) (g := f - μ • 1) (g₂ := g - μ • 1)
    (by ext v; simpa using LinearMap.congr_fun h v) k
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Submodule.mapQ _ _ π ?_) fun w ↦ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨π v, LinearMap.congr_fun hc v⟩
  · obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

-- w663527
private def lsmulXEnd (K V : Type*) [Field K] [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] : Module.End K V :=
  (LinearMap.lsmul K[X] V X).restrictScalars K

-- w095214
private lemma charpoly_lsmulXEnd_congr {V W : Type*} [AddCommGroup V] [Module K[X] V] [Module K V]
    [IsScalarTower K K[X] V] [FiniteDimensional K V] [AddCommGroup W] [Module K[X] W]
    [Module K W] [IsScalarTower K K[X] W] [FiniteDimensional K W] (e : V ≃ₗ[K[X]] W) :
    (lsmulXEnd K W).charpoly = (lsmulXEnd K V).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K) (lsmulXEnd K V)]
  congr 1
  ext w
  simp [LinearEquiv.conj_apply, lsmulXEnd]

-- w437065
private lemma charpoly_lsmulXEnd_quotient_span {d : K[X]} (hd : d ≠ 0)
    [Module.Finite K (K[X] ⧸ Ideal.span {d})] :
    (lsmulXEnd K (K[X] ⧸ Ideal.span {d})).charpoly = d * C d.leadingCoeff⁻¹ := by
  let pb := AdjoinRoot.powerBasis hd
  have : Module.Finite K (AdjoinRoot d) := pb.finite
  have hT : lsmulXEnd K (K[X] ⧸ Ideal.span {d}) =
      Algebra.lmul K (AdjoinRoot d) (AdjoinRoot.root d) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk _ (X * q) = Ideal.Quotient.mk _ X * Ideal.Quotient.mk _ q
    rw [map_mul]
  have hc := charpoly_leftMulMatrix pb
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hd, Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix] at hc
  rw [hT]
  exact hc

-- w437333
private lemma charpoly_lsmulXEnd_pi_quotient_span {n : ℕ} (d : Fin n → K[X]) (hd : ∀ i, d i ≠ 0)
    [∀ i, Module.Finite K (K[X] ⧸ Ideal.span {d i})] :
    (lsmulXEnd K ((i : Fin n) → K[X] ⧸ Ideal.span {d i})).charpoly =
      ∏ i, d i * C (d i).leadingCoeff⁻¹ := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [charpoly_lsmulXEnd_congr (Fin.consLinearEquiv K[X] fun i ↦ K[X] ⧸ Ideal.span {d i}),
      show lsmulXEnd K ((K[X] ⧸ Ideal.span {d 0}) ×
          ((i : Fin n) → K[X] ⧸ Ideal.span {d i.succ})) =
        (lsmulXEnd K _).prodMap (lsmulXEnd K _) from rfl, LinearMap.charpoly_prodMap,
      charpoly_lsmulXEnd_quotient_span (hd 0), ih _ fun i ↦ hd i.succ, Fin.prod_univ_succ]

-- w835927
private lemma associated_charpoly_lsmulXEnd_norm {S : Type*} [CommRing S] [IsDomain S]
    [Algebra K[X] S] [Algebra K S] [IsScalarTower K K[X] S] {n : ℕ}
    (b : Module.Basis (Fin n) K[X] S) {x : S} (hx : x ≠ 0) :
    ∃ _ : Module.Finite K (S ⧸ Ideal.span {x}),
      Associated (lsmulXEnd K (S ⧸ Ideal.span {x})).charpoly (Algebra.norm K[X] x) := by
  have hI : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hd := Ideal.smithCoeffs_ne_zero b _ hI
  let e := Ideal.quotientEquivPiSpan (Ideal.span {x}) b hI
  have : Module.Finite K (S ⧸ Ideal.span {x}) := Module.Finite.equiv (e.symm.restrictScalars K)
  refine ⟨this, ?_⟩
  rw [← charpoly_lsmulXEnd_congr e, charpoly_lsmulXEnd_pi_quotient_span _ hd]
  refine .trans (.prod _ _ _ fun i _ ↦ associated_mul_unit_left _ _ ?_)
    (associated_norm_prod_smith b hx).symm
  exact isUnit_C.2 (inv_ne_zero (leadingCoeff_ne_zero.2 (hd i))).isUnit

-- w177083
private lemma charpoly_lsmulXEnd_dvd_of_le [IsAlgClosed K] {S : Type*} [CommRing S]
    [Algebra K[X] S] [Algebra K S] [IsScalarTower K K[X] S] {I J : Ideal S} (hIJ : I ≤ J)
    [Module.Finite K (S ⧸ I)] [Module.Finite K (S ⧸ J)] :
    (lsmulXEnd K (S ⧸ J)).charpoly ∣ (lsmulXEnd K (S ⧸ I)).charpoly :=
  charpoly_dvd_of_surjective_semiconj _ _
    ((Ideal.Quotient.factorₐ K[X] hIJ).toLinearMap.restrictScalars K)
    (Ideal.Quotient.factor_surjective hIJ)
    (LinearMap.ext fun v ↦ (map_smul (Ideal.Quotient.factorₐ K[X] hIJ) (X : K[X]) v).symm)

end Charpoly

-- Project 11 · P.M51532 · lines 126–203

/-- Verification of `MulLeftDimensionBoundProp`: multiplication by `coeffDeriv G ^ p` on
`AdjoinRoot G ⧸ (derivative G ^ p)` has `K`-rank at least `p * (2 * N + 1)`. (`w940527`) -/
theorem mulLeftDimensionBound_holds : MulLeftDimensionBoundProp := by
  intro K _ _ p _ _ a N G b c Δ hA _
  classical
  obtain ⟨u, v, hgcd⟩ := hA.small_common_gcd
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible)
  let basisG := (AdjoinRoot.powerBasis' hA.monic).basis
  have : Module.Free K[X] (AdjoinRoot G) := .of_basis basisG
  have : Module.Finite K[X] (AdjoinRoot G) := .of_basis basisG
  set x := AdjoinRoot.mk G (derivative G ^ p) with hx
  set y := AdjoinRoot.mk G (coeffDeriv G ^ p) with hy
  set w := AdjoinRoot.mk G ((u * derivative G + v * coeffDeriv G) ^ p) with hw
  set Φ := Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * coeffDeriv G))
  have hw_eq : w = AdjoinRoot.mk G (u ^ p) * x + AdjoinRoot.mk G (v ^ p) * y := by
    rw [hw, hx, hy, add_pow_char, mul_pow, mul_pow, map_add, map_mul, map_mul]
  have hΔ : Δ.natDegree = a * N * (N - 1) := hA.disc_natDegree
  have hΔne : Δ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) <| by
    have := hgcd 1 (one_dvd _) (one_dvd _)
    omega
  have hΦne : Φ ≠ 0 := fun h ↦ by
    have := hgcd Δ dvd_rfl (by rw [h]; exact dvd_zero _)
    omega
  have hnx : Algebra.norm K[X] x = Δ ^ p := by rw [hx, map_pow, map_pow, ← hA.disc_eq]
  have hnw : Algebra.norm K[X] w = Φ ^ p := by rw [hw, map_pow, map_pow]
  have hx0 : x ≠ 0 := fun h ↦ pow_ne_zero p hΔne (by rw [← hnx, h, Algebra.norm_zero])
  have hw0 : w ≠ 0 := fun h ↦ pow_ne_zero p hΦne (by rw [← hnw, h, Algebra.norm_zero])
  obtain ⟨_, hassoc_x⟩ := associated_charpoly_lsmulXEnd_norm (K := K) basisG hx0
  obtain ⟨_, hassoc_w⟩ := associated_charpoly_lsmulXEnd_norm (K := K) basisG hw0
  set J := Ideal.span {x, w}
  have hxJ : Ideal.span {x} ≤ J := Ideal.span_mono (by simp)
  have hwJ : Ideal.span {w} ≤ J := Ideal.span_mono (by simp)
  have : Module.Finite K (AdjoinRoot G ⧸ J) :=
    Module.Finite.of_surjective ((Ideal.Quotient.factorₐ K hxJ).toLinearMap)
      (Ideal.Quotient.factor_surjective hxJ)
  have hdvd_x := (charpoly_lsmulXEnd_dvd_of_le (K := K) hxJ).trans (hnx ▸ hassoc_x.dvd)
  have hdvd_w := (charpoly_lsmulXEnd_dvd_of_le (K := K) hwJ).trans (hnw ▸ hassoc_w.dvd)
  set γ := gcd Δ Φ
  have hγne : γ ≠ 0 := fun h ↦ hΔne ((gcd_eq_zero_iff Δ Φ).mp h).1
  obtain ⟨α, β, hαβ⟩ := (isCoprime_div_gcd_div_gcd hΦne).pow (m := p) (n := p)
  have hγΔ := EuclideanDomain.mul_div_cancel' hγne (gcd_dvd_left Δ Φ)
  have hγΦ := EuclideanDomain.mul_div_cancel' hγne (gcd_dvd_right Δ Φ)
  have hγp : γ ^ p = α * Δ ^ p + β * Φ ^ p := by
    rw [← hγΔ, ← hγΦ]
    linear_combination (-(γ ^ p)) * hαβ
  have hdvd_γ : (lsmulXEnd K (AdjoinRoot G ⧸ J)).charpoly ∣ γ ^ p :=
    hγp ▸ dvd_add (dvd_mul_of_dvd_right hdvd_x α) (dvd_mul_of_dvd_right hdvd_w β)
  have hfin_J : Module.finrank K (AdjoinRoot G ⧸ J) ≤ p * γ.natDegree := by
    rw [← LinearMap.charpoly_natDegree (lsmulXEnd K _), ← natDegree_pow]
    exact natDegree_le_of_dvd hdvd_γ (pow_ne_zero _ hγne)
  have hγ : γ.natDegree + 2 * N < Δ.natDegree :=
    hΔ ▸ hgcd γ (gcd_dvd_left Δ Φ) (gcd_dvd_right Δ Φ)
  have hQ : Module.finrank K (AdjoinRoot G ⧸ Ideal.span {x}) = p * Δ.natDegree := by
    rw [finrank_quotient_span_eq_natDegree_norm basisG hx0, hnx, natDegree_pow]
  set L := LinearMap.mulLeft K (Ideal.Quotient.mk (Ideal.span {x}) y)
  let φ : AdjoinRoot G →ₗ[K] (AdjoinRoot G ⧸ Ideal.span {x}) ⧸ LinearMap.range L :=
    (LinearMap.range L).mkQ ∘ₗ (Ideal.Quotient.mkₐ K (Ideal.span {x})).toLinearMap
  have hJ_ker : J.restrictScalars K ≤ LinearMap.ker φ := by
    intro z hz
    obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hz
    have hx_zero : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨Ideal.Quotient.mk _ (s * AdjoinRoot.mk G (v ^ p)), ?_⟩
    simp only [L, LinearMap.mulLeft_apply, hw_eq, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, map_add, map_mul, hx_zero]
    ring
  have hrank_le := LinearMap.finrank_le_finrank_of_surjective
    (f := (J.restrictScalars K).liftQ φ hJ_ker ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv K J).symm.toLinearMap) fun z ↦ by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  have hmul : p * (γ.natDegree + (2 * N + 1)) ≤ p * Δ.natDegree :=
    Nat.mul_le_mul_left p (by omega)
  rw [hQ] at hsum
  rw [mul_add] at hmul
  change p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range L)
  omega

/-! ### Small-Remainder Dimension Argument (`P.M83091`) -/

section SmallRemainderHelpers

variable {K : Type} [Field K]

-- Project 11 · P.M83091 · lines 13–110

-- w302350
private def modCoeffMap (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

-- w949351
private theorem modCoeffMap_apply (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    modCoeffMap G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [modCoeffMap]

-- w711645
private def truncRemPoly (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (modCoeffMap G E i x)

-- w591071
private def truncQuotPoly (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

-- w448782
private theorem eq_mul_div_add_C_mul_truncQuot_add_truncRem {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (hN0 : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * truncQuotPoly G E N x + truncRemPoly G E N x := by
  have hGne1 : G ≠ 1 := by
    rintro rfl
    exact hN0 (by simpa using hN.symm)
  have h : x %ₘ G = C E * truncQuotPoly G E N x + truncRemPoly G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG hGne1), truncQuotPoly,
      truncRemPoly, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [modCoeffMap_apply, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

-- w057971
private theorem coeff_truncRemPoly (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (truncRemPoly G E N x).coeff i = if i < N then modCoeffMap G E i x else 0 := by
  simp [truncRemPoly, coeff_monomial]

-- w263987
private def degreeLTBasisMap (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

-- w908690
private theorem degreeLTBasisMap_apply (N M : ℕ) (v : Fin N → degreeLT K M) :
    degreeLTBasisMap N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [degreeLTBasisMap, LinearMap.sum_apply]

-- w530982
private def toAdjoinQuot (G : K[X][X]) (I : Ideal (AdjoinRoot G)) :
    K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

-- w477886
private theorem toAdjoinQuot_apply (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    toAdjoinQuot G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

-- w086518
private theorem exists_forall_zero_and_map_ne_zero {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    by_contra hφv
    exact hcon ⟨v, fun j => by simpa using congrFun hv j, hφv⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

-- w182887
private theorem natDegree_add_le_of_top_coeffs_zero {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

-- w539003
private theorem card_sigma_sum_fin (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

-- w731278
private theorem linear_constraint_count_lt_rank {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (poleExcess p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : poleExcess p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold poleExcess
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h4N : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end SmallRemainderHelpers

-- Project 11 · P.M83091 · lines 113–245

/-- Existence of a `WittLiftCongruence` solution `(q, qs, qt, R, R')` with shifted remainder
weights `poleExcess p N + 2 * a * N` and `¬ G ∣ R'`. (`w890505`) -/
theorem exists_wittLiftCongruence_small_remainder {K : Type} [Field K] [IsAlgClosed K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    (hA : CharPModelSpec p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs qt R R' : K[X][X], WittLiftCongruence p G b c Δ q qs qt R R' ∧
      RemainderWeightBound p a N ((poleExcess p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R' := by
  have hN0 : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have hΔne : Δ ≠ 0 := by
    rintro rfl
    have h := hA.disc_natDegree
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have hEmonic : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ hΔne)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ hΔne))),
      natDegree_pow, hA.disc_natDegree]
  have hEne1 : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible)
  have hΔ_mk : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.dvd_disc_sub
  have hb_mk : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, hΔ_mk, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 hΔne)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact hN0 (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, hΔ_mk]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, modCoeffMap G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, modCoeffMap_apply, ← degree_eq_natDegree hEmonic.ne_zero]
    exact degree_modByMonic_lt _ hEmonic
  have hlt : ∀ i x, (modCoeffMap G E i x).natDegree < E.natDegree := fun i x => by
    rw [modCoeffMap_apply]
    exact natDegree_modByMonic_lt _ hEmonic hEne1
  set S := degreeLTBasisMap N E.natDegree (K := K)
  have hsurj : LinearMap.range ((toAdjoinQuot G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨modCoeffMap G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨modCoeffMap G E i x, hmem i x⟩) = truncRemPoly G E N x := by
      rw [degreeLTBasisMap_apply, truncRemPoly]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (modCoeffMap G E i x)) N
    have hx := eq_mul_div_add_C_mul_truncQuot_add_truncRem hA.monic hA.natDegree_eq hN0 E x
    rw [LinearMap.comp_apply, h1, toAdjoinQuot_apply, Ideal.Quotient.eq, ← map_sub,
      show truncRemPoly G E N x - x = -(C E * truncQuotPoly G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (coeffDeriv G ^ p)))).comp
    ((toAdjoinQuot G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact mulLeftDimensionBound_holds K p a N G b c Δ hA hp
  set k := poleExcess p N + 2 * a * N
  set ℓ₁ := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((modCoeffMap G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set ℓ₂ := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((modCoeffMap G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * coeffDeriv G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [card_sigma_sum_fin]
    exact linear_constraint_count_lt_rank hA.one_le hA.two_le hp
  obtain ⟨v, hv_zero, hφ⟩ :=
    exists_forall_zero_and_map_ne_zero (Sum.elim ℓ₁ ℓ₂) φ (hcard.trans_le hrank)
  set qs := S v
  have hzero₁ : ∀ i (hi : i < N), ∀ m < k + a * i,
      (modCoeffMap G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => hv_zero (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hzero₂ : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (modCoeffMap G E i (-(b ^ p * coeffDeriv G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => hv_zero (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := eq_mul_div_add_C_mul_truncQuot_add_truncRem hA.monic hA.natDegree_eq hN0 E
    (-(b ^ p * c) * qs)
  have hx2 := eq_mul_div_add_C_mul_truncQuot_add_truncRem hA.monic hA.natDegree_eq hN0 E
    (-(b ^ p * coeffDeriv G ^ p) * qs)
  have hCE_eq : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [hCE_eq] at hx1 hx2
  set qt := -(C (C w) * truncQuotPoly G E N (-(b ^ p * coeffDeriv G ^ p) * qs))
  set R' := truncRemPoly G E N (-(b ^ p * coeffDeriv G ^ p) * qs)
  have hcong2 : G ∣ C (Δ ^ p) * qt - b ^ p * coeffDeriv G ^ p * qs - R' :=
    ⟨(-(b ^ p * coeffDeriv G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have hbound : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (modCoeffMap G E i x).coeff (E.natDegree - 1 - m) = 0) →
      WeightedDegLe a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (truncRemPoly G E N x) := by
    intro x j hc i hi
    rw [coeff_truncRemPoly] at hi ⊢
    split_ifs at hi ⊢ with hiN
    · have h := natDegree_add_le_of_top_coeffs_zero (hlt _ _) (hc i hiN) hi
      rw [hM] at h
      have h' : ((modCoeffMap G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * truncQuotPoly G E N (-(b ^ p * c) * qs)), qs, qt,
    truncRemPoly G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, hcong2⟩,
    ⟨by simpa using hbound _ 0 (by simpa using hzero₁),
      by simpa [R'] using hbound _ (2 * p) hzero₂⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add hcong2 hdvd :
    G ∣ C (Δ ^ p) * qt - b ^ p * coeffDeriv G ^ p * qs)
  have h5 : AdjoinRoot.mk G (coeffDeriv G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G qt := by
    apply mul_left_cancel₀ (pow_ne_zero p hb_mk)
    simp only [map_mul, map_pow, hΔ_mk] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, toAdjoinQuot_apply]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-! ### Nonvanishing Remainder Evaluation (`P.M38861`) -/

section NonvanishingHelpers

variable {K : Type} [Field K]

-- Project 11 · P.M38861 · lines 12–107

-- w617409
private theorem evalBivariate_modByMonic_of_eval_zero {G : K[X][X]} {t0 s0 : K}
    (h0 : evalBivariate G t0 s0 = 0) (u : K[X][X]) :
    evalBivariate (u %ₘ G) t0 s0 = evalBivariate u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [evalBivariate, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

-- w660772.v439107
private theorem wittLiftCongruence_modByMonic {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs qt R R' : K[X][X]} (h : WittLiftCongruence p G b c Δ q qs qt R R') :
    WittLiftCongruence p G b c Δ q qs qt (R %ₘ G) (R' %ₘ G) := by
  constructor
  · convert dvd_sub h.1 (dvd_modByMonic_sub R G) using 1
    ring
  · convert dvd_sub h.2 (dvd_modByMonic_sub R' G) using 1
    ring

-- w883142
private theorem exists_C_mul_add_coeff_mod' (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have key (f : K[X] → K[X]) (hf : f 0 = 0) (i : ℕ) :
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    split_ifs with hi
    · rfl
    · rw [not_not.mp hi, hf]
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, key (· % h) (by simp)⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, key (· / h) (by simp), key (· % h) (by simp)]
  exact (EuclideanDomain.div_add_mod _ _).symm

-- w995181
private theorem weightedDegLe_coeff_mod {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]}
    (hu : u.natDegree < N) (hρ : ∀ i, ρ.coeff i = u.coeff i % h) :
    WeightedDegLe a (h.natDegree + a * N - a - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := fun h0 => hi (by rw [hρ, h0, EuclideanDomain.zero_mod])
  have hiN : (i : ℤ) + 1 ≤ N := by exact_mod_cast (le_natDegree_of_ne_zero hui).trans_lt hu
  have hρdeg : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ h.natDegree := by
    exact_mod_cast natDegree_lt_natDegree hi (hρ i ▸ degree_mod_lt _ hh)
  nlinarith [mul_le_mul_of_nonneg_left hiN (Int.natCast_nonneg a)]

-- w219763
private theorem exists_mul_eq_algebraMap_norm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  classical
  let b := Module.Free.chooseBasis R S
  set χ := (Algebra.leftMulMatrix b x).charpoly
  have hχ : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R S) * aeval x χ.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add χ)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card (Module.Free.ChooseBasisIndex R S)) * e

-- w837325
private theorem exists_dvd_C_sub_mul_of_not_dvd {G H : K[X][X]} (hG : G.Monic)
    (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ S : K[X][X], G ∣ C h - H * S := by
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  have : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  have : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rwa [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
  · obtain ⟨y, hy⟩ := exists_mul_eq_algebraMap_norm (R := K[X]) (AdjoinRoot.mk G H)
    obtain ⟨S, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨S, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

-- w476273.w780761
private theorem weightedDegLe_jacobianBracket {a N : ℕ} {G u : K[X][X]} {n : ℤ}
    (hu : WeightedDegLe a n u) (hG : WeightedDegLe a (a * N) G) :
    WeightedDegLe a (n + a * N - a - 1) (jacobianBracket G u) :=
  (hG.derivative_le.mul hu.coeffDeriv_le).mono (by linarith) |>.sub
    ((hG.coeffDeriv_le.mul hu.derivative_le).mono (by linarith))

-- w090932
private theorem weightedDegLe_modByMonic_of_dvd_C_mul_sub {a N : ℕ} {G Y Z : K[X][X]} {h : K[X]}
    {n : ℤ} (hG : G.Monic) (hN : G.natDegree = N) (hwG : WeightedDegLe a (a * N) G) (hh : h ≠ 0)
    (hd : G ∣ C h * Y - Z) (hZ : WeightedDegLe a n Z) :
    WeightedDegLe a (n - h.natDegree) (Y %ₘ G) := by
  have e : C h * (Y %ₘ G) = Z %ₘ G := by
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (WeightedDegLe.modByMonic_and_divByMonic hG hN hwG hZ).1
  rw [← e] at hw
  exact (WeightedDegLe.C_mul_iff hh).mp (hw.mono (by linarith))

end NonvanishingHelpers

-- Project 11 · P.M38861 · lines 109–166

/-- Existence of a `WittLiftCongruence` solution with `RemainderWeightBound` at `poleExcess p N`
such that `evalBivariate R t0 s0 + evalBivariate R' t0 s0 * t1 ≠ 0` whenever
`evalBivariate G t0 s0 = 0` and `Δ.eval t0 ≠ 0`. (`w706829`) -/
theorem exists_wittLiftCongruence_eval_ne_zero {K : Type} [Field K] [IsAlgClosed K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    (hA : CharPModelSpec p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) {t0 s0 t1 : K}
    (hG0 : evalBivariate G t0 s0 = 0) (hΔ : Δ.eval t0 ≠ 0) :
    ∃ q qs qt R R' : K[X][X], WittLiftCongruence p G b c Δ q qs qt R R' ∧
      RemainderWeightBound p a N (poleExcess p N : ℤ) R R' ∧
      evalBivariate R t0 s0 + evalBivariate R' t0 s0 * t1 ≠ 0 := by
  obtain ⟨q, qs, qt, R, R', hrep, ⟨hR, hR'⟩, hR'_ndvd⟩ :=
    exists_wittLiftCongruence_small_remainder hA hp
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast hA.one_le
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.two_le
  have haN : (1 : ℤ) ≤ a * N - a := by nlinarith
  have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = p := by have := (Fact.out : p.Prime).pos; omega
  have hk : ((poleExcess p N + 2 * a * N : ℕ) : ℤ) =
      poleExcess p N + 2 * a * N := by push_cast; ring
  rw [hk] at hR hR'
  have hxp_deg : WeightedDegLe a ((p - 1 : ℕ) : ℤ) (cXPowPred p : K[X][X]) := by
    have := WeightedDegLe.C_X_pow_mul_X_pow (K := K) (a := a) (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have hR_step := (weightedDegLe_jacobianBracket hR hA.weightedDeg_G).sub
    (((hA.weightedDeg_G.derivative_le.mul hxp_deg).mul hR').mono (by linarith))
  have hR'_step := weightedDegLe_jacobianBracket hR' hA.weightedDeg_G
  have hrep_step := hrep.jacobianBracket hA
  obtain ⟨h, hh, S, hHs⟩ := exists_dvd_C_sub_mul_of_not_dvd hA.monic hA.irreducible
    (jacobianBracket_nonvanishing hA hp hR'_ndvd)
  have hGne1 : G ≠ 1 := fun e => by
    have h1 := hA.natDegree_eq
    rw [e, natDegree_one] at h1
    have := hA.two_le
    omega
  have hmod_deg (u : K[X][X]) : (u %ₘ G).natDegree < N :=
    hA.natDegree_eq ▸ natDegree_modByMonic_lt u hA.monic hGne1
  obtain ⟨m1, ρ1, hA1, hρ1⟩ :=
    exists_C_mul_add_coeff_mod' h ((C (Δ ^ p) * S * R') %ₘ G)
  obtain ⟨m2, ρ2, hA2, hρ2⟩ :=
    exists_C_mul_add_coeff_mod' h ((-(C (Δ ^ p) * S * jacobianBracket G R')) %ₘ G)
  have hwρ1 := weightedDegLe_coeff_mod (a := a) hh (hmod_deg _) hρ1
  have hwρ2 := weightedDegLe_coeff_mod (a := a) hh (hmod_deg _) hρ2
  have d1 : G ∣ C h * m1 + ρ1 - C (Δ ^ p) * S * R' := hA1 ▸ dvd_modByMonic_sub _ _
  have d2 : G ∣ C h * m2 + ρ2 + C (Δ ^ p) * S * jacobianBracket G R' := by
    simpa only [hA2, sub_neg_eq_add] using dvd_modByMonic_sub
      (-(C (Δ ^ p) * S * jacobianBracket G R')) G
  have hcong_comb :=
    wittLiftCongruence_modByMonic
      ((wittLiftCongruence_one.add (hrep_step.mul_left (-m1))).add (hrep.mul_left (-m2)))
  set R_step := jacobianBracket G R - derivative G * cXPowPred p * R'
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * R_step + -m2 * R) - (ρ1 * R_step + ρ2 * R) := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs (C (Δ ^ p)))
      (dvd_mul_of_dvd_right d1 R_step)) (dvd_mul_of_dvd_right d2 R) using 1
    ring
  have dY : G ∣ C h * (0 + -m1 * jacobianBracket G R' + -m2 * R') -
      (ρ1 * jacobianBracket G R' + ρ2 * R') := by
    convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 (jacobianBracket G R')))
      (dvd_mul_of_dvd_right d2 R') using 1
    ring
  have hR_comb := weightedDegLe_modByMonic_of_dvd_C_mul_sub hA.monic hA.natDegree_eq
    hA.weightedDeg_G hh dX ((hwρ1.mul hR_step).add ((hwρ2.mul hR).mono (by linarith)))
  have hR'_comb := weightedDegLe_modByMonic_of_dvd_C_mul_sub hA.monic hA.natDegree_eq
    hA.weightedDeg_G hh dY ((hwρ1.mul hR'_step).add ((hwρ2.mul hR').mono (by linarith)))
  by_cases hv : evalBivariate R t0 s0 + evalBivariate R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, qt, R, R', hrep, ⟨hR.mono (by linarith), hR'.mono (by linarith)⟩, hv⟩
  by_cases hv_step : evalBivariate R_step t0 s0 + evalBivariate (jacobianBracket G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, hrep_step, ⟨hR_step.mono (by linarith), hR'_step.mono (by linarith)⟩,
      hv_step⟩
  refine ⟨_, _, _, _, _, hcong_comb, ⟨hR_comb.mono (by linarith), hR'_comb.mono (by linarith)⟩, ?_⟩
  rw [evalBivariate_modByMonic_of_eval_zero hG0, evalBivariate_modByMonic_of_eval_zero hG0]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [evalBivariate, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_zero] at hz hv hv_step
  linear_combination hz + ((m1.eval (C s0)).eval t0) * hv_step + ((m2.eval (C s0)).eval t0) * hv

end MordellPlaneCurvesReading.Arith
