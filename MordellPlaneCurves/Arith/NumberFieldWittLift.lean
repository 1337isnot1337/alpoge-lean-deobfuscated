import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung
import MordellPlaneCurves.Arith.NumberFieldIntegralBasis
import RationalAbc.Auxiliary.Basic
import RationalAbc.Auxiliary.Calculus
import RationalAbc.Auxiliary.Vanishing
import RationalAbc.Certificates.Construction
import RationalAbc.Certificates.Derivative
import RationalAbc.Certificates.Lift
import RationalAbc.Membership.FactorMembership
import RationalAbc.WeightedPoint.Vanishing
import RationalAbc.Weights.Coordinates
import RationalAbc.Weights.DegreeBound
import RationalAbc.Weights.Filtration
import RationalAbc.Weights.Frame

/-!
# Witt Vector Lifting, Coordinate Transformations, and Null-Filtration Transfer

Reading edition of project 11:
- `P.M52148` (lines 1–24): unit criterion for integer casts and characteristic zero of
  `WittVector p K` (`isUnit_intCast_wittVector`, `charZero_wittVector`).
- `P.M91338` (lines 1–103): Verschiebung/Frobenius carry and truncation identities, plus
  higher-level evaluation of univariate polynomials over `WittVector p S` (`eval_wittPoly_coeff_succ`).
- `P.M27402` (lines 1–61): Hensel lifting and full splitting of separable monic polynomials
  over `WittVector p Ω` (`hensel_lift_wittVector`, `splits_separable_wittVector`).
- `P.M20639` (lines 1–151): `d` ring homomorphisms from `𝓞 F` into Witt vectors whose product
  equals `Algebra.norm ℤ` (`exists_wittEmbeddings_prod_eq_norm`).
- `P.M88237` (lines 1–118): Witt-linear coordinate-change algebra endomorphism `wittLinearMap` on
  `WittCoordinatePolynomial`, exact-weight preservation, evaluation commutation, and `liftForm`
  image (`wittLinearMap_monomial_mem_exactWeight`, `evalWitt_comp_wittLinearMap`,
  `wittLinearMap_liftForm_X`).
- `P.M82162` (lines 1–104): monotonicity and pushforward of `nullFiltration` and `relationSpace`
  (`map_nullFiltration_le`, `weightAtMost_inf_le_shift`, `map_relationSpace_le`).
- `P.M97101` (lines 1–128): coefficientwise relation comparison under `wittLinearMap` and product
  factorization of the norm polynomial (`wittLinearMap_eval_relation_coeff`,
  `prod_wittEmbeddings_basis_eq_normPoly`).
- `P.M51803` (lines 1–140): transfer from integer `IntWittNullVanishing` at cutoff
  `nfBridgeCutoff k` to algebraic-integer `NfWittNullVanishing` at cutoff `k`
  (`nfWittNullVanishing_of_intWittNullVanishing`).
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open NumberField
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

/-! ### Witt Vector Characteristic-Zero and Unit Helpers (`P.M52148`) -/

section WittUnitAndCharZero

-- Project 11 · P.M52148 · lines 9–23
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

/-- An integer `n : ℤ` not divisible by `p` is a unit in `WittVector p K`. (`w473124`) -/
theorem isUnit_intCast_wittVector (n : ℤ) (h : ¬ (p : ℤ) ∣ n) : IsUnit (n : WittVector p K) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_intCast]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff K p n).1 h0)

/-- `WittVector p K` has characteristic zero when `K` is a field of characteristic `p`.
(`v398430`) -/
theorem charZero_wittVector : CharZero (WittVector p K) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Fact.out : p.Prime).ne_one
  have hmUnit : IsUnit (m : WittVector p K) :=
    mod_cast isUnit_intCast_wittVector p K m (mod_cast hm)
  push_cast at hn
  rw [hmUnit.mul_left_eq_zero] at hn
  exact WittVector.p_nonzero p K (pow_eq_zero_iff'.1 hn).1

end WittUnitAndCharZero

/-! ### Witt Vector Verschiebung, Truncation, and Polynomial Evaluation (`P.M91338`) -/

section WittPolyCalculus

open Polynomial

-- Project 11 · P.M91338 · lines 13–101
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

/-- Coefficients below `j` of `WittVector.verschiebung^[j] z` vanish. (`w892657`) -/
theorem iterate_verschiebung_coeff_lt (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

/-- The `j`-th coefficient of `WittVector.verschiebung^[j] z` equals `z.coeff 0`. (`w540952`) -/
theorem iterate_verschiebung_coeff_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

/-- Multiplication distributes across iterated Verschiebung via iterated Frobenius. (`w721464`) -/
theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

/-- Zeroth coefficient of `WittVector.frobenius^[j] y` in characteristic `p`. (`w998058`) -/
theorem iterate_frobenius_coeff_zero [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

/-- Truncation of `a` keeping only coordinates `< j`. (`w130215`) -/
def wittTruncBelow (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

/-- Tail of `a` keeping only coordinates `≥ j`. (`w089507`) -/
def wittTruncAbove (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

/-- Disjoint splitting `wittTruncBelow a j + wittTruncAbove a j = a`. (`w652039`) -/
theorem wittTruncBelow_add_wittTruncAbove (a : WittVector p S) (j : ℕ) :
    wittTruncBelow a j + wittTruncAbove a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [wittTruncBelow, wittTruncAbove, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [wittTruncBelow, wittTruncAbove, WittVector.coeff_mk]; split_ifs <;> simp

/-- `wittTruncAbove a j` is in the image of `WittVector.verschiebung^[j]`. (`w049379`) -/
theorem wittTruncAbove_eq_iterate_verschiebung (a : WittVector p S) (j : ℕ) :
    wittTruncAbove a j = (⇑WittVector.verschiebung)^[j] ((wittTruncAbove a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [wittTruncAbove, WittVector.coeff_mk, hi]

/-- The `j`-th coefficient of `y + V^[j] e` equals `y.coeff j + e.coeff 0`. (`w149545`) -/
theorem add_iterate_verschiebung_coeff (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      wittTruncBelow y j + (⇑WittVector.verschiebung)^[j] ((wittTruncAbove y j).shift j + e) := by
    rw [iterate_map_add, ← wittTruncAbove_eq_iterate_verschiebung, ← add_assoc,
      wittTruncBelow_add_wittTruncAbove]
  rw [hsum, WittVector.coeff_add_of_disjoint, iterate_verschiebung_coeff_self,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [wittTruncBelow, wittTruncAbove, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (iterate_verschiebung_coeff_lt _ hi)
    · exact Or.inl (by simp [wittTruncBelow, WittVector.coeff_mk, hi])

/-- Zeroth coefficient of evaluating `g : (WittVector p S)[X]` at `x`. (`w778340`) -/
theorem eval_wittPoly_coeff_zero (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

/-- Congruence of `(f.eval a).coeff 0` when `a.coeff 0 = b.coeff 0`. (`w814017`) -/
theorem eval_wittPoly_coeff_zero_congr (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [eval_wittPoly_coeff_zero, eval_wittPoly_coeff_zero, h]

/-- Linearization formula for `(g.eval θ).coeff j` when `0 < j` in characteristic `p`.
(`w233931`) -/
theorem eval_wittPoly_coeff_succ [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (wittTruncBelow θ j)).coeff j +
        ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (wittTruncBelow θ j) (wittTruncAbove θ j)
  have key : g.eval θ = g.eval (wittTruncBelow θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (wittTruncBelow θ j) +
          k * wittTruncAbove θ j) *
        (wittTruncAbove θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← wittTruncAbove_eq_iterate_verschiebung]
    conv_lhs => rw [← wittTruncBelow_add_wittTruncAbove θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (wittTruncBelow θ j) + k * wittTruncAbove θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (wittTruncAbove θ j).coeff 0 = 0 := by simp [wittTruncAbove, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact eval_wittPoly_coeff_zero_congr _ (by simp [wittTruncBelow, WittVector.coeff_mk, hj])
  rw [key, add_iterate_verschiebung_coeff, WittVector.mul_coeff_zero, iterate_frobenius_coeff_zero,
    hw, WittVector.shift_coeff]
  simp [wittTruncAbove, WittVector.coeff_mk]

end WittPolyCalculus

/-! ### Hensel Lifting and Splitting over `WittVector p Ω` (`P.M27402`) -/

section HenselSplitting

open Polynomial

-- Project 11 · P.M27402 · lines 13–59
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

/-- Hensel lift of a simple root `a : Ω` of `g.map constantCoeff`, for monic `g` over perfect `Ω`,
to a root `θ` of `g` in `WittVector p Ω` with `θ.coeff 0 = a`. (`w223989`) -/
theorem hensel_lift_wittVector [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω) (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have hmem := WittVector.mem_span_p_iff_coeff_zero_eq_zero (p := p) (k := Ω)
  obtain ⟨θ, hθ, hdiff⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a)
    (by rw [hmem, eval_wittPoly_coeff_zero, WittVector.teichmuller_coeff_zero, ha])
    (by
      refine (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_).map _
      rwa [eval_wittPoly_coeff_zero, WittVector.teichmuller_coeff_zero, ← derivative_map])
  refine ⟨θ, hθ, ?_⟩
  have h : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (hmem _).1 hdiff
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (WittVector.teichmuller_coeff_zero p a)

/-- Splitting of a monic polynomial `W : (WittVector p Ω)[X]` whose mod-`p` reduction is
separable over an algebraically closed field `Ω` of characteristic `p`. (`w205556`) -/
theorem splits_separable_wittVector [CharP Ω p] [IsAlgClosed Ω] (W : (WittVector p Ω)[X])
    (hW : W.Monic) (hs : (W.map WittVector.constantCoeff).Separable) :
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧
      Function.Injective fun i => (Θ i).coeff 0 := by
  classical
  set w := W.map WittVector.constantCoeff
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree,
      hW.natDegree_map]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have hroots (i : Fin W.natDegree) :
      ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    have ha : w.eval (e i : Ω) = 0 :=
      (mem_roots (hW.map _).ne_zero).1 (Multiset.mem_toFinset.1 (e i).2)
    refine hensel_lift_wittVector W hW _ ha ?_
    simpa only [coe_aeval_eq_eval] using
      hs.aeval_derivative_ne_zero (x := (e i : Ω)) (by rwa [coe_aeval_eq_eval])
  choose Θ hΘ hΘ0 using hroots
  have hinj : Function.Injective fun i ↦ (Θ i).coeff 0 := fun i j hij ↦
    e.injective (Subtype.ext (by simpa only [hΘ0] using hij))
  refine ⟨Θ, ?_, hinj⟩
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Finset.univ.nodup.map (hinj.of_comp (f := (·.coeff 0))))).2
      fun t ht ↦ by
        obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
        exact (mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using card_roots' W)
  have hcardRoots : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW hcardRoots, ← heq]
  rw [Multiset.map_map]
  rfl

end HenselSplitting

/-! ### Lifting `𝓞 F` Embeddings into `WittVector p (PrimeFieldClosure p)` (`P.M20639`) -/

section WittEmbeddingsLift

open Polynomial

-- Project 11 · P.M20639 · lines 16–150
variable {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
  {co : 𝓞 F →+ (Fin d → ℤ)}

private def coordLiftPoly (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

private theorem aeval_coordLiftPoly (hT : IntegralBasisModel F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (coordLiftPoly co x) = Δ * x := by
  simp [coordLiftPoly, hT.mul_discr_eq, zsmul_eq_mul]

private theorem aeval_eq_zero_of_root (hT : IntegralBasisModel F d θ f Δ co)
    {R : Type*} [CommRing R] {β : R} (hβ : aeval β f = 0) {g : ℤ[X]} (hg : aeval θ g = 0) :
    aeval β g = 0 := by
  have hf : f ≠ 1 := fun h ↦ by
    have := hT.natDegree_eq
    have : 0 < d := hT.finrank_eq ▸ Module.finrank_pos
    simp_all
  have hlt : (g %ₘ f).natDegree < d := hT.natDegree_eq ▸ natDegree_modByMonic_lt g hT.monic hf
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.aeval_eq_zero, hg, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.linearIndependent _ hsum.symm
  have hr : g %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · simp [coeff_eq_zero_of_natDegree_lt (hlt.trans_le (not_lt.1 hn))]
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr, map_zero]

private def wittRingHomOfRoot (hT : IntegralBasisModel F d θ f Δ co) {R : Type*} [CommRing R]
    {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) : 𝓞 F →+* R where
  toFun x := u * aeval β (coordLiftPoly co x)
  map_one' := by
    have h := aeval_eq_zero_of_root hT hβ (g := coordLiftPoly co 1 - C Δ)
      (by simp [aeval_coordLiftPoly hT])
    rw [map_sub, sub_eq_zero] at h
    simpa [h] using hu
  map_mul' x y := by
    have h := aeval_eq_zero_of_root hT hβ
      (g := C Δ * coordLiftPoly co (x * y) - coordLiftPoly co x * coordLiftPoly co y)
      (by simp [aeval_coordLiftPoly hT]; ring)
    simp only [map_sub, map_mul, eq_intCast, map_intCast, sub_eq_zero] at h
    linear_combination (u * u) * h - u * aeval β (coordLiftPoly co (x * y)) * hu
  map_zero' := by simp [coordLiftPoly]
  map_add' x y := by simp [coordLiftPoly, Finset.sum_add_distrib, add_mul, mul_add]

private theorem discr_mul_wittRingHomOfRoot (hT : IntegralBasisModel F d θ f Δ co)
    {R : Type*} [CommRing R] {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) (x : 𝓞 F) :
    Δ * wittRingHomOfRoot hT hβ hu x = aeval β (coordLiftPoly co x) := by
  rw [wittRingHomOfRoot, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← mul_assoc,
    mul_comm (Δ : R), hu, one_mul]

private theorem algHom_eq_of_gen_eq (hT : IntegralBasisModel F d θ f Δ co) {L : Type}
    [Field L] [Algebra ℚ L] {τ τ' : F →ₐ[ℚ] L} (h : τ θ = τ' θ) : τ = τ' := by
  have hli : LinearIndependent ℤ fun a : Fin d ↦ (θ : F) ^ (a : ℕ) := by
    simpa [Function.comp_def] using hT.linearIndependent.map'
      ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (𝓞 F) F))
  have hQ := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hli
  have : Nonempty (Fin d) := ⟨⟨0, hT.finrank_eq ▸ Module.finrank_pos⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hT.finrank_eq])
  exact AlgHom.toLinearMap_injective (B.ext fun a ↦ by simp [B, h])

private theorem prod_embeddings_eq_algebraNorm (hT : IntegralBasisModel F d θ f Δ co)
    {R L : Type} [CommRing R] [Field L] [CharZero L] [IsAlgClosed L] (ι : R →+* L)
    (hι : Function.Injective ι) {α : Fin d → R} (hα : f.map (algebraMap ℤ R) = ∏ i, (X - C (α i)))
    {σ : Fin d → (𝓞 F →+* R)} (hσ : ∀ i x, Δ * σ i x = aeval (α i) (coordLiftPoly co x))
    (x : 𝓞 F) : ∏ i, σ i x = Algebra.norm ℤ x := by
  have hf : f.map (algebraMap ℤ L) = ∏ i, (X - C (ι (α i))) := by
    rw [← RingHom.ext_int (ι.comp (algebraMap ℤ R)) (algebraMap ℤ L), ← Polynomial.map_map, hα]
    simp [Polynomial.map_prod]
  have hroot (τ : F →ₐ[ℚ] L) : ∃ i, τ θ = ι (α i) := by
    have h := aeval_algHom_apply (τ.toRingHom.comp (algebraMap (𝓞 F) F)).toIntAlgHom θ f
    rw [hT.aeval_eq_zero, map_zero, aeval_def, ← eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, by simpa [sub_eq_zero] using hi⟩
  choose Φ hΦ using hroot
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨fun τ τ' h ↦ ?_, ?_⟩
    · exact algHom_eq_of_gen_eq hT (by rw [hΦ, hΦ, h])
    · rw [AlgHom.card, hT.finrank_eq, Fintype.card_fin]
  have hΔ : (Δ : L) ≠ 0 := Int.cast_ne_zero.2 hT.ne_zero
  have hτ (τ : F →ₐ[ℚ] L) : τ x = ι (σ (Φ τ) x) := by
    apply mul_left_cancel₀ hΔ
    calc (Δ : L) * τ x = (τ.toRingHom.comp (algebraMap (𝓞 F) F)) (Δ * x) := by simp
      _ = aeval (τ θ) (coordLiftPoly co x) := by
        rw [← aeval_coordLiftPoly hT]
        exact (aeval_algHom_apply (RingHom.toIntAlgHom _) θ _).symm
      _ = ι (Δ * σ (Φ τ) x) := by
        rw [hΦ, hσ]
        exact aeval_algHom_apply ι.toIntAlgHom _ _
      _ = Δ * ι (σ (Φ τ) x) := by simp
  apply hι
  rw [map_prod, map_intCast, ← Fintype.prod_bijective Φ hbij _ _ hτ]
  exact_mod_cast (Algebra.norm_eq_prod_embeddings ℚ L (x : F)).symm.trans
    (by rw [← Algebra.coe_norm_int x]; simp)

/-- For any prime `p` not dividing `Δ`, there exist `d` ring homomorphisms
`σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))` whose product on every `x : 𝓞 F`
equals `Algebra.norm ℤ x`. (`w299814`) -/
theorem exists_wittEmbeddings_prod_eq_norm {F : Type} [Field F] [NumberField F] {d : ℕ}
    {θ : 𝓞 F} {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : IntegralBasisModel F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ) :
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeFieldClosure p)) := by
  obtain ⟨A, B, hAB⟩ := hT.bezout
  have hΔ : (Δ : PrimeFieldClosure p) ≠ 0 := fun h ↦
    hp ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p Δ).1 h)
  have hsep : ((f.map (algebraMap ℤ (WittVector p (PrimeFieldClosure p)))).map
      WittVector.constantCoeff).Separable := by
    have h := congrArg (map (algebraMap ℤ (PrimeFieldClosure p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, eq_intCast,
      Polynomial.map_intCast] at h
    rw [Polynomial.map_map, RingHom.ext_int (WittVector.constantCoeff.comp _)
      (algebraMap ℤ (PrimeFieldClosure p))]
    refine ⟨C (Δ : PrimeFieldClosure p)⁻¹ * A.map (algebraMap ℤ _),
      C (Δ : PrimeFieldClosure p)⁻¹ * B.map (algebraMap ℤ _), ?_⟩
    linear_combination C (Δ : PrimeFieldClosure p)⁻¹ * h +
      (by rw [← C_eq_intCast, ← C_mul, inv_mul_cancel₀ hΔ, C_1] :
        C (Δ : PrimeFieldClosure p)⁻¹ * (Δ : (PrimeFieldClosure p)[X]) = 1)
  have hfDeg : (f.map (algebraMap ℤ (WittVector p (PrimeFieldClosure p)))).natDegree = d := by
    rw [hT.monic.natDegree_map, hT.natDegree_eq]
  obtain ⟨Θ, hΘ, -⟩ := splits_separable_wittVector _ (hT.monic.map _) hsep
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (PrimeFieldClosure p),
      f.map (algebraMap ℤ _) = ∏ i, (X - C (α i)) :=
    ⟨fun i ↦ Θ (i.cast hfDeg.symm),
      hΘ.trans (Fintype.prod_equiv (finCongr hfDeg) _ _ fun _ ↦ rfl)⟩
  have hroot (i : Fin d) : aeval (α i) f = 0 := by
    rw [aeval_def, ← eval_map, hα, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hu := isUnit_intCast_wittVector p (PrimeFieldClosure p) Δ hp
  have := charZero_wittVector p (PrimeFieldClosure p)
  let K := FractionRing (WittVector p (PrimeFieldClosure p))
  let ι : WittVector p (PrimeFieldClosure p) →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp (algebraMap _ K)
  have hι : Function.Injective ι :=
    (algebraMap K (AlgebraicClosure K)).injective.comp (IsFractionRing.injective _ K)
  have : CharZero (AlgebraicClosure K) := (RingHom.charZero_iff hι).1 inferInstance
  exact ⟨fun i ↦ wittRingHomOfRoot hT (hroot i) hu.val_inv_mul,
    prod_embeddings_eq_algebraNorm hT ι hι hα fun i ↦
      discr_mul_wittRingHomOfRoot hT (hroot i) _⟩

end WittEmbeddingsLift

/-! ### Witt Coordinate Linear Map and Exact-Weight Preservation (`P.M88237`) -/

section WittLinearCoordinateMap

open MvPolynomial

-- Project 11 · P.M88237 · lines 13–117
/-- Algebra endomorphism of `WittCoordinatePolynomial K (fun _ : ι × Fin d => n)` sending each
coordinate `(l, q)` via the Witt matrix `c : Fin d → Fin d → WittVector p K`. (`w921185`) -/
def wittLinearMap (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    WittCoordinatePolynomial K (fun _ : ι × Fin d => n) →ₐ[K]
      WittCoordinatePolynomial K (fun _ : ι × Fin d => n) :=
  evalWitt K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* WittCoordinatePolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) *
      wittVariables p (fun _ : ι × Fin d => n) K (q.1, a))

section FiltrationHelpers

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def exactWeightFiltration (ω : σ → ℝ) (s : ℝ) :
    Filtration (WittCoordinatePolynomial K dep) where
  F γ := (exactWeight p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using exactWeight_pow (zero_mem (exactWeight p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using exactWeight_mul ha hb

variable {p}

omit [Fact p.Prime] in
private theorem X_mem_exactWeight (ω : σ → ℝ) (v : WittCoordIdx dep) :
    (X v : WittCoordinatePolynomial K dep) ∈
      exactWeight p dep K ω (ω v.1.1 * coordWeight p v) := by
  simp [mem_exactWeight_iff, support_X, indexWeight, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem C_mem_exactWeight_zero (ω : σ → ℝ) (x : K) :
    (C x : WittCoordinatePolynomial K dep) ∈ exactWeight p dep K ω 0 := by
  rw [mem_exactWeight_iff]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, map_zero]

private theorem mem_exactWeightFiltration_iff {ω : σ → ℝ} {s : ℝ} {γ : ℤ}
    {x : WittCoordinatePolynomial K dep} :
    x ∈ (exactWeightFiltration p ω s).F γ ↔ x ∈ exactWeight p dep K ω (s * γ) := Iff.rfl

end FiltrationHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem wittLinearMap_X_mem_exactWeight (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : WittCoordIdx fun _ : ι × Fin d => n) :
    wittLinearMap p K ι d n c (X v) ∈
      exactWeight p (fun _ : ι × Fin d => n) K (fun q => ω q.1)
        (ω v.1.1.1 * coordWeight p v) := by
  let Φ := exactWeightFiltration p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have hwt (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) :
      DegreeBound Φ 1 v.1.2 (wittVariables p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [mem_exactWeightFiltration_iff, hwt]
    simp only [wittVariables, WittVector.coeff_mk]
    split_ifs with h
    · exact X_mem_exactWeight (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (WittCoordinatePolynomial K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [mem_exactWeightFiltration_iff, Int.cast_zero, mul_zero, algebraMap_eq]
    exact C_mem_exactWeight_zero _ x
  have hdeg := DegreeBound.applyFrame hC (Matrix.of c) huni v.1.1.2 v.1.2 le_rfl
  rw [mem_exactWeightFiltration_iff, hwt] at hdeg
  rw [wittLinearMap, evalWitt_X]
  simpa [applyFrame, Matrix.mulVec, dotProduct, mapCoefficients, algebraMap_eq,
    coordWeight] using hdeg

/-- `wittLinearMap` preserves `exactWeight` for weights `fun q => ω q.1` on every monomial `monomial a 1`. (`w363799`) -/
theorem wittLinearMap_monomial_mem_exactWeight (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (a : WittMultiIndex (fun _ : ι × Fin d => n)) :
    wittLinearMap p K ι d n c (monomial a 1) ∈
      exactWeight p (fun _ : ι × Fin d => n) K (fun q => ω q.1)
        (indexWeight p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero =>
    simpa [indexWeight] using C_mem_exactWeight_zero (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow,
      indexWeight_add]
    convert exactWeight_mul (exactWeight_pow (wittLinearMap_X_mem_exactWeight c ω v) k) ih using 2
    simp [indexWeight, Finsupp.weight_single]

/-- Composition of `evalWitt` with `wittLinearMap` transforms the Witt family by `c`. (`w649550`) -/
theorem evalWitt_comp_wittLinearMap (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : WittFamily p (ι × Fin d) S) :
    (evalWitt K (fun _ : ι × Fin d => n) z).comp (wittLinearMap p K ι d n c) =
      evalWitt K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [wittLinearMap]
  have hcomp (Q : WittCoordinatePolynomial K (fun _ : ι × Fin d => n)) :=
    map_evalWitt (evalWitt K (fun _ : ι × Fin d => n) z)
      (fun q => ∑ a : Fin d,
        WittVector.map (C : K →+* WittCoordinatePolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) *
          wittVariables p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext hcomp).trans (evalWitt_congr fun q => ?_)
  simp only [mapFamily, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_ ?_
  · congr 1
    ext i
    simp [WittVector.map_coeff]
  · exact truncate_eval_variables (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)

/-- Action of `wittLinearMap` on the lifted coordinate variable `liftForm p _ K (X q)`.
(`w591712`) -/
theorem wittLinearMap_liftForm_X (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    wittLinearMap p K ι d n c (liftForm p (fun _ : ι × Fin d => n) K (X q)) =
      liftForm p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have hcoeff0 : wittLinearMap p K ι d n c
      ((wittVariables p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) *
        (wittVariables p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wittVariables]
    · rw [Coord.coeff_lt_depth hn, wittLinearMap, evalWitt_X]
      dsimp only [Coord.index]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [liftForm, aeval_X, map_pow, hcoeff0, sum_pow_char_pow, map_sum, map_mul, mul_pow,
    aeval_C, algebraMap_eq]

end WittLinearCoordinateMap

/-! ### Null-Filtration Pushforward and Relation Space Transfer (`P.M82162`) -/

section NullFiltrationPushforward

open MvPolynomial

-- Project 11 · P.M82162 · lines 11–103
private theorem indexWeight_add_const (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ)
    (a : WittMultiIndex dep) :
    indexWeight p (fun l => τ l + δ) a = indexWeight p τ a + δ * indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem evalWitt_congr_lt {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (n : ℕ) {z z' : WittFamily p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    evalWitt K (fun _ : ι => n) z = evalWitt K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [evalWitt] using h v.1.1 v.1.2 v.2

private theorem comp_evalWitt {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S') (z : WittFamily p ι S) :
    ψ.comp (evalWitt K (fun _ : ι => n) z) =
      evalWitt K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [evalWitt]

private theorem map_wittLinearMap_mem_degRange (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : WittCoordinatePolynomial K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weightAtLeast p (fun _ : κ × Fin d => n) K 1 1 ⊓
        weightAtMost p (fun _ : κ × Fin d => n) K 1 k) :
    wittLinearMap p K κ d n e P ∈
      weightAtLeast p (fun _ : κ × Fin d => n) K 1 1 ⊓
        weightAtMost p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := wittLinearMap_monomial_mem_exactWeight p K κ d n e (fun _ => 1) a
  rw [exactWeight, mem_restrictSupport_iff] at hd
  have hwt : ∀ b ∈ (wittLinearMap p K κ d n e (monomial a 1)).support,
      indexWeight p (1 : κ × Fin d → ℝ) b = indexWeight p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ indexWeight p 1 b
    exact (hwt b hb).ge.trans' (h1 ha)
  · change indexWeight p 1 b ≤ k
    exact (hwt b hb).le.trans (h2 ha)

/-- Pushforward of `nullFiltration` under an algebra endomorphism `ψ` preserving total-weight
bounds, shifted-weight bounds, `relationSpace`, and factor spans. (`w076173`) -/
theorem map_nullFiltration_le (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ}
    {ψ : WittCoordinatePolynomial K (fun _ : ν => n) →ₐ[K]
        WittCoordinatePolynomial K (fun _ : ν => n)}
    {r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ν => n)}
    {r' : WittFamily p κ' (WittCoordinatePolynomial K fun _ : ν => n)}
    {τ τ' : ν → ℝ} {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → WittCoordinatePolynomial K fun _ : ν => n}
    (hD : (weightAtMost p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
        weightAtMost p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (weightAtMost p (fun _ : ν => n) K 1 k ⊓
        weightAtMost p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
        weightAtMost p (fun _ : ν => n) K 1 k' ⊓
          weightAtMost p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (relationSpace p K n k r).map ψ.toLinearMap ≤ relationSpace p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (nullFiltration p K n k r τ γ U s).map ψ.toLinearMap ≤
      nullFiltration p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (nullFiltration p K n k r τ γ U j).map ψ.toLinearMap ≤
        nullFiltration p K n k' r' τ' γ' U' j from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [nullFiltration]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [nullFiltration, nullFiltration, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have hspan : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup hspan h0) ih) hD

/-- Shifting weights `τ ↦ τ + δ` with `0 ≤ δ` increases the `weightAtMost` bound from `γ` to `γ + δ * k` on
elements of total weight `≤ k`. (`w061900`) -/
theorem weightAtMost_inf_le_shift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type)
    (n k : ℕ) (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    weightAtMost p (fun _ : ν => n) K 1 k ⊓ weightAtMost p (fun _ : ν => n) K τ γ ≤
      weightAtMost p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [mem_weightAtMost_iff] at h1 h2 ⊢
  intro a ha
  rw [indexWeight_add_const]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

/-- Pushforward of `relationSpace` under an algebra endomorphism `ψ` when the transformed
relations match linear combinations of `r'` in Witt coordinates `j < n`. (`w553779`) -/
theorem map_relationSpace_le (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ)
    (ψ : WittCoordinatePolynomial K (fun _ : ν => n) →ₐ[K]
        WittCoordinatePolynomial K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K)
    (r r' : WittFamily p (κ × Fin d) (WittCoordinatePolynomial K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* WittCoordinatePolynomial K (fun _ : ν => n)) (e q b) *
        r' (i, b)).coeff j) :
    (relationSpace p K n k r).map ψ.toLinearMap ≤ relationSpace p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittLinearMap p K κ d n e P, map_wittLinearMap_mem_degRange p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, evalWitt_comp_wittLinearMap, ← AlgHom.comp_apply, comp_evalWitt]
  refine DFunLike.congr_fun (evalWitt_congr_lt n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end NullFiltrationPushforward

/-! ### Coordinate-Transformed Relation Comparison and Norm Polynomial Product (`P.M97101`) -/

section WittRelationAndNormPoly

open MvPolynomial

-- Project 11 · P.M97101 · lines 14–127
variable {p : ℕ} [Fact p.Prime]

private theorem pow_mul_eval₂_homogenizeMvPoly {A S σ : Type} [CommRing A] [CommRing S]
    (g : A →+* S) (Δ : A) (u : S) (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ A)
    (hP : P.totalDegree ≤ e) (Y : σ → S) :
    u ^ e * eval₂ g Y (homogenizeMvPoly Δ e P) = eval₂ g (fun l => u * Y l) P := by
  conv_rhs => rw [P.as_sum]
  rw [homogenizeMvPoly, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hm).trans hP)
  have hur : u ^ r * g Δ ^ r = 1 := by rw [← mul_pow, hu, one_pow]
  have hum : (m.prod fun _ t => u ^ t) = u ^ m.sum fun _ t => t := Finset.prod_pow_eq_pow_sum _ _ _
  simp only [eval₂_monomial, map_mul, map_pow, mul_pow, Finsupp.prod_mul, hum, hr,
    Nat.add_sub_cancel_left, pow_add]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * hur

private theorem eval₂_coordLift_eq_sum_rel {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ}
    (θ : A) (Δ : ℤ) (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A) (g : A →+* S)
    (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenizeMvPoly (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  rw [← pow_mul_eval₂_homogenizeMvPoly g (Δ : A) u (by rwa [map_intCast]) (k + 1) P
    (hP.trans k.le_succ)]
  have h := congrArg (eval₂Hom g U) hrel
  simp only [map_sum, map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def, hom_eval₂,
    MvPolynomial.algebraMap_eq, eval₂Hom_comp_C, eval₂Hom_X'] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  exact Subsingleton.elim _ _

private theorem wittMap_algEndo_comp_C {K σ : Type} [CommRing K]
    (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map C :=
  RingHom.ext fun x => WittVector.ext fun m => by simp

private theorem truncate_map_eval₂_congr {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ)
    (g : A →+* WittVector p R) (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g)
    (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l))
    (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂, hφ, hom_eval₂, hom_eval₂]
  exact congrArg (eval₂ _ · P) (funext hxy)

private theorem truncate_wittLinearMap_variables (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (wittLinearMap p K ι d n c).toRingHom
        (wittVariables p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d,
        WittVector.map (C : K →+* WittCoordinatePolynomial K (fun _ : ι × Fin d => n)) (c q a) *
          wittVariables p (fun _ : ι × Fin d => n) K (l, a)) :=
  truncate_eval_variables (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' => ∑ a : Fin d,
      WittVector.map (C : K →+* WittCoordinatePolynomial K (fun _ : ι × Fin d => n)) (c q'.2 a) *
        wittVariables p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)

private theorem coeff_lt_of_truncate_eq {R : Type} [CommRing R] {n j : ℕ} {x y : WittVector p R}
    (h : WittVector.truncate n x = WittVector.truncate n y) (hj : j < n) :
    x.coeff j = y.coeff j := by
  simpa using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

/-- Agreement in Witt coordinates `j < n` between the `wittLinearMap` image of `ρ i`, with coefficients
mapped by `σ q`, and the linear combination of the integer relations `ρ' (i, b)`. (`w299867`) -/
theorem wittLinearMap_eval_relation_coeff {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} (n k : ℕ) (θ : 𝓞 F) (Δ : ℤ) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))) (hp : ¬ (p : ℤ) ∣ Δ)
    (hdeg : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenizeMvPoly (Δ : 𝓞 F) (k + 1) (ρ i)))
    (i : κ) (q : Fin d) (j : ℕ) (hj : j < n) :
    (WittVector.map (wittLinearMap p (PrimeFieldClosure p) ι d n
        (fun q a => Ring.inverse (Δ : WittVector p (PrimeFieldClosure p)) * σ q (θ ^ (a : ℕ)))).toRingHom
      (eval₂ ((WittVector.map C).comp (σ q))
        (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (l, q))
        (ρ i))).coeff j =
    (∑ b : Fin d,
      WittVector.map (C : PrimeFieldClosure p →+*
          WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (PrimeFieldClosure p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
      aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p)) (ρ' (i, b))).coeff j := by
  have hunit := isUnit_intCast_wittVector p (PrimeFieldClosure p) Δ hp
  have hu : WittVector.map (C : PrimeFieldClosure p →+*
        WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (PrimeFieldClosure p))) * (Δ : WittVector p _) = 1 := by
    rw [← map_intCast (WittVector.map (p := p)
      (C : PrimeFieldClosure p →+*
        WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι × Fin d => n))) Δ, ← map_mul,
      Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := eval₂_coordLift_eq_sum_rel θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map C).comp (σ q))
    (wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p)) _ hu (hdeg i) (hrel i)
  simp only [RingHom.comp_apply, map_mul, map_pow, mul_assoc, ← Finset.mul_sum] at hE ⊢
  rw [← hE]
  refine coeff_lt_of_truncate_eq ?_ hj
  refine truncate_map_eval₂_congr n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, wittMap_algEndo_comp_C]
  · rw [truncate_wittLinearMap_variables, Finset.mul_sum]
    simp only [map_mul, map_pow, mul_assoc]

/-- Product of linear forms `∑ a, σ i (θ ^ a) * X a` over `i : Fin d` equals the integer norm
polynomial `Nf` over `WittVector p (PrimeFieldClosure p)`. (`w883769`) -/
theorem prod_wittEmbeddings_basis_eq_normPoly {F : Type} [Field F] [NumberField F] {d : ℕ}
    (θ : 𝓞 F) (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p)))
    (hNf : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeFieldClosure p))) :
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf := by
  have := charZero_wittVector p (PrimeFieldClosure p)
  refine funext_set (fun _ => Set.range ((↑) : ℤ → WittVector p (PrimeFieldClosure p)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
  choose m hm using fun a => hx a (Set.mem_univ a)
  obtain rfl : x = fun a => (m a : WittVector p (PrimeFieldClosure p)) := funext fun a => (hm a).symm
  have h := hσ (∑ a : Fin d, m a • θ ^ (a : ℕ))
  rw [← hNf] at h
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, eval_map]
  refine (?_ : _ = ((eval m Nf : ℤ) : WittVector p (PrimeFieldClosure p))).trans
    (hom_eval₂ Nf (RingHom.id ℤ) (Int.castRingHom (WittVector p (PrimeFieldClosure p))) m)
  rw [← h]
  simp only [mul_comm]

end WittRelationAndNormPoly

/-! ### Transfer from `IntWittNullVanishing` to `NfWittNullVanishing` (`P.M51803`) -/

section NfNullVanishingTransfer

open MvPolynomial

-- Project 11 · P.M51803 · lines 14–138
private theorem weightAtMost_mono_local {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ}
    {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ν => n) K ω γ ≤ weightAtMost p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem relationSpace_mono_k (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ν => n)) :
    relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weightAtMost_mono_local (by exact_mod_cast hk)))

private theorem le_nfBridgeCutoff (k : ℕ) : k ≤ nfBridgeCutoff k :=
  (Nat.le_self_pow two_ne_zero k).trans (sq_le_nfBridgeCutoff k)

private theorem map_wittLinearMap_weightAtMost (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    {d n : ℕ} (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (weightAtMost p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (wittLinearMap p K ι d n c).toLinearMap ≤
        weightAtMost p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [weightAtMost, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show indexWeight p _ b = _ from hb).trans_le ha)
    (wittLinearMap_monomial_mem_exactWeight p K ι d n c ω a)

private theorem wittLinearMap_prod_liftForm_X (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, wittLinearMap p K ι d n (fun q a => δ * w q a)
        (∏ i, liftForm p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • liftForm p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have hprod : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [wittLinearMap_liftForm_X, hφ]
  rw [← map_prod, hprod, map_smul]

private theorem sum_discr_inv_mul_coord {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (hmul : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (PrimeFieldClosure p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (PrimeFieldClosure p)) = σ x := by
  have hu := isUnit_intCast_wittVector p (PrimeFieldClosure p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← hmul, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

/-- Transfer `IntWittNullVanishing` at cutoff `nfBridgeCutoff k` and shifted weights to
`NfWittNullVanishing` at cutoff `k`. (`w911264`) -/
theorem nfWittNullVanishing_of_intWittNullVanishing {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))}
    (hT : IntegralBasisModel F d θ f Δ co)
    (hNf : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hdeg : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenizeMvPoly (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeFieldClosure p)))
    (hint : IntWittNullVanishing p n s (nfBridgeCutoff k) ρ'
      (fun q => τ q.1 + nfBridgeSlack k) (fun j => γ j + nfBridgeSlack k * k)
      (signedNormFactor co Nf z u) g (fun q => co (z q.1) q.2)) :
    NfWittNullVanishing p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (PrimeFieldClosure p) := fun q a =>
    Ring.inverse (Δ : WittVector p (PrimeFieldClosure p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ nfBridgeCutoff k := by exact_mod_cast le_nfBridgeCutoff k
  have hδ : 0 ≤ nfBridgeSlack k := by unfold nfBridgeSlack; positivity
  have hmap := map_wittLinearMap_weightAtMost p (K := PrimeFieldClosure p) (ι := ι) (n := n) c
  have hD : (weightAtMost p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) 1 k).map
      (wittLinearMap p _ ι d n c).toLinearMap ≤
      weightAtMost p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) 1 (nfBridgeCutoff k) :=
    (hmap (fun _ => 1) k).trans (weightAtMost_mono_local hk)
  have hB : ∀ j < s, (weightAtMost p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) 1 k ⊓
      weightAtMost p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (fun q => τ q.1) (γ j)).map
        (wittLinearMap p _ ι d n c).toLinearMap ≤
      weightAtMost p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) 1 (nfBridgeCutoff k) ⊓
        weightAtMost p (fun _ : ι × Fin d => n) (PrimeFieldClosure p)
          (fun q => τ q.1 + nfBridgeSlack k) (γ j + nfBridgeSlack k * k) := by
    intro j _
    have e := weightAtMost_inf_le_shift p (PrimeFieldClosure p) (ι × Fin d) n k
      (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (hmap (fun _ => 1) k) (hmap τ (γ j))).trans e
  have h0 := (map_relationSpace_le p k (wittLinearMap p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (PrimeFieldClosure p)) ^ (k + 1) *
      σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (l, q.2))
      (ρ q.1))
    (fun i => aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p)) (ρ' i))
    (wittLinearMap_eval_relation_coeff n k θ Δ ρ' ρ p σ hp hdeg hrel)).trans
      (relationSpace_mono_k p n (le_nfBridgeCutoff k) _)
  have hN := prod_wittEmbeddings_basis_eq_normPoly θ Nf p σ hNf hσ
  have hU : ∀ j < s, ∀ _ : Unit, wittLinearMap p _ ι d n c
      ((∏ i, liftForm p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (X (u j, i))) ^ g j) ∈
      Submodule.span (PrimeFieldClosure p)
        {liftForm p (fun _ : ι × Fin d => n) (PrimeFieldClosure p)
          (map (Int.castRingHom _) (signedNormFactor co Nf z u j)) ^ g j} := by
    intro j _ _
    obtain ⟨t, ht⟩ := wittLinearMap_prod_liftForm_X p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hvan := hint _ (map_nullFiltration_le p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have hpt : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (PrimeFieldClosure p) (PrimeFieldClosure p)) (c q.2 a) *
        integerWittPoint p (PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2)
          (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, integerWittPoint]
    exact sum_discr_inv_mul_coord hp hT.mul_discr_eq (σ q.2) (z q.1)
  rw [← hpt, ← evalWitt_comp_wittLinearMap]
  exact hvan

end NfNullVanishingTransfer

end MordellPlaneCurvesReading.Arith
