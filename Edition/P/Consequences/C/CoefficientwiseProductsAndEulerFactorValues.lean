/- Reading edition
Constructs multivariate formal products by coefficient stabilization, bounds evaluations
of integer powers of Euler factors, and identifies the evaluated series with the infinite
product under summability hypotheses.
-/

module
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.MvPowerSeries.Basic

@[expose] public section

namespace ArithmeticResults

open Real Filter

section AuxiliaryWittPolynomial2

variable {σ ι ι' A B : Type*} [CommRing A] [CommRing B]

def oneThroughDegree [DecidableEq σ] (A : Type*) [CommRing A] (e : σ →₀ ℕ) :
    Submonoid (MvPowerSeries σ A) where
  carrier := {f | ∀ e' ≤ e, MvPowerSeries.coeff e' f = MvPowerSeries.coeff e' 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg e' heBound2
    rw [← hf e' heBound2, MvPowerSeries.coeff_mul]
    conv_rhs => rw [← mul_one f, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hg x.2 (le_trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx ▸ le_add_self) heBound2)]

lemma coeff_mul_of_oneThroughDegree [DecidableEq σ] {e : σ →₀ ℕ} {g : MvPowerSeries σ A}
    (hg : g ∈ oneThroughDegree A e) (f : MvPowerSeries σ A) :
    MvPowerSeries.coeff e (f * g) = MvPowerSeries.coeff e f := by
  rw [MvPowerSeries.coeff_mul]
  conv_rhs => rw [← mul_one f, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hg x.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hx ▸ le_add_self)]

def HasCoeffwiseProd (f : ι → MvPowerSeries σ A) (P : MvPowerSeries σ A) : Prop :=
  ∀ e, ∀ᶠ s : Finset ι in atTop,
    MvPowerSeries.coeff e (∏ i ∈ s, f i) = MvPowerSeries.coeff e P

lemma exists_coeffwiseProd_of_locally_finite [DecidableEq σ] {f : ι → MvPowerSeries σ A} {k : ι → σ →₀ ℕ}
    (hk : ∀ i, k i ≠ 0) (hfin : ∀ e, {i | k i ≤ e}.Finite)
    (hf : ∀ i e, ¬ k i ≤ e → f i ∈ oneThroughDegree A e) :
    ∃ P, HasCoeffwiseProd f P ∧ MvPowerSeries.constantCoeff P = 1 := by
  classical
  refine ⟨fun e => MvPowerSeries.coeff e (∏ i ∈ (hfin e).toFinset, f i), fun e => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (hfin e).toFinset] with s hs
    rw [← Finset.prod_sdiff hs, mul_comm]
    refine coeff_mul_of_oneThroughDegree (prod_mem fun i hi => hf i e ?_) _
    simpa using (Finset.mem_sdiff.1 hi).2
  · have h : (hfin 0).toFinset = ∅ := by
      ext i
      simpa using hk i
    change MvPowerSeries.coeff 0 (∏ i ∈ (hfin 0).toFinset, f i) = 1
    rw [h]
    simp

lemma HasCoeffwiseProd.unique2 {f : ι → MvPowerSeries σ A} {P Q : MvPowerSeries σ A}
    (hP : HasCoeffwiseProd f P) (hQ : HasCoeffwiseProd f Q) : P = Q := by
  classical
  ext e
  obtain ⟨s, h₁, h₂⟩ := ((hP e).and (hQ e)).exists
  rw [← h₁, h₂]

lemma HasCoeffwiseProd.map {f : ι → MvPowerSeries σ A} {P : MvPowerSeries σ A}
    (hP : HasCoeffwiseProd f P) (φ : A →+* B) :
    HasCoeffwiseProd (fun i => MvPowerSeries.map φ (f i)) (MvPowerSeries.map φ P) := fun e => by
  filter_upwards [hP e] with s hs
  rw [← map_prod, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, hs]

lemma tendsto_finset_map_equiv_atTop (u : ι ≃ ι') :
    Tendsto (Finset.map u.toEmbedding) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h => Finset.map_subset_map.2 h) fun s =>
    ⟨s.map u.symm.toEmbedding, fun i hi => by simpa using hi⟩

lemma HasCoeffwiseProd.reindex_equiv {f : ι' → MvPowerSeries σ A} {P : MvPowerSeries σ A}
    (hP : HasCoeffwiseProd f P) (u : ι ≃ ι') : HasCoeffwiseProd (fun i => f (u i)) P := fun e => by
  filter_upwards [(tendsto_finset_map_equiv_atTop u).eventually (hP e)] with s hs
  rw [← hs, Finset.prod_map]
  rfl

noncomputable def seriesAlongRay (k : σ →₀ ℕ) (b : ℕ → A) : MvPowerSeries σ A :=
  Function.extend (fun j : ℕ => j • k) b 0

lemma injective_nsmul_of_ne_zero {k : σ →₀ ℕ} (hk : k ≠ 0) :
    Function.Injective fun j : ℕ => j • k := by
  intro i j h
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hk
  simpa [show k l ≠ 0 from hl] using DFunLike.congr_fun h l

def eulerFactorBaseCoeff (a : A) (n : ℤ) (j : ℕ) : A :=
  if n < 0 then a ^ j else if j ≤ 1 then (-a) ^ j else 0

noncomputable def eulerFactor (a : A) (k : σ →₀ ℕ) (n : ℤ) : MvPowerSeries σ A :=
  seriesAlongRay k (eulerFactorBaseCoeff a n) ^ n.natAbs

lemma map_eulerFactor (φ : A →+* B) (a : A) (k : σ →₀ ℕ) (n : ℤ) :
    MvPowerSeries.map φ (eulerFactor a k n) = eulerFactor (φ a) k n := by
  rw [eulerFactor, eulerFactor, map_pow]
  congr 1
  ext e
  rw [MvPowerSeries.coeff_map]
  refine (Function.apply_extend φ _ _ _).trans ?_
  have h₁ : φ ∘ eulerFactorBaseCoeff a n = eulerFactorBaseCoeff (φ a) n := by
    funext j
    simp only [Function.comp, eulerFactorBaseCoeff]
    split_ifs <;> simp
  have h₂ : φ ∘ (0 : (σ →₀ ℕ) → A) = 0 := by
    funext j
    simp
  rw [h₁, h₂]
  rfl

lemma eulerFactor_mem_oneThroughDegree [DecidableEq σ] (a : A) {k e : σ →₀ ℕ} (n : ℤ)
    (h : ¬ k ≤ e) : eulerFactor a k n ∈ oneThroughDegree A e := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact h zero_le
  refine (oneThroughDegree A e).pow_mem ?_ _
  intro e' heBound2
  rw [MvPowerSeries.coeff_one]
  change Function.extend (fun j : ℕ => j • k) (eulerFactorBaseCoeff a n) 0 e' = _
  split_ifs with h0
  · have := (injective_nsmul_of_ne_zero hk).extend_apply (eulerFactorBaseCoeff a n) 0 0
    simp only [zero_smul] at this
    rw [h0, this]
    simp [eulerFactorBaseCoeff]
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    rcases j with _ | j
    · simp at h0
    · exact h (le_trans (by rw [succ_nsmul]; exact le_add_self) heBound2)

end AuxiliaryWittPolynomial2

section Analytic

variable {σ ι A : Type*} [CommRing A] [Fintype σ]

def monomialValue3 {M : Type*} [CommMonoid M] (x : σ → M) (e : σ →₀ ℕ) : M := ∏ j, x j ^ e j

lemma monomialValue_add {M : Type*} [CommMonoid M] (x : σ → M) (e e' : σ →₀ ℕ) :
    monomialValue3 x (e + e') = monomialValue3 x e * monomialValue3 x e' := by
  simp [monomialValue3, pow_add, Finset.prod_mul_distrib]

lemma monomialValue_nsmul {M : Type*} [CommMonoid M] (x : σ → M) (j : ℕ) (e : σ →₀ ℕ) :
    monomialValue3 x (j • e) = monomialValue3 x e ^ j := by
  simp [monomialValue3, ← Finset.prod_pow, ← pow_mul, mul_comm]

lemma norm_monomialValue_le {x : σ → ℂ} {R : ℝ} (hx : ∀ j, ‖x j‖ ≤ R) (e : σ →₀ ℕ) :
    ‖monomialValue3 x e‖ ≤ monomialValue3 (fun _ => R) e := by
  rw [monomialValue3, monomialValue3, norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx j) _

lemma monomialValue_const_le_of_ne_zero {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) {k : σ →₀ ℕ} (hk : k ≠ 0) :
    monomialValue3 (fun _ => R) k ≤ R := by
  rw [monomialValue3, Finset.prod_pow_eq_pow_sum]
  refine pow_le_of_le_one h0 h1 fun h => hk ?_
  ext j
  exact (Finset.sum_eq_zero_iff.1 h) j (Finset.mem_univ j)

lemma hasSum_antidiagonal_mul2 {M K : Type*} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    [NormedRing K] [CompleteSpace K] {f g : M → K} {a b : K} (hf : HasSum f a) (hg : HasSum g b)
    (hf' : Summable fun e => ‖f e‖) (hg' : Summable fun e => ‖g e‖) :
    HasSum (fun e => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, f x.1 * g x.2) (a * b) :=
  ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := M)).hasSum_iff.mpr
    (hf.mul hg (summable_mul_of_summable_norm hf' hg'))).sigma fun e =>
      Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) fun x => f x.1 * g x.2

variable (φ : A →+* ℂ) (R : ℝ) (x : σ → ℂ)

structure HasBoundedMvPowerSeriesSum (f : MvPowerSeries σ A) (v : ℂ) (M : ℝ) : Prop where
  exists_phase_bound : ∃ (g : (σ →₀ ℕ) → ℝ) (m : ℝ), HasSum g m ∧ m ≤ M ∧
    ∀ e, ‖φ (MvPowerSeries.coeff e f)‖ * monomialValue3 (fun _ => R) e ≤ g e
  hasSum : HasSum (fun e => φ (MvPowerSeries.coeff e f) * monomialValue3 x e) v

variable {φ R x}

lemma monomialValue_const_nonneg (hR : 0 ≤ R) (e : σ →₀ ℕ) :
    0 ≤ monomialValue3 (fun _ : σ => R) e :=
  Finset.prod_nonneg fun _ _ => pow_nonneg hR _

lemma HasBoundedMvPowerSeriesSum.one2 : HasBoundedMvPowerSeriesSum φ R x 1 1 1 := by
  classical
  refine ⟨⟨fun e => if e = 0 then 1 else 0, 1, hasSum_ite_eq 0 1, le_rfl, fun e => ?_⟩, ?_⟩
  · rw [MvPowerSeries.coeff_one]
    split_ifs with h <;> simp [h, monomialValue3]
  · convert hasSum_ite_eq (0 : σ →₀ ℕ) (1 : ℂ) using 2 with e
    rw [MvPowerSeries.coeff_one]
    split_ifs with h <;> simp [h, monomialValue3]

lemma HasBoundedMvPowerSeriesSum.mul (hR : 0 ≤ R) (hx : ∀ j, ‖x j‖ ≤ R) {f f' : MvPowerSeries σ A} {v v' : ℂ}
    {M M' : ℝ} (h : HasBoundedMvPowerSeriesSum φ R x f v M) (h' : HasBoundedMvPowerSeriesSum φ R x f' v' M') :
    HasBoundedMvPowerSeriesSum φ R x (f * f') (v * v') (M * M') := by
  classical
  obtain ⟨⟨g, m, hg, hm, hle⟩, hs⟩ := h
  obtain ⟨⟨g', m', hg', hm', hle'⟩, hs'⟩ := h'
  have hw := monomialValue_const_nonneg (σ := σ) hR
  have h0 : ∀ e, 0 ≤ g e := fun e => le_trans (mul_nonneg (norm_nonneg _) (hw e)) (hle e)
  have hAtZero : ∀ e, 0 ≤ g' e := fun e => le_trans (mul_nonneg (norm_nonneg _) (hw e)) (hle' e)
  have hn : ∀ {f : MvPowerSeries σ A} {g : (σ →₀ ℕ) → ℝ}, Summable g →
      (∀ e, ‖φ (MvPowerSeries.coeff e f)‖ * monomialValue3 (fun _ => R) e ≤ g e) →
      Summable fun e => ‖φ (MvPowerSeries.coeff e f) * monomialValue3 x e‖ := fun hg hle =>
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun e => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_monomialValue_le hx e) (norm_nonneg _)).trans (hle e)
  refine ⟨⟨_, m * m', hasSum_antidiagonal_mul2 hg hg' hg.summable.norm hg'.summable.norm,
    mul_le_mul hm hm' (hg'.nonneg hAtZero) ((hg.nonneg h0).trans hm), fun e => ?_⟩, ?_⟩
  · rw [MvPowerSeries.coeff_mul, map_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw e)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, monomialValue_add, map_mul, norm_mul,
      mul_mul_mul_comm]
    exact mul_le_mul (hle _) (hle' _) (mul_nonneg (norm_nonneg _) (hw _)) (h0 _)
  · convert hasSum_antidiagonal_mul2 hs hs' (hn hg.summable hle) (hn hg'.summable hle') using 2 with e
    rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, monomialValue_add, map_mul, mul_mul_mul_comm]

lemma HasBoundedMvPowerSeriesSum.prod6 (hR : 0 ≤ R) (hx : ∀ j, ‖x j‖ ≤ R) {f : ι → MvPowerSeries σ A}
    {v : ι → ℂ} {M : ι → ℝ} (h : ∀ i, HasBoundedMvPowerSeriesSum φ R x (f i) (v i) (M i)) (s : Finset ι) :
    HasBoundedMvPowerSeriesSum φ R x (∏ i ∈ s, f i) (∏ i ∈ s, v i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasBoundedMvPowerSeriesSum.one2
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul hR hx ih

lemma isValue_eulerFactor (hR : 0 ≤ R) (hR1 : R < 1) (hx : ∀ j, ‖x j‖ ≤ R) {a : A}
    (ha : ‖φ a‖ ≤ 1) {k : σ →₀ ℕ} (hk : k ≠ 0) (n : ℤ) :
    HasBoundedMvPowerSeriesSum φ R x (eulerFactor a k n) ((1 - φ a * monomialValue3 x k) ^ n)
      (exp (|(n : ℝ)| * monomialValue3 (fun _ => R) k / (1 - R))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = monomialValue3 (fun _ : σ => R) k := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ monomialValue_const_nonneg hR k
  have hrR : r ≤ R := hr ▸ monomialValue_const_le_of_ne_zero hR hR1.le hk
  have hinj := injective_nsmul_of_ne_zero hk
  have hy : ‖φ a * monomialValue3 x k‖ < 1 := by
    rw [norm_mul]
    have := norm_monomialValue_le hx k
    nlinarith [norm_nonneg (φ a), norm_nonneg (monomialValue3 x k)]
  have hb : ∀ j, ‖φ (eulerFactorBaseCoeff a n j)‖ ≤ 1 := fun j => by
    have := pow_le_one₀ (norm_nonneg _) ha (n := j)
    rw [eulerFactorBaseCoeff]
    split_ifs <;> simp [this]
  have hSAux : HasBoundedMvPowerSeriesSum φ R x (seriesAlongRay k (eulerFactorBaseCoeff a n))
      (if n < 0 then (1 - φ a * monomialValue3 x k)⁻¹ else 1 - φ a * monomialValue3 x k)
      (exp (r / (1 - R))) := by
    refine ⟨⟨Function.extend (fun j : ℕ => j • k) (fun j => r ^ j) 0, (1 - r)⁻¹,
      (hasSum_extend_zero hinj).2 (hasSum_geometric_of_lt_one hr0 (by linarith)), ?_,
      fun e => ?_⟩, ?_⟩
    · have h₁ : 0 < 1 - r := by linarith
      have h₂ : 0 < 1 - R := by linarith
      calc (1 - r)⁻¹ = r / (1 - r) + 1 := by field_simp; ring
        _ ≤ r / (1 - R) + 1 := by gcongr
        _ ≤ _ := add_one_le_exp _
    · change ‖φ (Function.extend (fun j : ℕ => j • k) (eulerFactorBaseCoeff a n) 0 e)‖ * _ ≤ _
      by_cases he : ∃ j : ℕ, j • k = e
      · obtain ⟨j, rfl⟩ := he
        rw [hinj.extend_apply, hinj.extend_apply, monomialValue_nsmul, ← hr]
        exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hb j)
      · rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ he]
        simp
    · refine (hinj.hasSum_iff fun e he => ?_).1 ?_
      · change φ (Function.extend (fun j : ℕ => j • k) (eulerFactorBaseCoeff a n) 0 e) * _ = _
        rw [Function.extend_apply' _ _ _ he]
        simp
      · have hc : ∀ j : ℕ, MvPowerSeries.coeff (j • k) (seriesAlongRay k (eulerFactorBaseCoeff a n)) =
            eulerFactorBaseCoeff a n j := fun j => hinj.extend_apply _ _ j
        simp only [Function.comp_def, hc, monomialValue_nsmul, eulerFactorBaseCoeff]
        split_ifs with hn
        · simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hy
        · have h : HasSum (fun j : ℕ => φ (if j ≤ 1 then (-a) ^ j else 0) * monomialValue3 x k ^ j)
              (∑ j ∈ Finset.range 2, φ (if j ≤ 1 then (-a) ^ j else 0) * monomialValue3 x k ^ j) :=
            hasSum_sum_of_ne_finset_zero fun j hj => by
              have : ¬ j ≤ 1 := by simpa [Nat.lt_succ_iff] using hj
              simp [this]
          simpa [Finset.sum_range_succ, sub_eq_add_neg] using h
  have h := HasBoundedMvPowerSeriesSum.prod6 hR hx (fun _ : ℕ => hSAux) (Finset.range n.natAbs)
  simp only [Finset.prod_const, Finset.card_range] at h
  rw [eulerFactor]
  convert h using 1
  · split_ifs with hn
    · rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Int.natCast_natAbs, abs_of_neg hn, neg_neg]
    · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 hn)]
  · rw [← Real.exp_nat_mul, ← hr, Nat.cast_natAbs, Int.cast_abs, mul_div_assoc]

lemma HasCoeffwiseProd.hasSum_of_hasProd_values {ρ : ℝ} (hR : 0 < R) (hRhoPos : 0 ≤ ρ) (hRhoIneq : ρ ≤ 1)
    (hρ : Summable (monomialValue3 fun _ : σ => ρ)) (hx : ∀ j, ‖x j‖ ≤ ρ * R)
    {f : ι → MvPowerSeries σ A} {P : MvPowerSeries σ A} (hP : HasCoeffwiseProd f P) {v : ι → ℂ}
    {m : ι → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hm : Summable m)
    (h : ∀ i, HasBoundedMvPowerSeriesSum φ R x (f i) (v i) (exp (m i))) {V : ℂ} (hV : HasProd v V) :
    HasSum (fun e => φ (MvPowerSeries.coeff e P) * monomialValue3 x e) V := by
  classical
  have hxR : ∀ j, ‖x j‖ ≤ R := fun j => (hx j).trans (mul_le_of_le_one_left hR.le hRhoIneq)
  have hs := HasBoundedMvPowerSeriesSum.prod6 hR.le hxR h
  have hbound : ∀ s : Finset ι, ∀ e, ‖φ (MvPowerSeries.coeff e (∏ i ∈ s, f i)) * monomialValue3 x e‖ ≤
      exp (∑' i, m i) * monomialValue3 (fun _ => ρ) e := by
    intro s e
    obtain ⟨g, M, hg, hM, hle⟩ := (hs s).exists_phase_bound
    have h0 : ∀ e, 0 ≤ g e := fun e =>
      le_trans (mul_nonneg (norm_nonneg _) (monomialValue_const_nonneg hR.le e)) (hle e)
    have h₁ : g e ≤ exp (∑' i, m i) := by
      refine (le_hasSum hg e fun e' _ => h0 e').trans (hM.trans ?_)
      rw [← Real.exp_sum, exp_le_exp]
      exact hm.sum_le_tsum s fun i _ => hm0 i
    have h₂ : monomialValue3 (fun _ : σ => ρ * R) e =
        monomialValue3 (fun _ => R) e * monomialValue3 (fun _ => ρ) e := by
      simp [monomialValue3, mul_pow, Finset.prod_mul_distrib, mul_comm]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_monomialValue_le hx e) (norm_nonneg _)).trans ?_
    rw [h₂, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hle e).trans h₁) (monomialValue_const_nonneg hRhoPos e)
  have hlim : ∀ e, Tendsto (fun s : Finset ι => φ (MvPowerSeries.coeff e (∏ i ∈ s, f i)) *
      monomialValue3 x e) atTop (nhds (φ (MvPowerSeries.coeff e P) * monomialValue3 x e)) := fun e =>
    tendsto_const_nhds.congr' ((hP e).mono fun s hs => by simp only [hs])
  have ht := tendsto_tsum_of_dominated_convergence (hρ.mul_left _) hlim (.of_forall hbound)
  simp only [(hs _).hasSum.tsum_eq] at ht
  rw [tendsto_nhds_unique hV ht]
  refine (Summable.of_norm_bounded (hρ.mul_left (exp (∑' i, m i))) fun e => ?_).hasSum
  exact le_of_tendsto' (hlim e).norm fun s => hbound s e

end Analytic

end ArithmeticResults
