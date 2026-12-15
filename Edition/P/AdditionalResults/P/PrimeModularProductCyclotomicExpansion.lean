/- Reading edition
Combines formal power series identities with analytic evaluation to construct a shifted
expansion of the corrected prime modular product with coefficients divisible by 1 − ζ.
-/

module

public import P.AdditionalResults.H.HeckeRepresentativeMembership
public import P.AdditionalResults.I.IntegralJInvariantQExpansion
public import P.AdditionalResults.B.BoundedPoleQExpansionPredicates
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

variable {l : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def correctedProduct (l : ℕ) (x y z : R) (w : ℕ → R) : R :=
  (x ^ (l * (l - 1)) * y - z) * ∏ b ∈ Finset.range l, (y - x ^ (l - 1) * w b) +
    (y ^ l - x ^ (l * (l - 1)) * y) ^ 2

theorem map_correctedProduct {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x y z : R)
    (w : ℕ → R) :
    φ (correctedProduct l x y z w) = correctedProduct l (φ x) (φ y) (φ z) fun b ↦ φ (w b) := by
  simp [correctedProduct, map_prod]

def intCoeffSeries (R : Type*) [CommRing R] (c : ℕ → ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R)

def twistedCoeffSeries (c : ℕ → ℤ) (ζ : R) (l b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R) * ζ ^ (b * (n + l - 1))

theorem map_intCoeffSeries (φ : R →+* S) (c : ℕ → ℤ) : PowerSeries.map φ (intCoeffSeries R c) = intCoeffSeries S c := by
  ext n; simp [intCoeffSeries]

theorem map_twistedCoeffSeries (φ : R →+* S) (c : ℕ → ℤ) (ζ : R) (l b : ℕ) :
    PowerSeries.map φ (twistedCoeffSeries c ζ l b) = twistedCoeffSeries c (φ ζ) l b := by
  ext n; simp [twistedCoeffSeries]

theorem twistedCoeffSeries_one (c : ℕ → ℤ) (l b : ℕ) : twistedCoeffSeries c (1 : R) l b = intCoeffSeries R c := by
  ext n; simp [twistedCoeffSeries, intCoeffSeries]

theorem correctedProduct_expand_mod_prime (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    correctedProduct l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  unfold correctedProduct
  rw [Finset.prod_const, Finset.card_range,
    ← frob (PowerSeries.expand l hl.ne_zero Y - PowerSeries.X ^ (l - 1) * Y),
    ← frob (PowerSeries.expand l hl.ne_zero Y)]
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  ring

end Algebra

section Disc

def unitDiskSeries : Subring (PowerSeries ℂ) where
  carrier := {f | ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ _ := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
  add_mem' {f g} hf hg r h0 h1 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hf r h0 h1).add (hg r h0 h1))
    rw [map_add, ← add_mul]
    gcongr
    exact norm_add_le _ _
  neg_mem' {f} hf r h0 h1 := by simpa using hf r h0 h1
  mul_mem' {f g} hf hg r h0 h1 := by
    have key := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n) (g := fun n ↦ ‖PowerSeries.coeff n g‖ * r ^ n)
      (by simpa [abs_of_nonneg h0] using hf r h0 h1) (by simpa [abs_of_nonneg h0] using hg r h0 h1)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) key
    rw [PowerSeries.coeff_mul]
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖) * r ^ n := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
      _ = ∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * r ^ p.1 * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hp, pow_add]
          ring
      _ ≤ _ := Real.le_norm_self _

variable {u : ℂ}

theorem summable_norm_terms_of_mem {f : PowerSeries ℂ} (hf : f ∈ unitDiskSeries)
    (hu : ‖u‖ < 1) : Summable fun n ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  simpa [norm_mul, norm_pow] using hf ‖u‖ (norm_nonneg u) hu

def unitDiskEval (u : ℂ) (hu : ‖u‖ < 1) : unitDiskSeries →+* ℂ where
  toFun f := ∑' n, PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn]]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_terms_of_mem f.2 hu) (summable_norm_terms_of_mem g.2 hu)]
    refine tsum_congr fun n ↦ ?_
    rw [MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (summable_norm_terms_of_mem f.2 hu).of_norm.tsum_add
      (summable_norm_terms_of_mem g.2 hu).of_norm]
    refine tsum_congr fun n ↦ ?_
    simp [add_mul]

theorem hasSum_unitDiskEval (hu : ‖u‖ < 1) (f : unitDiskSeries) :
    HasSum (fun n ↦ PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n) (unitDiskEval u hu f) :=
  (summable_norm_terms_of_mem f.2 hu).of_norm.hasSum

theorem X_mem_unitDiskSeries : (PowerSeries.X : PowerSeries ℂ) ∈ unitDiskSeries :=
  fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp [PowerSeries.coeff_X, Finset.mem_singleton.not.mp hn]

theorem hasSum_X :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) u := by
  simpa using hasSum_single
    (f := fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) 1
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]

theorem expand_mem_unitDiskSeries {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ unitDiskSeries) : PowerSeries.expand k hk f ∈ unitDiskSeries := by
  intro r h0 h1
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.summable_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
      hf (r ^ k) (by positivity) (pow_lt_one₀ h0 h1 hk)

theorem hasSum_expand {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ} {s : ℂ}
    (h : HasSum (fun n ↦ PowerSeries.coeff n f * (u ^ k) ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand k hk f) * u ^ n) s := by
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using h

theorem mem_unitDiskSeries_of_coeff_le {f g : PowerSeries ℂ} (hf : f ∈ unitDiskSeries)
    (h : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g ∈ unitDiskSeries :=
  fun r h0 h1 ↦ (hf r h0 h1).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by gcongr; exact h n

theorem mem_unitDiskSeries_of_q_summable {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * Function.Periodic.qParam 1 τ ^ n) :
    PowerSeries.mk a ∈ unitDiskSeries := by
  intro r h0 h1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, r < ‖Function.Periodic.qParam 1 τ‖ := by
    have hy0 : (0 : ℝ) < (1 - r) / 16 := by linarith
    refine ⟨⟨((1 - r) / 16 : ℝ) * Complex.I, by simpa using hy0⟩, ?_⟩
    rw [Function.Periodic.norm_qParam]
    calc r < -2 * Real.pi * ((1 - r) / 16) / 1 + 1 := by nlinarith [Real.pi_le_four]
      _ ≤ Real.exp (-2 * Real.pi * ((1 - r) / 16) / 1) := Real.add_one_le_exp _
      _ = _ := by simp
  set s := ‖Function.Periodic.qParam 1 τ‖
  have hs0 : 0 < s := h0.trans_lt hτ
  have ht := (h τ).tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (r / s) ^ n)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hτ)) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  rw [norm_mul, norm_pow] at hn
  rw [Real.norm_of_nonneg (by positivity), PowerSeries.coeff_mk]
  calc ‖a n‖ * r ^ n = ‖a n‖ * s ^ n * (r / s) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ 1 * (r / s) ^ n := by gcongr
    _ = (r / s) ^ n := one_mul _

end Disc

section Expansion

theorem prod_prime_representatives (hl : l.Prime) (g : ℕ × ℕ × ℕ → ℂ) :
    ∏ x ∈ heckeReps l, g x = g (l, 0, 1) * ∏ b ∈ Finset.range l, g (1, b, l) := by
  have hLevelSet : heckeReps l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
    ext ⟨a, b, d⟩
    simp only [mem_heckeReps_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hDep2, -, hBounded3⟩
      rcases hl.eq_one_or_self_of_dvd a ⟨d, hDep2.symm⟩ with ha | ha
      · subst ha
        exact Or.inr ⟨b, by omega, rfl, rfl, by omega⟩
      · subst ha
        have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (hDep2.trans (mul_one a).symm)
        exact Or.inl ⟨rfl, by omega, hd⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨b', hb', rfl, rfl, rfl⟩)
      · exact ⟨mul_one _, hl.ne_zero, zero_lt_one⟩
      · exact ⟨one_mul _, hl.ne_zero, hb'⟩
  rw [hLevelSet, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ h
    simpa using h
  · rintro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hb
    exact hl.one_lt.ne hb.1

theorem hasSum_correctedProduct (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * jInvariant τ)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (correctedProduct l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (intCoeffSeries ℂ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (intCoeffSeries ℂ c)))
        (fun b ↦ twistedCoeffSeries c (Complex.exp (2 * Real.pi * Complex.I / l)) l b)) *
          Function.Periodic.qParam l τ ^ n)
      (Function.Periodic.qParam l τ ^ (2 * l * l) *
        ((∏ x ∈ heckeReps l, (jInvariant τ - jInvariant (heckeAct x τ))) +
          (jInvariant τ ^ l - jInvariant τ) ^ 2)) := by
  have hLowerBound := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l hLowerBound
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with hTDef
  have hCastNe : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLowerBound
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have hIndexJ : intCoeffSeries ℂ c ∈ unitDiskSeries := mem_unitDiskSeries_of_q_summable fun τ ↦ (hc τ).summable
  have hE := expand_mem_unitDiskSeries hLowerBound hIndexJ
  have hExpMul := expand_mem_unitDiskSeries hLowerBound hE
  have hW (b : ℕ) : twistedCoeffSeries c ζ l b ∈ unitDiskSeries :=
    mem_unitDiskSeries_of_coeff_le hIndexJ fun n ↦ by
      simp [twistedCoeffSeries, intCoeffSeries, hprim.norm'_eq_one hLowerBound]
  let profileFamily : unitDiskSeries := correctedProduct l ⟨_, X_mem_unitDiskSeries⟩ ⟨_, hE⟩ ⟨_, hExpMul⟩
    fun b ↦ ⟨_, hW b⟩
  have hKS := map_correctedProduct (l := l) unitDiskSeries.subtype ⟨_, X_mem_unitDiskSeries⟩
    ⟨_, hE⟩ ⟨_, hExpMul⟩ fun b ↦ ⟨_, hW b⟩
  simp only [Subring.subtype_apply] at hKS
  rw [← hKS]
  convert hasSum_unitDiskEval hT profileFamily using 1
  have hMembership6 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ heckeReps l :=
    mem_heckeReps_iff.mpr ⟨mul_one l, hLowerBound, zero_lt_one⟩
  have hPreserved2 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ heckeReps l :=
    mem_heckeReps_iff.mpr ⟨one_mul l, hLowerBound, hb⟩
  have hqLower : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [hTDef, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hqAux4 : Function.Periodic.qParam 1 (heckeAct (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [hTDef, Function.Periodic.qParam, coe_heckeAct hMembership6, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have hQLe (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (heckeAct (1, b, l) τ) = ζ ^ b * T := by
    simp only [hTDef, ζ, Function.Periodic.qParam, coe_heckeAct (hPreserved2 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have firstSixCoordinate : unitDiskEval T hT ⟨_, X_mem_unitDiskSeries⟩ = T :=
    (hasSum_unitDiskEval hT _).unique hasSum_X
  have inputCoord : unitDiskEval T hT ⟨_, hE⟩ = T ^ l * jInvariant τ :=
    (hasSum_unitDiskEval hT _).unique <| hasSum_expand hLowerBound <| by
      simpa [intCoeffSeries, hqLower] using hc τ
  have hTermEq4 : unitDiskEval T hT ⟨_, hExpMul⟩ = (T ^ l) ^ l * jInvariant (heckeAct (l, 0, 1) τ) :=
    (hasSum_unitDiskEval hT _).unique <| hasSum_expand hLowerBound <| hasSum_expand hLowerBound <| by
      simpa [intCoeffSeries, hqAux4] using hc (heckeAct (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have queryGateVar (b : ℕ) (hb : b < m + 1) :
      unitDiskEval T hT ⟨_, hW b⟩ = T * jInvariant (heckeAct (1, b, m + 1) τ) := by
    refine (hasSum_unitDiskEval hT _).unique ?_
    have := (hc (heckeAct (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [hQLe b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [twistedCoeffSeries, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * jInvariant (heckeAct (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * jInvariant (heckeAct (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [map_correctedProduct, firstSixCoordinate, inputCoord, hTermEq4, prod_prime_representatives hl]
  unfold correctedProduct
  simp only [Nat.add_sub_cancel]
  have hProdBound : ∏ b ∈ Finset.range (m + 1),
      (T ^ (m + 1) * jInvariant τ - T ^ m * unitDiskEval T hT ⟨_, hW b⟩) =
      (T ^ (m + 1)) ^ (m + 1) *
        ∏ b ∈ Finset.range (m + 1), (jInvariant τ - jInvariant (heckeAct (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1),
          T ^ (m + 1) * (jInvariant τ - jInvariant (heckeAct (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [queryGateVar b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hProdBound]
  ring

theorem coeff_mem_span_one_sub_zeta (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (n : ℕ) :
    PowerSeries.coeff n (correctedProduct l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (intCoeffSeries _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (intCoeffSeries _ c)))
        (fun b ↦ twistedCoeffSeries c ζ l b)) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have hPiZeta : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have hReal : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, hPiZeta] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr hReal
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h : PowerSeries.map π (correctedProduct l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (intCoeffSeries _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (intCoeffSeries _ c)))
        (fun b ↦ twistedCoeffSeries c ζ l b)) =
      PowerSeries.map ι (correctedProduct l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (intCoeffSeries _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (intCoeffSeries _ c)))
        (fun _ ↦ intCoeffSeries _ c)) := by
    simp only [map_correctedProduct, PowerSeries.map_expand, PowerSeries.map_X, map_intCoeffSeries,
      map_twistedCoeffSeries, hPiZeta, twistedCoeffSeries_one]
  rw [h, correctedProduct_expand_mod_prime hl, map_zero, map_zero]

end Expansion

theorem exists_corrected_product_expansion (hl : l.Prime) :
    ∃ ζ : integralClosure ℤ ℂ, (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l) ∧
      ∃ c : ℕ → integralClosure ℤ ℂ, (∀ n, c n ∈ Ideal.span {1 - ζ}) ∧
        HasQExpansionWithPole l (2 * l * l) c fun τ ↦
          (∏ x ∈ heckeReps l, (jInvariant τ - jInvariant (heckeAct x τ))) +
            (jInvariant τ ^ l - jInvariant τ) ^ 2 := by
  obtain ⟨c, -, -, hc⟩ := exists_integral_q_times_j_expansion
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / l)) :=
    (Complex.isPrimitiveRoot_exp l hl.ne_zero).isIntegral hl.pos
  let ζ : integralClosure ℤ ℂ := ⟨_, hint⟩
  refine ⟨ζ, rfl, _, coeff_mem_span_one_sub_zeta hl c rfl, fun τ ↦ ?_⟩
  convert hasSum_correctedProduct hl hc τ using 3 with n
  rw [← PowerSeries.coeff_map, map_correctedProduct]
  simp only [PowerSeries.map_expand, PowerSeries.map_X, map_intCoeffSeries, map_twistedCoeffSeries]
  rfl

end ModularInvariant
