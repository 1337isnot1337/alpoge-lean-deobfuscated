/- Reading edition
Studies absolute values on Witt vectors normalized at p, proving injectivity, unit and
divisibility characterizations, adic completeness, completeness of fraction fields, and
approximation of integral roots.
-/

import P.PureShimura.F.FieldEmbeddingExtensions
import P.PureShimura.F.FrobeniusValuationsOnComplexNumbers

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AdicBranch.U
open Cardinal Polynomial Filter Function Topology E.CompletionExtension UniformSpace
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "𝕎" => WittVector p
abbrev normAbsoluteValue (C : Type) [NormedField C] : AbsoluteValue C ℝ := NormedField.toAbsoluteValue C
theorem inv_prime_lt_one2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
theorem inv_prime_pow_pos (n : ℕ) : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)) n
theorem tendsto_inv_prime_pow : Tendsto (fun n => (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) inv_prime_lt_one2
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {ν : AbsoluteValue Ω ℝ} {ν' : AbsoluteValue Ω' ℝ}
  {θ : WittVector p k →+* Ω} {θ' : WittVector p k →+* Ω'}
def LaurentPoly (p : ℕ) {A : Type} [CommRing A] (ν : AbsoluteValue Ω ℝ) (θ : A →+* Ω) : Prop := ν p = (p : ℝ)⁻¹ ∧ ∀ x, ν (θ x) ≤ 1
theorem LaurentPoly.valuation_unit_eq_one (h : LaurentPoly p ν θ) {x : 𝕎 k} (u : IsUnit x) : ν (θ x) = 1 := by
  obtain ⟨y, e⟩ := u.exists_right_inv
  exact (h.2 x).antisymm (le_of_eq_of_le (by rw [← map_mul, ← map_mul, e, map_one, map_one])
    (mul_le_of_le_one_right (ν.nonneg _) (h.2 y)))
theorem LaurentPoly.pow (h : LaurentPoly p ν θ) (m : ℕ) (b : (𝕎 k)ˣ) : ν (θ (p ^ m * b)) = (p : ℝ)⁻¹ ^ m := by
  rw [map_mul, map_mul, h.valuation_unit_eq_one b.isUnit, mul_one, map_pow, map_pow, map_natCast θ, h.1]
theorem LaurentPoly.eq (h : LaurentPoly p ν θ) (h' : LaurentPoly p ν' θ') (x : 𝕎 k) : ν (θ x) = ν' (θ' x) := by
  obtain rfl | n := eq_or_ne x 0
  · simp
  obtain ⟨m, b, rfl⟩ := x.exists_eq_pow_p_mul' n
  rw [h.pow, h'.pow]
theorem LaurentPoly.inj (h : LaurentPoly p ν θ) : Injective θ := (injective_iff_map_eq_zero θ).2 fun x c => by_contra fun n => by
  obtain ⟨m, b, rfl⟩ := x.exists_eq_pow_p_mul' n
  exact (inv_prime_pow_pos m).ne' ((h.pow m b).symm.trans (ν.eq_zero.2 c))
theorem LaurentPoly.le (h : LaurentPoly p ν θ) {x : 𝕎 k} (c : x.coeff 0 = 0) : ν (θ x) ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (x.mem_span_p_iff_coeff_zero_eq_zero.2 c)
  rw [map_mul, map_mul, map_natCast θ, h.1]
  exact mul_le_of_le_one_right (by positivity) (h.2 y)
theorem LaurentPoly.lowerTail (h : LaurentPoly p ν θ) (x : 𝕎 k) : ν (θ x) < 1 ↔ x.coeff 0 = 0 :=
  ⟨fun c => by_contra fun n => c.ne (h.valuation_unit_eq_one (x.isUnit_of_coeff_zero_ne_zero n)), fun c => (h.le c).trans_lt inv_prime_lt_one2⟩
theorem LaurentPoly.int [Algebra (𝕎 k) Ω] [IsFractionRing (𝕎 k) Ω] (h : LaurentPoly p ν (algebraMap (𝕎 k) Ω)) {a : Ω} (c : ν a ≤ 1) :
    ∃ x, algebraMap (𝕎 k) Ω x = a := by
  have := WittVector.isDiscreteValuationRing (p := p) (k := k)
  rcases ValuationRing.isInteger_or_isInteger (𝕎 k) a with ⟨x, e⟩ | ⟨x, e⟩
  · exact ⟨x, e⟩
  obtain rfl | n := eq_or_ne a 0
  · exact ⟨0, map_zero _⟩
  obtain ⟨y, w⟩ := (x.isUnit_of_coeff_zero_ne_zero (mt (h.lowerTail x).2 (not_lt.2 (by
    rw [e, map_inv₀]; exact (one_le_inv₀ (ν.pos n)).2 c)))).exists_right_inv
  exact ⟨y, (eq_inv_of_mul_eq_one_right (by rw [← e, ← map_mul, w, map_one])).trans (inv_inv a)⟩
theorem exists_isometric_fraction_extension {A : Type} [CommRing A] [IsDomain A] [Algebra A Ω] [IsFractionRing A Ω] (ν : AbsoluteValue Ω ℝ)
    (ν' : AbsoluteValue Ω' ℝ) (g : A →+* Ω') (h : ∀ a, ν' (g a) = ν (algebraMap A Ω a)) :
    ∃ f : Ω →+* Ω', (∀ a, f (algebraMap A Ω a) = g a) ∧ ∀ x, ν' (f x) = ν x := by
  have i : Injective g := (injective_iff_map_eq_zero g).2 fun a c => (IsFractionRing.to_map_eq_zero_iff (K := Ω)).1
    (ν.eq_zero.1 ((h a).symm.trans (ν'.eq_zero.2 c)))
  refine ⟨IsFractionRing.lift i, IsFractionRing.lift_algebraMap i, fun x => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  simp only [map_div₀, IsFractionRing.lift_algebraMap, h]
variable {S : Type} [CommRing S] {ι : S →+* Ω} {K : Subfield Ω} (i : Injective ι) (h1 : ν p = (p : ℝ)⁻¹)
  (h : ∀ a, (∃ x, ι x = a) ↔ a ∈ K ∧ ν a ≤ 1)
include i h1 h
theorem pow_dvd_iff_abs_le (n : ℕ) (z : S) : (p : S) ^ n ∣ z ↔ ν (ι z) ≤ (p : ℝ)⁻¹ ^ n := by
  have e : ν (ι (p ^ n)) = (p : ℝ)⁻¹ ^ n := by rw [map_pow, map_pow, map_natCast ι, h1]
  refine ⟨fun ⟨w, c⟩ => ?_, fun c => ?_⟩
  · rw [c, map_mul, map_mul, e]
    exact mul_le_of_le_one_right (inv_prime_pow_pos n).le ((h _).1 ⟨w, rfl⟩).2
  obtain ⟨w, d⟩ := (h (ι z / ι (p ^ n))).2 ⟨div_mem ((h _).1 ⟨_, rfl⟩).1 ((h _).1 ⟨_, rfl⟩).1, by
    rw [map_div₀, e]; exact div_le_one_of_le₀ c (inv_prime_pow_pos n).le⟩
  exact ⟨w, i (by rw [map_mul, d, mul_div_cancel₀ _ (ν.ne_zero_iff.1 (e.trans_ne (inv_prime_pow_pos n).ne'))])⟩
theorem smodEq_iff_norm_le (n : ℕ) (x y : S) : x ≡ y [SMOD (Ideal.span {(p : S)} ^ n • ⊤ : Submodule S S)] ↔ ν (ι x - ι y) ≤ (p : ℝ)⁻¹ ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_sub, pow_dvd_iff_abs_le i h1 h]
theorem isAdicComplete_of_complete (add7 : IsNonarchimedean ν) (torsion_bound_of_projection_inputs : ∀ x : ℕ → Ω, (∀ i, x i ∈ K) → Tendsto (fun i => ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a ∈ K, Tendsto (fun i => ν (x i - a)) atTop (𝓝 0)) : IsAdicComplete (Ideal.span {(p : S)}) S where
  haus' x c := i (sub_eq_zero.1 (ν.eq_zero.1 ((ge_of_tendsto' tendsto_inv_prime_pow fun n => (smodEq_iff_norm_le i h1 h n _ _).1 (c n)).antisymm (ν.nonneg _))))
  prec' f c := by
    have s := smodEq_iff_norm_le i h1 h
    obtain ⟨a, a1, a2⟩ := torsion_bound_of_projection_inputs (fun n => ι (f n)) (fun n => ((h _).1 ⟨_, rfl⟩).1)
      (squeeze_zero (fun _ => ν.nonneg _) (fun n => (s n _ _).1 (c n.le_succ).symm) tendsto_inv_prime_pow)
    have b : ∀ z n, (∀ m, n ≤ m → ν (z - ι (f m)) ≤ (p : ℝ)⁻¹ ^ n) → ν (z - a) ≤ (p : ℝ)⁻¹ ^ n := fun z n d => by
      obtain ⟨m, m1, hmLt⟩ := ((eventually_ge_atTop n).and (a2.eventually_lt_const (inv_prime_pow_pos (p := p) n))).exists
      rw [← sub_add_sub_cancel z (ι (f m)) a]
      exact (add7 _ _).trans (max_le (d m m1) hmLt.le)
    obtain ⟨L, rfl⟩ := (h a).2 ⟨a1, by simpa using b 0 0 fun m _ => by simpa using ((h _).1 ⟨f m, rfl⟩).2⟩
    exact ⟨L, fun n => (s n _ _).2 (b _ n fun m l => (s n _ _).1 (c l))⟩
end
theorem exists_witt_surjection {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p : A)}) A] (r : A →+* k) (hr : Surjective r)
    (h : ∀ a, r a = 0 ↔ (p : A) ∣ a) : ∃ θ : 𝕎 k →+* A, Surjective θ ∧ ∀ x, r (θ x) = x.coeff 0 := by
  have : Fact ¬ IsUnit (p : A) := ⟨fun u => (u.map r).ne_zero ((h _).2 dvd_rfl)⟩
  obtain ⟨φ, e⟩ : ∃ φ : k →+* ModP A p, ∀ a, φ (r a) = Ideal.Quotient.mk _ a := ⟨_, RingHom.liftOfSurjective_comp_apply r hr
    ⟨Ideal.Quotient.mk _, fun a c => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ((h a).1 c))⟩⟩
  obtain ⟨θ, t⟩ : ∃ θ : 𝕎 k →+* A, ∀ x, Ideal.Quotient.mk (Ideal.span {(p : A)}) (θ x) = φ (x.coeff 0) :=
    ⟨(WittVector.fontaineTheta A p).comp (WittVector.map (show k →+* PreTilt A p from Perfection.lift p k (ModP A p) φ)),
      fun x => WittVector.mk_fontaineTheta _⟩
  have m : Ideal.map θ (Ideal.span {(p : 𝕎 k)}) = Ideal.span {(p : A)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsHausdorff ((Ideal.span {(p : 𝕎 k)}).map θ) A := by rw [m]; infer_instance
  refine ⟨θ, surjective_of_mk_map_comp_surjective (I := Ideal.span {(p : 𝕎 k)}) θ fun b => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨WittVector.teichmuller p (r a), Ideal.Quotient.eq.2 (m.ge (Ideal.Quotient.eq.1 ((t _).trans (e a))))⟩
  obtain ⟨a, c⟩ := hr (x.coeff 0)
  rw [← c, ← sub_eq_zero, ← map_sub, h, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, t, ← c, e]
theorem completeSpace_of_witt_fraction_field {K : Type} [NormedField K] [Algebra (𝕎 k) K] [IsFractionRing (𝕎 k) K] (h : LaurentPoly p (normAbsoluteValue K) (algebraMap (𝕎 k) K)) :
    CompleteSpace K := by
  have s := smodEq_iff_norm_le (K := ⊤) h.inj h.1 fun a => ⟨fun ⟨x, e⟩ => ⟨trivial, e ▸ h.2 x⟩, fun c => h.int c.2⟩
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (p : ℝ)⁻¹ ^ n) inv_prime_pow_pos fun u c => ?_
  simp only [dist_eq_norm] at c
  choose y hy using fun n => h.int (a := u n - u 0) ((c 0 n 0 n.zero_le le_rfl).le.trans_eq (pow_zero _))
  obtain ⟨L, e⟩ := IsPrecomplete.prec (I := Ideal.span {(p : 𝕎 k)}) inferInstance (f := y) fun {m n} l => (s m _ _).2 (by
    rw [hy, hy, sub_sub_sub_cancel_right]; exact (c m m n le_rfl l).le)
  refine ⟨u 0 + algebraMap _ K L, tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_inv_prime_pow (p := p)))⟩
  rw [← sub_sub, ← hy]
  exact (s n _ _).1 (e n)
variable (p k) in
theorem exists_complete_fraction_field : ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
    (_ : Algebra (𝕎 k) K) (_ : IsFractionRing (𝕎 k) K), LaurentPoly p (normAbsoluteValue K) (algebraMap (𝕎 k) K) := by
  have := WittVector.isDiscreteValuationRing (p := p) (k := k)
  have i := WittVector.irreducible p (k := k)
  have b : (1 : ℝ≥0) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨v, hvIdeal⟩ : ∃ v : IsDedekindDomain.HeightOneSpectrum (𝕎 k), v.asIdeal = Ideal.span {(p : 𝕎 k)} :=
    ⟨⟨_, (Ideal.span_singleton_prime i.ne_zero).2 i.prime, mt Ideal.span_singleton_eq_bot.1 i.ne_zero⟩, rfl⟩
  obtain ⟨ν, add7, h⟩ : ∃ ν : AbsoluteValue (FractionRing (𝕎 k)) ℝ, IsNonarchimedean ν ∧ LaurentPoly p ν (algebraMap (𝕎 k) _) := by
    refine ⟨v.adicAbv b, v.isNonarchimedean_adicAbv b, ?_, v.adicAbv_coe_le_one b⟩
    rw [← map_natCast (algebraMap (𝕎 k) (FractionRing (𝕎 k))), v.adicAbv_of_algebraMap]
    change ((WithZeroMulInt.toNNReal (ne_zero_of_lt b) (v.intValuation p) : ℝ≥0) : ℝ) = _
    rw [v.intValuation_singleton i.ne_zero hvIdeal, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    change (((p : ℝ≥0) ^ (-1 : ℤ) : ℝ≥0) : ℝ) = _
    simp
  let _ := ν.toNormedField
  exact ⟨FractionRing (𝕎 k), ⟨⟨(p : FractionRing (𝕎 k))⁻¹, (Nat.one_lt_cast.2 hp.out.one_lt).trans_eq
    ((map_inv₀ ν _).trans ((congrArg _ h.1).trans (inv_inv _))).symm⟩⟩,
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm add7, completeSpace_of_witt_fraction_field h, inferInstance, inferInstance, h⟩
theorem upper_companion [IsAlgClosed k] {C : Type} [NormedField C] [IsUltrametricDist C] {θ : 𝕎 k →+* C} (h : LaurentPoly p (normAbsoluteValue C) θ) {q : (𝕎 k)[X]}
    (m : q.Monic) {a : C} (e : q.eval₂ θ a = 0) (c : ‖a‖ ≤ 1) : ∃ x, ‖θ x - a‖ < 1 := by
  obtain ⟨P, pr, hP⟩ : ∃ P : Ideal (valuationIntegers2 C), P.IsPrime ∧ ∀ a, a ∈ P ↔ ‖a.1‖ < 1 :=
    ⟨_, residueIdeal_isPrime (valuationIntegers2 C).subtype fun a => a.2, fun _ => Iff.rfl⟩
  obtain ⟨θ', rfl⟩ : ∃ θ' : 𝕎 k →+* valuationIntegers2 C, (valuationIntegers2 C).subtype.comp θ' = θ := ⟨θ.codRestrict _ h.2, rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a' : valuationIntegers2 C, a'.1 = a := ⟨⟨a, c⟩, rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : k →+* valuationIntegers2 C ⧸ P, ∀ x, ι (WittVector.constantCoeff x) = (Ideal.Quotient.mk P).comp θ' x :=
    ⟨_, RingHom.liftOfSurjective_comp_apply WittVector.constantCoeff (fun b => ⟨WittVector.teichmuller p b, rfl⟩)
      ⟨(Ideal.Quotient.mk P).comp θ', fun x d => Ideal.Quotient.eq_zero_iff_mem.2 ((hP _).2 ((h.lowerTail x).2 d))⟩⟩
  replace hι : ι.comp WittVector.constantCoeff = (Ideal.Quotient.mk P).comp θ' := RingHom.ext hι
  obtain ⟨b, w⟩ := (IsAlgClosed.splits (q.map WittVector.constantCoeff)).mem_range_of_isRoot (m.map _).ne_zero (i := ι)
    (x := Ideal.Quotient.mk P a) (by
      rw [IsRoot, Polynomial.map_map, eval_map, hι, ← hom_eval₂,
        show q.eval₂ θ' a = 0 from Subtype.ext ((hom_eval₂ q θ' (valuationIntegers2 C).subtype a).trans e), map_zero])
  exact ⟨WittVector.teichmuller p b, (hP _).1 (Ideal.Quotient.eq.1 ((RingHom.congr_fun hι _).symm.trans w))⟩

end PureShimura2.AdicBranch.U
