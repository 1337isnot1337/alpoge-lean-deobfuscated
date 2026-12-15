/- Reading edition
Builds field places from primes with parameter factorizations, proves parameter
non-zero-divisor lemmas using a derivation with D t = 1, descends derivations to
quotients, and inductively constructs places on regular local rings.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace regular_local_place_exists

def IsPlaceHom {K F : Type} [Field K] [CommRing F] (A : Subring K) (φ : A →+* F) : Prop :=
  ∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0

theorem comp {K K' F : Type} [Field K] [Field K'] [Field F] (V : Subring K) (ψ : V →+* K')
    (hV : IsPlaceHom V ψ) (A' : Subring K') (φ' : A' →+* F) (hA' : IsPlaceHom A' φ') :
    ∃ (A : Subring K) (φ : A →+* F), IsPlaceHom A φ ∧
      ∀ (x : K) (hx : x ∈ V) (hy : ψ ⟨x, hx⟩ ∈ A'), ∃ h : x ∈ A, φ ⟨x, h⟩ = φ' ⟨_, hy⟩ := by
  have cg : ∀ (u v : K') (hu : u ∈ A') (hWitness : v ∈ A'), u = v →
      φ' ⟨u, hu⟩ = φ' ⟨v, hWitness⟩ := by
    rintro u v hu hWitness rfl; rfl
  let A : Subring K :=
    { carrier := {x | ∃ h : x ∈ V, ψ ⟨x, h⟩ ∈ A'}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨V.mul_mem ha hb, ?_⟩
        have e : ψ ⟨a * b, V.mul_mem ha hb⟩ = ψ ⟨a, ha⟩ * ψ ⟨b, hb⟩ :=
          map_mul ψ ⟨a, ha⟩ ⟨b, hb⟩
        rw [e]; exact A'.mul_mem ha' hb'
      one_mem' := by
        refine ⟨V.one_mem, ?_⟩
        have e : ψ ⟨1, V.one_mem⟩ = 1 := map_one ψ
        rw [e]; exact A'.one_mem
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨V.add_mem ha hb, ?_⟩
        have e : ψ ⟨a + b, V.add_mem ha hb⟩ = ψ ⟨a, ha⟩ + ψ ⟨b, hb⟩ :=
          map_add ψ ⟨a, ha⟩ ⟨b, hb⟩
        rw [e]; exact A'.add_mem ha' hb'
      zero_mem' := by
        refine ⟨V.zero_mem, ?_⟩
        have e : ψ ⟨0, V.zero_mem⟩ = 0 := map_zero ψ
        rw [e]; exact A'.zero_mem
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨V.neg_mem ha, ?_⟩
        have e : ψ ⟨-a, V.neg_mem ha⟩ = -ψ ⟨a, ha⟩ := map_neg ψ ⟨a, ha⟩
        rw [e]; exact A'.neg_mem ha' }
  have hALeV : A ≤ V := fun x hx => hx.1
  have hmem : ∀ x : A, ψ.comp (Subring.inclusion hALeV) x ∈ A' := fun x => x.2.2
  let φ : A →+* F := φ'.comp ((ψ.comp (Subring.inclusion hALeV)).codRestrict A' hmem)
  have hφ : ∀ (x : K) (h : x ∈ A), φ ⟨x, h⟩ = φ' ⟨ψ ⟨x, h.1⟩, h.2⟩ :=
    fun _ _ => rfl
  refine ⟨A, φ, fun a => ?_, fun x hx hy => ⟨⟨hx, hy⟩, rfl⟩⟩
  rcases hV a with ha | ⟨hinv, h0⟩
  · by_cases hψ : ψ ⟨a, ha⟩ ∈ A'
    · exact Or.inl ⟨ha, hψ⟩
    rcases hA' (ψ ⟨a, ha⟩) with h | ⟨h1, h2⟩
    · exact absurd h hψ
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hψ ((map_zero ψ : ψ 0 = 0) ▸ A'.zero_mem)
    rcases hV a⁻¹ with hi | ⟨hii, hPsiInv2⟩
    · have e : ψ ⟨a⁻¹, hi⟩ = (ψ ⟨a, ha⟩)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        have e2 : ψ ⟨a⁻¹ * a, V.mul_mem hi ha⟩ = ψ ⟨a⁻¹, hi⟩ * ψ ⟨a, ha⟩ :=
          map_mul ψ ⟨a⁻¹, hi⟩ ⟨a, ha⟩
        rw [← e2]
        have hRewrite33 : (⟨a⁻¹ * a, V.mul_mem hi ha⟩ : V) = 1 := Subtype.ext (inv_mul_cancel₀ ha0)
        rw [hRewrite33, map_one]
      have hInvMem51 : a⁻¹ ∈ A := ⟨hi, e ▸ h1⟩
      refine Or.inr ⟨hInvMem51, ?_⟩
      rw [hφ, ← h2]
      exact cg _ _ _ _ e
    · exfalso
      apply hψ
      have e : ψ ⟨a, ha⟩ = 0 := by
        rw [← hPsiInv2]
        have hInvEq : (⟨a, ha⟩ : V) = ⟨a⁻¹⁻¹, hii⟩ := Subtype.ext (inv_inv a).symm
        rw [hInvEq]
      rw [e]; exact A'.zero_mem
  · have hInvMem51 : a⁻¹ ∈ A := ⟨hinv, h0 ▸ A'.zero_mem⟩
    refine Or.inr ⟨hInvMem51, ?_⟩
    rw [hφ, ← map_zero φ']
    exact cg _ _ _ _ h0

theorem field_place_of_prime_decomposition {R K K' : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field K'] (P : Ideal R) [hP : P.IsPrime] (f : R →+* K')
    (hf : ∀ a, f a = 0 ↔ a ∈ P) (t : R) (ht : t ∈ P)
    (hFactorPow : ∀ a, a ≠ 0 → ∃ r a', a = t ^ r * a' ∧ a' ∉ P) :
    ∃ (V : Subring K) (ψ : V →+* K'), IsPlaceHom V ψ ∧
      ∀ a : R, ∃ h : algebraMap R K a ∈ V, ψ ⟨_, h⟩ = f a := by
  classical
  have hinj := IsFractionRing.injective R K
  have hMapNeZero4 : ∀ b, b ∉ P → algebraMap R K b ≠ 0 := fun b hb h => hb (by
    rw [(map_eq_zero_iff _ hinj).1 h]; exact P.zero_mem)
  have hfb : ∀ b, b ∉ P → f b ≠ 0 := fun b hb h => hb ((hf b).1 h)
  have h1 : (1 : R) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
  have hmul : ∀ b d, b ∉ P → d ∉ P → b * d ∉ P := fun b d hb hd h => by
    rcases hP.mem_or_mem h with h | h
    exacts [hb h, hd h]
  let V : Subring K :=
    { carrier := {x | ∃ a b, b ∉ P ∧ x * algebraMap R K b = algebraMap R K a}
      mul_mem' := by
        rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
        refine ⟨a * c, b * d, hmul b d hb hd, ?_⟩
        rw [map_mul, map_mul, ← hx, ← hy]; ring
      one_mem' := ⟨1, 1, h1, by simp⟩
      add_mem' := by
        rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
        refine ⟨a * d + c * b, b * d, hmul b d hb hd, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]; ring
      zero_mem' := ⟨0, 1, h1, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, hb, hx⟩
        exact ⟨-a, b, hb, by rw [map_neg, ← hx]; ring⟩ }
  have hV : ∀ x : V, ∃ a b, b ∉ P ∧ (x : K) * algebraMap R K b = algebraMap R K a :=
    fun x => x.2
  choose num den hden hnum using hV
  have key : ∀ (x : V) a b, b ∉ P → (x : K) * algebraMap R K b = algebraMap R K a →
      f (num x) / f (den x) = f a / f b := by
    intro x a b hb hx
    have e : num x * b = a * den x := by
      apply hinj
      rw [map_mul, map_mul, ← hx, ← hnum x]; ring
    rw [div_eq_div_iff (hfb _ (hden x)) (hfb _ hb), ← map_mul, ← map_mul, e]
  let ψ : V →+* K' :=
    { toFun := fun x => f (num x) / f (den x)
      map_one' := by
        show f (num 1) / f (den 1) = 1
        rw [key 1 1 1 h1 (by simp), map_one, div_one]
      map_mul' := fun x y => by
        show f (num (x * y)) / f (den (x * y)) = f (num x) / f (den x) * (f (num y) / f (den y))
        rw [key (x * y) (num x * num y) (den x * den y) (hmul _ _ (hden x) (hden y))
          (by rw [Subring.coe_mul, map_mul, map_mul, ← hnum x, ← hnum y]; ring),
          map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        show f (num 0) / f (den 0) = 0
        rw [key 0 0 1 h1 (by simp), map_zero, zero_div]
      map_add' := fun x y => by
        show f (num (x + y)) / f (den (x + y)) = f (num x) / f (den x) + f (num y) / f (den y)
        rw [key (x + y) (num x * den y + num y * den x) (den x * den y)
          (hmul _ _ (hden x) (hden y))
          (by
            rw [Subring.coe_add, map_add, map_mul, map_mul, map_mul, ← hnum x, ← hnum y]; ring),
          div_add_div _ _ (hfb _ (hden x)) (hfb _ (hden y)), map_add, map_mul, map_mul, map_mul]
        ring }
  have hψ : ∀ (x : K) (hx : x ∈ V) a b, b ∉ P → x * algebraMap R K b = algebraMap R K a →
      ψ ⟨x, hx⟩ = f a / f b := fun x hx a b hb h => key ⟨x, hx⟩ a b hb h
  have hft : f t = 0 := (hf t).2 ht
  refine ⟨V, ψ, fun z => ?_, fun a => ⟨⟨a, 1, h1, by simp⟩, ?_⟩⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hBNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
    by_cases ha : a = 0
    · left; rw [ha, map_zero, zero_div]; exact V.zero_mem
    obtain ⟨r, a', rfl, ha'⟩ := hFactorPow a ha
    obtain ⟨s, b', rfl, hb'⟩ := hFactorPow b hBNeZero
    have hA : algebraMap R K (t ^ r * a') ≠ 0 := (map_ne_zero_iff _ hinj).2 ha
    have hB : algebraMap R K (t ^ s * b') ≠ 0 := (map_ne_zero_iff _ hinj).2 hBNeZero
    rw [map_mul, map_pow] at hA hB
    have hTs : algebraMap R K t ^ s ≠ 0 := left_ne_zero_of_mul hB
    have hPowNeZero : algebraMap R K t ^ r ≠ 0 := left_ne_zero_of_mul hA
    have hBaseB := hMapNeZero4 b' hb'
    have hBaseA := hMapNeZero4 a' ha'
    rcases le_or_gt s r with h | h
    · left
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨t ^ k * a', b', hb', ?_⟩
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, pow_add]
      field_simp
    · right
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
      have hk : k ≠ 0 := by omega
      have hx : (algebraMap R K (t ^ r * a') / algebraMap R K (t ^ (r + k) * b'))⁻¹ *
          algebraMap R K a' = algebraMap R K (t ^ k * b') := by
        rw [inv_div, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, pow_add]
        field_simp
      have hInvMem : (algebraMap R K (t ^ r * a') / algebraMap R K (t ^ (r + k) * b'))⁻¹ ∈ V :=
        ⟨t ^ k * b', a', ha', hx⟩
      refine ⟨hInvMem, ?_⟩
      rw [hψ _ hInvMem (t ^ k * b') a' ha' hx, map_mul, map_pow, hft, zero_pow hk, zero_mul, zero_div]
  · rw [hψ _ _ a 1 h1 (by simp), map_one, div_one]

theorem iterate_derivation_mul_of_eq_one {F R : Type} [Field F] [CommRing R] [Algebra F R] (D : Derivation F R R)
    (t c : R) (ht : D t = 1) (k : ℕ) :
    (⇑D)^[k + 1] (t * c) = t * (⇑D)^[k + 1] c + (k + 1 : ℕ) • (⇑D)^[k] c := by
  induction k with
  | zero =>
    simp [Derivation.leibniz, ht]
  | succ k ih =>
    have e1 : (⇑D)^[k + 1 + 1] (t * c) = D ((⇑D)^[k + 1] (t * c)) :=
      Function.iterate_succ_apply' _ _ _
    have e2 : (⇑D)^[k + 1 + 1] c = D ((⇑D)^[k + 1] c) := Function.iterate_succ_apply' _ _ _
    have hRewrite33 : (⇑D)^[k + 1] c = D ((⇑D)^[k] c) := Function.iterate_succ_apply' _ _ _
    rw [e1, ih, e2, map_add, Derivation.leibniz, ht, map_nsmul, ← hRewrite33, nsmul_eq_mul, nsmul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    push_cast
    ring

theorem eq_zero_of_mul_parameter_eq_zero {F R : Type} [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra F R] (D : Derivation F R R) (t : R) (ht : D t = 1)
    (htop : Ideal.span {t} ≠ ⊤) (c : R) (hc : t * c = 0) : c = 0 := by
  have step : ∀ k, (⇑D)^[k] c =
      t * (algebraMap F R (-((k + 1 : ℕ) : F)⁻¹) * (⇑D)^[k + 1] c) := by
    intro k
    have h := iterate_derivation_mul_of_eq_one D t c ht k
    rw [hc, Function.iterate_fixed (map_zero D), nsmul_eq_mul,
      ← map_natCast (algebraMap F R)] at h
    have hk : ((k + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    have e : algebraMap F R ((k + 1 : ℕ) : F)⁻¹ * algebraMap F R ((k + 1 : ℕ) : F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hk, map_one]
    rw [map_neg]
    linear_combination (-algebraMap F R ((k + 1 : ℕ) : F)⁻¹) * h + (-(⇑D)^[k] c) * e
  have hmem : ∀ j k, (⇑D)^[k] c ∈ Ideal.span {t} ^ j := by
    intro j
    induction j with
    | zero => intro k; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ j ih =>
      intro k
      rw [step k, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) (Ideal.mul_mem_left _ _ (ih _))
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ htop, Ideal.mem_iInf]
  exact fun j => hmem j 0

theorem eq_zero_of_pow_mul_eq_zero {F R : Type} [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Algebra F R] (D : Derivation F R R) (t : R) (ht : D t = 1)
    (htop : Ideal.span {t} ≠ ⊤) (r : ℕ) : ∀ c : R, t ^ r * c = 0 → c = 0 := by
  induction r with
  | zero => intro c hc; rwa [pow_zero, one_mul] at hc
  | succ r ih =>
    intro c hc
    apply eq_zero_of_mul_parameter_eq_zero D t ht htop c
    apply ih
    rw [← mul_assoc, ← pow_succ, hc]

theorem exists_pow_mul_not_mem_span_singleton {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (t : R)
    (htop : Ideal.span {t} ≠ ⊤) (a : R) (ha : a ≠ 0) :
    ∃ r a', a = t ^ r * a' ∧ a' ∉ Ideal.span {t} := by
  classical
  have hex : ∃ k, a ∉ Ideal.span {t} ^ k := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply ha
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ htop, Ideal.mem_iInf]
    exact h
  have hk : a ∉ Ideal.span {t} ^ Nat.find hex := Nat.find_spec hex
  have hFindNeZero : Nat.find hex ≠ 0 := by
    intro h
    apply hk
    rw [h, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hr' : a ∈ Ideal.span {t} ^ r := not_not.1 (Nat.find_min hex (by omega))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hr'
  obtain ⟨a', ha'⟩ := hr'
  refine ⟨r, a', by rw [← ha', mul_comm], fun h => hk ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [hr, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨b, by rw [← ha']; ring⟩

def quotDerivFun {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (x : R ⧸ I) : R ⧸ I :=
  Ideal.Quotient.mk I (d (Ideal.Quotient.mk_surjective x).choose)

theorem quot_deriv_fun_mk {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (h : ∀ a ∈ I, d a ∈ I) (a : R) :
    quotDerivFun I d (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (d a) := by
  unfold quotDerivFun
  have hc := (Ideal.Quotient.mk_surjective (I := I) (Ideal.Quotient.mk I a)).choose_spec
  rw [Ideal.Quotient.eq] at hc ⊢
  rw [← map_sub]
  exact h _ hc

def quotDerivation {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (h : ∀ a ∈ I, d a ∈ I) : Derivation F (R ⧸ I) (R ⧸ I) :=
  Derivation.mk'
    { toFun := quotDerivFun I d
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_add, quot_deriv_fun_mk I d h, quot_deriv_fun_mk I d h, quot_deriv_fun_mk I d h, map_add, map_add]
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.id_apply, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul,
          quot_deriv_fun_mk I d h, quot_deriv_fun_mk I d h, ← Algebra.smul_def, d.map_smul, Algebra.smul_def,
          map_mul, Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def] }
    (fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change quotDerivFun I d (Ideal.Quotient.mk I a * Ideal.Quotient.mk I b) =
        Ideal.Quotient.mk I a • quotDerivFun I d (Ideal.Quotient.mk I b) +
          Ideal.Quotient.mk I b • quotDerivFun I d (Ideal.Quotient.mk I a)
      rw [← map_mul, quot_deriv_fun_mk I d h, quot_deriv_fun_mk I d h, quot_deriv_fun_mk I d h, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul])

theorem quot_derivation_mk {F R : Type} [Field F] [CommRing R] [Algebra F R] (I : Ideal R)
    (d : Derivation F R R) (h : ∀ a ∈ I, d a ∈ I) (a : R) :
    quotDerivation I d h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (d a) :=
  quot_deriv_fun_mk I d h a

end regular_local_place_exists

theorem regular_local_place_exists : RegularLocalPlaceExists := by
  intro n
  induction n with
  | zero =>
    intro F R _ _ _ _ _ ev t D h1 h2 h3
    have hinj : Function.Injective ev := by
      refine (injective_iff_map_eq_zero ev).2 fun a h => ?_
      have := (h2 a).1 h
      rwa [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at this
    have hdom : IsDomain R := hinj.isDomain ev.toRingHom
    refine ⟨hdom, fun K _ _ _ => ?_⟩
    let g : K →+* F := IsFractionRing.lift (g := ev.toRingHom) hinj
    refine ⟨⊤, g.comp (⊤ : Subring K).subtype, fun a => Or.inl trivial, fun a => ⟨trivial, ?_⟩⟩
    exact IsFractionRing.lift_algebraMap (g := ev.toRingHom) hinj a
  | succ n ih =>
    intro F R _ _ _ _ _ ev t D h1 h2 h3
    classical
    have hnt : Nontrivial R := nontrivial_of_ne 1 0 fun h => by
      have := congrArg ev h
      simp at this
    have hloc : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
      by_cases ha : ev a = 0
      · right; apply h1; simp [ha]
      · left; exact h1 a ha
    let P : Ideal R := Ideal.span {t 0}
    have hPLeSpan : P ≤ Ideal.span (Set.range t) :=
      Ideal.span_mono (Set.singleton_subset_iff.2 ⟨0, rfl⟩)
    have hEvalZero : ∀ a ∈ P, ev a = 0 := fun a ha => (h2 a).2 (hPLeSpan ha)
    have htop : P ≠ ⊤ := fun h => by
      have h1P : (1 : R) ∈ P := h ▸ Submodule.mem_top
      have := hEvalZero 1 h1P
      simp at this
    have hD0 : D 0 (t 0) = 1 := by simpa using h3 0 0
    have hRegular := regular_local_place_exists.eq_zero_of_pow_mul_eq_zero (D 0) (t 0) hD0 htop
    have hFactorPow := regular_local_place_exists.exists_pow_mul_not_mem_span_singleton (t 0) htop
    have hpres : ∀ i : Fin n, ∀ a ∈ P, D i.succ a ∈ P := by
      intro i a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have h0 : D i.succ (t 0) = 0 := by simpa [Fin.succ_ne_zero] using h3 i.succ 0
      rw [Derivation.leibniz, h0, smul_zero, zero_add, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    let evalQuot : R ⧸ P →ₐ[F] F := Ideal.Quotient.liftₐ P ev hEvalZero
    have hEvalMk : ∀ a, evalQuot (Ideal.Quotient.mk P a) = ev a := fun a => rfl
    let t' : Fin n → R ⧸ P := fun i => Ideal.Quotient.mk P (t i.succ)
    let D' : Fin n → Derivation F (R ⧸ P) (R ⧸ P) :=
      fun i => regular_local_place_exists.quotDerivation P (D i.succ) (hpres i)
    have hUnit : ∀ x, evalQuot x ≠ 0 → IsUnit x := by
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hEvalMk] at hx
      exact (h1 a hx).map (Ideal.Quotient.mk P)
    have hSpanMap : Ideal.span (Set.range t') =
        (Ideal.span (Set.range fun i : Fin n => t i.succ)).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    have hsup : Ideal.span (Set.range fun i : Fin n => t i.succ) ⊔ P =
        Ideal.span (Set.range t) := by
      refine le_antisymm (sup_le (Ideal.span_mono ?_) hPLeSpan) (Ideal.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩
      · rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        · exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
    have h2' : ∀ x, evalQuot x = 0 ↔ x ∈ Ideal.span (Set.range t') := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hEvalMk, hSpanMap, Ideal.mem_quotient_iff_mem_sup, hsup]
      exact h2 a
    have hDeriv : ∀ a i, D' a (t' i) = if a = i then 1 else 0 := by
      intro a i
      show regular_local_place_exists.quotDerivation P (D a.succ) (hpres a) (Ideal.Quotient.mk P (t i.succ)) = _
      rw [regular_local_place_exists.quot_derivation_mk, h3]
      by_cases hai : a = i
      · simp [hai]
      · simp [hai]
    obtain ⟨hLift, hExistsModel⟩ := ih F (R ⧸ P) evalQuot t' D' hUnit h2' hDeriv
    have hPprime : P.IsPrime := (Ideal.Quotient.isDomain_iff_prime P).1 hLift
    have hdom : IsDomain R := by
      have : NoZeroDivisors R := ⟨fun {a b} hab => by
        by_cases ha0 : a = 0
        · exact Or.inl ha0
        by_cases hMapNeZero4 : b = 0
        · exact Or.inr hMapNeZero4
        exfalso
        obtain ⟨r, a', rfl, ha'⟩ := hFactorPow a ha0
        obtain ⟨s, b', rfl, hb'⟩ := hFactorPow b hMapNeZero4
        have e : t 0 ^ (r + s) * (a' * b') = 0 := by rw [← hab]; ring
        have e' := hRegular (r + s) _ e
        rcases hPprime.mem_or_mem (show a' * b' ∈ P from e' ▸ P.zero_mem) with h | h
        exacts [ha' h, hb' h]⟩
      exact NoZeroDivisors.to_isDomain R
    refine ⟨hdom, fun K _ _ _ => ?_⟩
    obtain ⟨A', φ', hA', hc'⟩ := hExistsModel (FractionRing (R ⧸ P))
    let f : R →+* FractionRing (R ⧸ P) :=
      (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P)
    have hf : ∀ a, f a = 0 ↔ a ∈ P := by
      intro a
      rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
        Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨V, ψ, hV, hψ⟩ := regular_local_place_exists.field_place_of_prime_decomposition (K := K) P f hf (t 0)
      (Ideal.mem_span_singleton_self _) hFactorPow
    obtain ⟨A, φ, hA, hφ⟩ := regular_local_place_exists.comp V ψ hV A' φ' hA'
    refine ⟨A, φ, hA, fun a => ?_⟩
    obtain ⟨h, hSpec⟩ := hψ a
    obtain ⟨h', hφ'⟩ := hc' (Ideal.Quotient.mk P a)
    have hy : ψ ⟨_, h⟩ ∈ A' := by rw [hSpec]; exact h'
    obtain ⟨h'', e⟩ := hφ _ h hy
    refine ⟨h'', ?_⟩
    rw [e, ← hEvalMk a, ← hφ']
    have cg : ∀ (u v : FractionRing (R ⧸ P)) (hu : u ∈ A') (hWitness : v ∈ A'), u = v →
        φ' ⟨u, hu⟩ = φ' ⟨v, hWitness⟩ := by
      rintro u v hu hWitness rfl; rfl
    exact cg _ _ _ _ hSpec

end ArithmeticCore.PluriformRegularity
