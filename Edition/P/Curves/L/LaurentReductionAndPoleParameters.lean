/- Reading edition
Constructs a valuation subring and residue field from coefficientwise Laurent series
reduction, then combines smoothness and pole order hypotheses to obtain a reducible pole
parameter.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace PoleDataFromPoleOrder
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K] {j : K →ₐ[F] F⸨X⸩} {g : ℕ}
  {w : AbsoluteValue F ℝ} {ι : regularOff2 j →ₐ[F] F⸨X⸩} {μ : F}

theorem iota_smul (c : F) (a : regularOff2 j) : ι (c • a) = c • ι a := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, MilnorWood2.Genus2.smul_eq_algebraMap_mul]

theorem exists_integral_monic_pole_of_mem_icc (h : IsSmoothFormDisk g w ι μ) {k : ℕ} (hk : k ∈ Set.Icc (2 * g) (4 * g)) :
    ∃ a : regularOff2 j, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 ∧
      ∀ n, w ((ι a).coeff n) ≤ 1 := by
  have key : ∀ f ∈ Submodule.span F (Set.range ι), ∃ a, ι a = f := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, map_zero ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ι a b⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨c • a, iota_smul c a⟩
  obtain ⟨f, hf, ord, lead, int⟩ := h.2.2 k hk
  obtain ⟨a, rfl⟩ := key f hf
  exact ⟨a, ord, lead, int⟩

theorem exists_monic_pole_mem_of_two_mul_le (hg : 0 < g) (h : IsSmoothFormDisk g w ι μ) {O : ValuationSubring F}
    (B : Subalgebra O.toSubring (regularOff2 j)) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) :
    ∀ k : ℕ, 2 * g ≤ k → ∃ a ∈ B, (ι a).order = -(k : ℤ) ∧ (ι a).leadingCoeff = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk' : k ≤ 4 * g
    · obtain ⟨a, ord, lead, int⟩ := exists_integral_monic_pole_of_mem_icc h ⟨hk, hk'⟩
      exact ⟨a, (hB a).2 int, ord, lead⟩
    · obtain ⟨a, ha, ord, lead⟩ := ih (k - 2 * g) (by omega) (by omega)
      obtain ⟨b, hBSpec8, hBBound4, int⟩ := exists_integral_monic_pole_of_mem_icc h (k := 2 * g) ⟨le_rfl, by omega⟩
      refine ⟨a * b, B.mul_mem ha ((hB b).2 int), ?_, ?_⟩
      · rw [map_mul,
          HahnSeries.order_mul_of_ne_zero (by rw [lead, hBBound4, one_mul]; exact one_ne_zero),
          ord, hBSpec8]
        omega
      · rw [map_mul, HahnSeries.leadingCoeff_mul, lead, hBBound4, one_mul]

theorem inv_smul_mem_of_coeff_le {O : ValuationSubring F} (B : Subalgebra O.toSubring (regularOff2 j))
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (c : F) (b : regularOff2 j)
    (hb : ∀ m, w ((ι b).coeff m) ≤ w c) : c⁻¹ • b ∈ B := by
  rw [hB]
  intro m
  rw [iota_smul, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  exact inv_mul_le_one_of_le₀ (hb m) (w.nonneg c)

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}

def laurentSeriesMap {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem laurent_map_injective {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (h : Function.Injective ρ) : Function.Injective (laurentSeriesMap ρ) := fun x y e => by
  ext n
  exact h (congrArg (fun z : S⸨X⸩ => z.coeff n) e)

def lift (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) (b : B) :
    O⸨X⸩ where
  coeff n := ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩
  isPWO_support' := (ι b.1).isPWO_support.mono fun _ hn h0 => hn (Subtype.ext h0)

variable (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem map_subtype_lift (b : B) : laurentSeriesMap O.subtype (lift hO hB b) = ι b.1 := by
  ext n
  rfl

def liftRingHom2 : B →+* O⸨X⸩ where
  toFun := lift hO hB
  map_one' := laurent_map_injective O.subtype Subtype.val_injective (by
    rw [map_subtype_lift, map_one]; exact map_one ι)
  map_mul' a b := laurent_map_injective O.subtype Subtype.val_injective (by
    rw [map_mul, map_subtype_lift, map_subtype_lift, map_subtype_lift]; exact map_mul ι a.1 b.1)
  map_zero' := laurent_map_injective O.subtype Subtype.val_injective (by
    rw [map_subtype_lift, map_zero]; exact map_zero ι)
  map_add' a b := laurent_map_injective O.subtype Subtype.val_injective (by
    rw [map_add, map_subtype_lift, map_subtype_lift, map_subtype_lift]; exact map_add ι a.1 b.1)

def reduce2 : B →+* (IsLocalRing.ResidueField O)⸨X⸩ :=
  (laurentSeriesMap (IsLocalRing.residue O)).comp (liftRingHom2 hO hB)

include hO hB in
theorem reduction_coeff (b : B) (n : ℤ) :
    (reduce2 hO hB b).coeff n = IsLocalRing.residue O ⟨(ι b.1).coeff n, (hO _).2 ((hB b.1).1 b.2 n)⟩ :=
  rfl

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO in
theorem mem_maximalIdeal_iff_value_lt_one (x : O) : x ∈ IsLocalRing.maximalIdeal O ↔ w x.1 < 1 := by
  have hx : w x.1 ≤ 1 := (hO _).1 x.2
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have h0 : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
    have hi : x.1⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, e, inv_one])
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : O) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro h ⟨u, hu⟩
    have e : w (u : O).1 * w (u⁻¹ : Oˣ).1.1 = 1 := by
      rw [← map_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact w.map_one
    have h1 : w (u⁻¹ : Oˣ).1.1 ≤ 1 := (hO _).1 (u⁻¹ : Oˣ).1.2
    rw [hu] at e
    have h2 : w x.1 * w (u⁻¹ : Oˣ).1.1 < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (w.nonneg _) h1) h
    exact (ne_of_lt h2) e

include hO hB in
theorem reduce_eq_zero_iff2 (b : B) : reduce2 hO hB b = 0 ↔ ∀ n, w ((ι b.1).coeff n) < 1 := by
  constructor
  · intro h n
    have := congrArg (fun z : (IsLocalRing.ResidueField O)⸨X⸩ => z.coeff n) h
    simp only [reduction_coeff, HahnSeries.coeff_zero] at this
    exact (mem_maximalIdeal_iff_value_lt_one hO _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  · intro h
    ext n
    rw [reduction_coeff, HahnSeries.coeff_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((mem_maximalIdeal_iff_value_lt_one hO _).2 (h n))

include hB in
theorem smul_mem_of_valuation_le_one (c : F) (hc : w c ≤ 1) {b : regularOff2 j} (hb : b ∈ B) : c • b ∈ B := by
  rw [hB] at hb ⊢
  intro m
  rw [iota_smul, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (w.nonneg _) hc).trans (hb m)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
include hO in
theorem value_irreducible_lt_one (hϖ : Irreducible ϖ) : w ϖ.1 < 1 :=
  (mem_maximalIdeal_iff_value_lt_one hO ϖ).1 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)

include hO hB in
theorem inv_uniformizer_smul_mem_of_red_zero (hϖ : Irreducible ϖ) {b : regularOff2 j} (hb : b ∈ B)
    (h0 : reduce2 hO hB ⟨b, hb⟩ = 0) : (ϖ.1)⁻¹ • b ∈ B := by
  refine inv_smul_mem_of_coeff_le B hB _ b fun m => ?_
  have hm := (mem_maximalIdeal_iff_value_lt_one hO ⟨(ι b).coeff m, (hO _).2 ((hB b).1 hb m)⟩).2
    ((reduce_eq_zero_iff2 hO hB ⟨b, hb⟩).1 h0 m)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hm
  obtain ⟨y, hy⟩ := hm
  have e : (ι b).coeff m = y.1 * ϖ.1 := (congrArg Subtype.val hy).symm
  rw [e, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) ((hO _).1 y.2)

include hO hB in
theorem exists_uniformizer_pow_smul_mem (hϖ : Irreducible ϖ)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤) (a : regularOff2 j) :
    ∃ m : ℕ, (ϖ.1 ^ m) • a ∈ B := by
  have scale2 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (value_irreducible_lt_one hO hϖ).le
  have ha : a ∈ Submodule.span F (B : Set (regularOff2 j)) := hSpanTop19 ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
  | zero => exact ⟨0, by rw [smul_zero]; exact B.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    refine ⟨m + m', ?_⟩
    have e : ϖ.1 ^ (m + m') • (x + y) = ϖ.1 ^ m' • (ϖ.1 ^ m • x) + ϖ.1 ^ m • (ϖ.1 ^ m' • y) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m' m]
    rw [e]
    exact B.add_mem (smul_mem_of_valuation_le_one hB _ (scale2 _) hm) (smul_mem_of_valuation_le_one hB _ (scale2 _) hm')
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    by_cases hc : w c ≤ 1
    · refine ⟨m, ?_⟩
      rw [smul_comm]
      exact smul_mem_of_valuation_le_one hB _ hc hm
    · have c0 : c ≠ 0 := fun e => hc (by rw [e, map_zero]; exact zero_le_one)
      have ci : c⁻¹ ∈ O := (hO _).2 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc)))
      have hInvNe : (⟨c⁻¹, ci⟩ : O) ≠ 0 := fun e => inv_ne_zero c0 (congrArg Subtype.val e)
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hInvNe hϖ
      have hu' : c⁻¹ = (u : O).1 * ϖ.1 ^ k := congrArg Subtype.val hu
      have u0 : (u : O).1 ≠ 0 := fun e => by
        rw [e, zero_mul] at hu'; exact inv_ne_zero c0 hu'
      refine ⟨m + k, ?_⟩
      have e : ϖ.1 ^ (m + k) • (c • x) = ((u : O).1)⁻¹ • (ϖ.1 ^ m • x) := by
        rw [smul_smul, smul_smul]
        congr 1
        have : c = ((u : O).1 * ϖ.1 ^ k)⁻¹ := by rw [← hu', inv_inv]
        have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
        rw [this, pow_add]
        field_simp
      rw [e]
      refine smul_mem_of_valuation_le_one hB _ ?_ hm
      have hu1 : ((u⁻¹ : Oˣ) : O).1 = ((u : O).1)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by
          rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; rfl)
      rw [← hu1]
      exact (hO _).1 ((u⁻¹ : Oˣ) : O).2

include hO hB in
theorem mem_of_mul_mem_of_reduction_ne_zero (hϖ : Irreducible ϖ)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤) {a d : regularOff2 j} (hd : d ∈ B)
    (hdDecompNeZero : reduce2 hO hB ⟨d, hd⟩ ≠ 0) (hMulMem23 : a * d ∈ B) : a ∈ B := by
  classical
  have ex := exists_uniformizer_pow_smul_mem hO hB hϖ hSpanTop19 a
  obtain ⟨m, hm, hMinimal⟩ : ∃ m, ϖ.1 ^ m • a ∈ B ∧ ∀ k < m, ϖ.1 ^ k • a ∉ B :=
    ⟨Nat.find ex, Nat.find_spec ex, fun k hk => Nat.find_min ex hk⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have scale2 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
    rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (value_irreducible_lt_one hO hϖ).le
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, pow_zero, one_smul] at hm
    exact hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hDecompNeZero : reduce2 hO hB ⟨_, hm⟩ ≠ 0 := by
    intro h0
    have := inv_uniformizer_smul_mem_of_red_zero hO hB hϖ hm h0
    rw [smul_smul, pow_succ, mul_comm (ϖ.1 ^ k), ← mul_assoc, inv_mul_cancel₀ p0, one_mul] at this
    exact hMinimal k (by omega) this
  refine absurd ?_ (mul_ne_zero hDecompNeZero hdDecompNeZero)
  rw [← map_mul]
  have e : (⟨_, hm⟩ * ⟨d, hd⟩ : B) = ⟨ϖ.1 ^ (k + 1) • (a * d), smul_mem_of_valuation_le_one hB _ (scale2 _) hMulMem23⟩ :=
    Subtype.ext (smul_mul_assoc _ _ _)
  rw [e, reduce_eq_zero_iff2]
  intro n
  rw [iota_smul, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
  calc w ϖ.1 ^ (k + 1) * w ((ι (a * d)).coeff n) ≤ w ϖ.1 ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left ((hB _).1 hMulMem23 n) (pow_nonneg (w.nonneg _) _)
    _ < 1 := by
        rw [mul_one]; exact pow_lt_one₀ (w.nonneg _) (value_irreducible_lt_one hO hϖ) (by omega)

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem reduction_mul_ne_zero {b d : regularOff2 j} (hb : b ∈ B) (hd : d ∈ B) (hDecompNeZero : reduce2 hO hB ⟨b, hb⟩ ≠ 0)
    (hdDecompNeZero : reduce2 hO hB ⟨d, hd⟩ ≠ 0) : reduce2 hO hB ⟨b * d, B.mul_mem hb hd⟩ ≠ 0 := by
  change reduce2 hO hB (⟨b, hb⟩ * ⟨d, hd⟩) ≠ 0
  rw [map_mul]
  exact mul_ne_zero hDecompNeZero hdDecompNeZero

include hO hB in
theorem exists_uniformizer_pow_smul_reduction_ne_zero (hϖ : Irreducible ϖ) (hι : Function.Injective ι) {b : regularOff2 j} (hb : b ∈ B)
    (hbNeZero8 : b ≠ 0) : ∃ (k : ℕ) (b' : regularOff2 j) (hb' : b' ∈ B), reduce2 hO hB ⟨b', hb'⟩ ≠ 0 ∧
      b = ϖ.1 ^ k • b' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (ι b).coeff n ≠ 0 := by
    by_contra! h
    exact hbNeZero8 (hι (by rw [map_zero]; ext n; rw [h n, HahnSeries.coeff_zero]))
  have hpos : 0 < w ((ι b).coeff n) := w.pos hn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (value_irreducible_lt_one hO hϖ)
  let P : ℕ → Prop := fun k => ∃ b' ∈ B, b = ϖ.1 ^ k • b'
  have bound : ∀ k, P k → k < N := fun k ⟨b', hb', e⟩ => by
    by_contra! hk
    have h1 : w ((ι b).coeff n) ≤ w ϖ.1 ^ k := by
      rw [e, iota_smul, HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow]
      exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) ((hB _).1 hb' n)
    have h2 : w ϖ.1 ^ k ≤ w ϖ.1 ^ N :=
      pow_le_pow_of_le_one (w.nonneg _) (value_irreducible_lt_one hO hϖ).le hk
    exact absurd (h1.trans h2) (not_le.2 hN)
  have P0 : P 0 := ⟨b, hb, by rw [pow_zero, one_smul]⟩
  obtain ⟨b', hb', e⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) P0
  refine ⟨_, b', hb', fun h0 => ?_, e⟩
  have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
  have hNext : P (Nat.findGreatest P N + 1) := ⟨_, inv_uniformizer_smul_mem_of_red_zero hO hB hϖ hb' h0, by
    rw [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ p0, mul_one]; exact e⟩
  have := Nat.le_findGreatest (bound _ hNext).le hNext
  omega

end

section
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)
  [IsDiscreteValuationRing O] {ϖ : O}

omit [IsDiscreteValuationRing O] in
theorem coe_smul_eq_algebraMap_mul (r : F) (x : regularOff2 j) :
    ((r • x : regularOff2 j) : F⸨X⸩) = algebraMap F F⸨X⸩ r * x := by
  rw [Algebra.smul_def]
  rfl

omit [IsDiscreteValuationRing O] in
theorem reduction_one_ne_zero : reduce2 hO hB ⟨1, B.one_mem⟩ ≠ 0 := by
  change reduce2 hO hB 1 ≠ 0
  rw [map_one]
  exact one_ne_zero

def HasIntegralFractionRepresentation (f : K) : Prop := ∃ (b d : regularOff2 j) (_ : b ∈ B) (hd : d ∈ B),
  reduce2 hO hB ⟨d, hd⟩ ≠ 0 ∧ j f * d = b

def fractionValuationSubring (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤)
    (hClearDenom3 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff2 j ∧ j (c * f) ∈ regularOff2 j) :
    ValuationSubring K where
  carrier := {f | HasIntegralFractionRepresentation hO hB f}
  mul_mem' := by
    rintro f f' ⟨b, d, hb, hd, hdDecompNeZero, e⟩ ⟨b', d', hb', hd', hDenomNeZero12, e'⟩
    refine ⟨b * b', d * d', B.mul_mem hb hb', B.mul_mem hd hd',
      reduction_mul_ne_zero hO hB hd hd' hdDecompNeZero hDenomNeZero12, ?_⟩
    simp only [map_mul, MulMemClass.coe_mul]
    rw [← e, ← e']
    ring
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, reduction_one_ne_zero hO hB, by simp⟩
  add_mem' := by
    rintro f f' ⟨b, d, hb, hd, hdDecompNeZero, e⟩ ⟨b', d', hb', hd', hDenomNeZero12, e'⟩
    refine ⟨b * d' + b' * d, d * d', B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd),
      B.mul_mem hd hd', reduction_mul_ne_zero hO hB hd hd' hdDecompNeZero hDenomNeZero12, ?_⟩
    simp only [map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← e, ← e']
    ring
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, reduction_one_ne_zero hO hB, by simp⟩
  neg_mem' := by
    rintro f ⟨b, d, hb, hd, hdDecompNeZero, e⟩
    refine ⟨-b, d, B.neg_mem hb, hd, hdDecompNeZero, ?_⟩
    simp only [map_neg, NegMemClass.coe_neg]
    rw [← e]
    ring
  mem_or_inv_mem' := by
    intro f
    by_cases hfNeZero3 : f = 0
    · exact Or.inl ⟨0, 1, B.zero_mem, B.one_mem, reduction_one_ne_zero hO hB, by simp [hfNeZero3]⟩
    obtain ⟨c, c0, hc, hcf⟩ := hClearDenom3 f
    have p0 : ϖ.1 ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
    have scale2 : ∀ k : ℕ, w (ϖ.1 ^ k) ≤ 1 := fun k => by
      rw [map_pow]; exact pow_le_one₀ (w.nonneg _) (value_irreducible_lt_one hO hϖ).le
    have P0 : algebraMap F F⸨X⸩ ϖ.1 ≠ 0 := (map_ne_zero _).2 p0
    have automorphy_factor_ne_zero5 : j f ≠ 0 := (map_ne_zero _).2 hfNeZero3
    have hJcNeZero : j c ≠ 0 := (map_ne_zero _).2 c0
    obtain ⟨m₁, h₁⟩ := exists_uniformizer_pow_smul_mem hO hB hϖ hSpanTop19 ⟨j c, hc⟩
    obtain ⟨m₂, h₂⟩ := exists_uniformizer_pow_smul_mem hO hB hϖ hSpanTop19 ⟨j (c * f), hcf⟩
    have hd₀ : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff2 j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact smul_mem_of_valuation_le_one hB _ (scale2 _) h₁
    have hb₀ : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff2 j) ∈ B := by
      rw [pow_add, ← smul_smul]; exact smul_mem_of_valuation_le_one hB _ (scale2 _) h₂
    have hSmulNeZero : ϖ.1 ^ (m₂ + m₁) • (⟨j c, hc⟩ : regularOff2 j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [coe_smul_eq_algebraMap_mul] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0)) hJcNeZero this
    have hSmulMulNeZero : ϖ.1 ^ (m₁ + m₂) • (⟨j (c * f), hcf⟩ : regularOff2 j) ≠ 0 := fun e => by
      have := congrArg Subtype.val e
      rw [coe_smul_eq_algebraMap_mul] at this
      exact mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ p0))
        ((map_ne_zero _).2 (mul_ne_zero c0 hfNeZero3)) this
    obtain ⟨k, d', hd', hdOutside, hRegularD⟩ := exists_uniformizer_pow_smul_reduction_ne_zero hO hB hϖ hι hd₀ hSmulNeZero
    obtain ⟨l, b', hb', hbOutside, hRegularB⟩ := exists_uniformizer_pow_smul_reduction_ne_zero hO hB hϖ hι hb₀ hSmulMulNeZero
    have eqD := congrArg Subtype.val hRegularD
    have eb' := congrArg Subtype.val hRegularB
    rw [coe_smul_eq_algebraMap_mul, coe_smul_eq_algebraMap_mul] at eqD eb'
    simp only [map_pow] at eqD eb'
    have E : j f * ((algebraMap F F⸨X⸩ ϖ.1) ^ k * d') = (algebraMap F F⸨X⸩ ϖ.1) ^ l * b' := by
      rw [← eqD, ← eb', add_comm m₂ m₁, map_mul]
      ring
    rcases le_or_gt k l with hkLe | hkLe
    · obtain ⟨t, rfl⟩ : ∃ t, l = k + t := ⟨l - k, by omega⟩
      refine Or.inl ⟨ϖ.1 ^ t • b', d', smul_mem_of_valuation_le_one hB _ (scale2 _) hb', hd', hdOutside, ?_⟩
      rw [coe_smul_eq_algebraMap_mul, map_pow]
      apply mul_left_cancel₀ (pow_ne_zero k P0)
      rw [pow_add] at E
      linear_combination E
    · obtain ⟨t, rfl⟩ : ∃ t, k = l + t := ⟨k - l, by omega⟩
      refine Or.inr ⟨ϖ.1 ^ t • d', b', smul_mem_of_valuation_le_one hB _ (scale2 _) hd', hb', hbOutside, ?_⟩
      rw [coe_smul_eq_algebraMap_mul, map_pow, map_inv₀, inv_mul_eq_iff_eq_mul₀ automorphy_factor_ne_zero5]
      apply mul_left_cancel₀ (pow_ne_zero l P0)
      rw [pow_add] at E
      linear_combination -E

include hO hB in
theorem mem_iff_mem_fraction_valuation (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤)
    (hClearDenom3 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff2 j ∧ j (c * f) ∈ regularOff2 j)
    (f : K) (a : regularOff2 j) (e : j f = a) : a ∈ B ↔ f ∈ fractionValuationSubring hO hB hϖ hι hSpanTop19 hClearDenom3 := by
  constructor
  · intro ha
    exact ⟨a, 1, ha, B.one_mem, reduction_one_ne_zero hO hB, by simp [e]⟩
  · rintro ⟨b, d, hb, hd, hdDecompNeZero, e'⟩
    refine mem_of_mul_mem_of_reduction_ne_zero hO hB hϖ hSpanTop19 hd hdDecompNeZero ?_
    have : a * d = b := Subtype.ext (by rw [MulMemClass.coe_mul, ← e, e'])
    rw [this]
    exact hb

omit [IsDiscreteValuationRing O] in
include hB in
theorem algebra_map_mem_iff_valuation_le_one (c : F) : algebraMap F (regularOff2 j) c ∈ B ↔ w c ≤ 1 := by
  rw [hB, ι.commutes, MilnorWood2.Genus2.algebraMap_eq_single_zero]
  constructor
  · intro h
    simpa using h 0
  · intro h m
    by_cases hm : m = 0
    · subst hm; simpa using h
    · rw [HahnSeries.coeff_single_of_ne hm, map_zero]
      exact zero_le_one

include hO hB in
theorem constant_mem_fraction_valuation_iff (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤)
    (hClearDenom3 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff2 j ∧ j (c * f) ∈ regularOff2 j) (c : F) :
    algebraMap F K c ∈ fractionValuationSubring hO hB hϖ hι hSpanTop19 hClearDenom3 ↔ w c ≤ 1 := by
  rw [← mem_iff_mem_fraction_valuation hO hB hϖ hι hSpanTop19 hClearDenom3 _ (algebraMap F (regularOff2 j) c)
    (j.commutes c), algebra_map_mem_iff_valuation_le_one hB]

end

section
open IsLocalRing
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

include hO hB in
theorem reduction_algebraMap (c : O) (hc : algebraMap F (regularOff2 j) c.1 ∈ B) :
    reduce2 hO hB ⟨_, hc⟩ = algebraMap (ResidueField O) (ResidueField O)⸨X⸩ (residue O c) := by
  have e : ∀ n, (ι (algebraMap F (regularOff2 j) c.1)).coeff n = (HahnSeries.single 0 c.1).coeff n :=
    fun n => by rw [ι.commutes, MilnorWood2.Genus2.algebraMap_eq_single_zero]
  rw [MilnorWood2.Genus2.algebraMap_eq_single_zero]
  ext n
  rw [reduction_coeff]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same]
    exact congrArg (residue O) (Subtype.ext (by
      show (ι (algebraMap F _ c.1)).coeff 0 = c.1
      rw [e, HahnSeries.coeff_single_same]))
  · rw [HahnSeries.coeff_single_of_ne hn]
    refine (congrArg (residue O) (Subtype.ext ?_)).trans (map_zero _)
    show (ι (algebraMap F _ c.1)).coeff n = 0
    rw [e, HahnSeries.coeff_single_of_ne hn]

def reducedAlgebra : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩ where
  toSubsemiring := (reduce2 hO hB).rangeS
  algebraMap_mem' c := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨⟨_, (algebra_map_mem_iff_valuation_le_one hB c.1).2 ((hO _).1 c.2)⟩, reduction_algebraMap hO hB c _⟩

def reducedField : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ :=
  IntermediateField.adjoin (ResidueField O) (Set.range (reduce2 hO hB))

instance reducedFieldAlgebra : Algebra (ResidueField O) (reducedField hO hB) :=
  (reducedField hO hB).algebra

open Classical in
def fractionReduction (f : K) : (ResidueField O)⸨X⸩ :=
  if h : HasIntegralFractionRepresentation hO hB f then
    reduce2 hO hB ⟨h.choose, h.choose_spec.choose_spec.choose⟩ /
      reduce2 hO hB ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose⟩
  else 0

theorem fraction_reduction_eq_div {f : K} {b d : regularOff2 j} (hb : b ∈ B) (hd : d ∈ B)
    (hdDecompNeZero : reduce2 hO hB ⟨d, hd⟩ ≠ 0) (e : j f * d = b) :
    fractionReduction hO hB f = reduce2 hO hB ⟨b, hb⟩ / reduce2 hO hB ⟨d, hd⟩ := by
  have h : HasIntegralFractionRepresentation hO hB f := ⟨b, d, hb, hd, hdDecompNeZero, e⟩
  rw [fractionReduction, dif_pos h]
  obtain ⟨hb₁, hd₁, hDegSpec2, e₁⟩ := h.choose_spec.choose_spec
  rw [div_eq_div_iff hDegSpec2 hdDecompNeZero, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change h.choose * d = b * h.choose_spec.choose
  apply Subtype.ext
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
  linear_combination (-(d : F⸨X⸩)) * e₁ + ((h.choose_spec.choose : regularOff2 j) : F⸨X⸩) * e

theorem reduction_mul {b d : regularOff2 j} (hb : b ∈ B) (hd : d ∈ B) :
    reduce2 hO hB ⟨b * d, B.mul_mem hb hd⟩ = reduce2 hO hB ⟨b, hb⟩ * reduce2 hO hB ⟨d, hd⟩ := by
  exact (reduce2 hO hB).map_mul ⟨b, hb⟩ ⟨d, hd⟩

theorem reduction_add {b d : regularOff2 j} (hb : b ∈ B) (hd : d ∈ B) :
    reduce2 hO hB ⟨b + d, B.add_mem hb hd⟩ = reduce2 hO hB ⟨b, hb⟩ + reduce2 hO hB ⟨d, hd⟩ := by
  exact (reduce2 hO hB).map_add ⟨b, hb⟩ ⟨d, hd⟩

theorem reduction_zero : reduce2 hO hB ⟨0, B.zero_mem⟩ = 0 := map_zero _

theorem reduction_one : reduce2 hO hB ⟨1, B.one_mem⟩ = 1 := map_one _

variable [IsDiscreteValuationRing O] {ϖ : O}

def fractionReduction2 (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤)
    (hClearDenom3 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff2 j ∧ j (c * f) ∈ regularOff2 j) :
    fractionValuationSubring hO hB hϖ hι hSpanTop19 hClearDenom3 →+* reducedField hO hB where
  toFun f := ⟨fractionReduction hO hB f.1, by
    obtain ⟨b, d, hb, hd, hdDecompNeZero, e⟩ := f.2
    rw [fraction_reduction_eq_div hO hB hb hd hdDecompNeZero e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)⟩
  map_one' := Subtype.ext (by
    change fractionReduction hO hB 1 = 1
    rw [fraction_reduction_eq_div hO hB B.one_mem B.one_mem (reduction_one_ne_zero hO hB) (by simp), reduction_one, div_one])
  map_mul' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, hdDecompNeZero, e⟩ := f.2
    obtain ⟨b', d', hb', hd', hDenomNeZero12, e'⟩ := f'.2
    change fractionReduction hO hB (f.1 * f'.1) = fractionReduction hO hB f.1 * fractionReduction hO hB f'.1
    rw [fraction_reduction_eq_div hO hB hb hd hdDecompNeZero e, fraction_reduction_eq_div hO hB hb' hd' hDenomNeZero12 e',
      fraction_reduction_eq_div hO hB (B.mul_mem hb hb') (B.mul_mem hd hd') (reduction_mul_ne_zero hO hB hd hd' hdDecompNeZero hDenomNeZero12)
        (by rw [map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, ← e, ← e']; ring),
      reduction_mul hO hB hb hb', reduction_mul hO hB hd hd', div_mul_div_comm])
  map_zero' := Subtype.ext (by
    change fractionReduction hO hB 0 = 0
    rw [fraction_reduction_eq_div hO hB B.zero_mem B.one_mem (reduction_one_ne_zero hO hB) (by simp), reduction_zero, zero_div])
  map_add' f f' := Subtype.ext (by
    obtain ⟨b, d, hb, hd, hdDecompNeZero, e⟩ := f.2
    obtain ⟨b', d', hb', hd', hDenomNeZero12, e'⟩ := f'.2
    change fractionReduction hO hB (f.1 + f'.1) = fractionReduction hO hB f.1 + fractionReduction hO hB f'.1
    rw [fraction_reduction_eq_div hO hB hb hd hdDecompNeZero e, fraction_reduction_eq_div hO hB hb' hd' hDenomNeZero12 e',
      fraction_reduction_eq_div hO hB (B.add_mem (B.mul_mem hb hd') (B.mul_mem hb' hd)) (B.mul_mem hd hd')
        (reduction_mul_ne_zero hO hB hd hd' hdDecompNeZero hDenomNeZero12)
        (by rw [map_add, AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul,
          MulMemClass.coe_mul, ← e, ← e']; ring),
      reduction_add hO hB (B.mul_mem hb hd') (B.mul_mem hb' hd), reduction_mul hO hB hb hd',
      reduction_mul hO hB hb' hd, reduction_mul hO hB hd hd', div_add_div _ _ hdDecompNeZero hDenomNeZero12,
      mul_comm (reduce2 hO hB ⟨d, hd⟩) (reduce2 hO hB ⟨b', hb'⟩)])

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem mem_reducedField_iff (x : (ResidueField O)⸨X⸩) : x ∈ reducedField hO hB ↔
    ∃ b d : B, reduce2 hO hB d ≠ 0 ∧ x = reduce2 hO hB b / reduce2 hO hB d ∨ x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, hr, s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    have le : Algebra.adjoin (ResidueField O) (Set.range (reduce2 hO hB)) ≤ reducedAlgebra hO hB :=
      Algebra.adjoin_le fun _ h => h
    obtain ⟨b, rfl⟩ := le hr
    obtain ⟨d, rfl⟩ := le hs
    by_cases hd : reduce2 hO hB d = 0
    · exact ⟨b, d, Or.inr (by rw [e, hd, div_zero])⟩
    · exact ⟨b, d, Or.inl ⟨hd, e⟩⟩
  · rintro ⟨b, d, (⟨-, rfl⟩ | rfl)⟩
    · exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
        (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    · exact zero_mem _

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem reduction_order_of_leadingCoeff_one {b : B} (h1 : (ι b.1).leadingCoeff = 1) :
    (reduce2 hO hB b).order = (ι b.1).order ∧ (reduce2 hO hB b).coeff (ι b.1).order = 1 := by
  have c1 : (reduce2 hO hB b).coeff (ι b.1).order = 1 := by
    rw [reduction_coeff]
    have : (⟨(ι b.1).coeff (ι b.1).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 1 :=
      Subtype.ext (by rw [HahnSeries.leadingCoeff_eq] at h1; exact h1)
    rw [this, map_one]
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c1]; exact one_ne_zero)) ?_, c1⟩
  have hCoeffNe : reduce2 hO hB b ≠ 0 := fun e => by
    rw [e, HahnSeries.coeff_zero] at c1; exact zero_ne_one c1
  apply HahnSeries.order_le_of_coeff_ne_zero
  intro e
  have := mt HahnSeries.coeff_order_eq_zero.1 hCoeffNe
  rw [reduction_coeff] at this
  apply this
  have : (⟨(ι b.1).coeff (reduce2 hO hB b).order, (hO _).2 ((hB b.1).1 b.2 _)⟩ : O) = 0 :=
    Subtype.ext e
  rw [this, map_zero]

variable (hϖ : Irreducible ϖ) (hι : Function.Injective ι)
  (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤)
  (hClearDenom3 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff2 j ∧ j (c * f) ∈ regularOff2 j)

include hϖ hι hSpanTop19 hClearDenom3 in
theorem fraction_reduction_eq_reduction {f : K} {a : regularOff2 j} (ha : a ∈ B) (e : j f = a)
    (hf : f ∈ fractionValuationSubring hO hB hϖ hι hSpanTop19 hClearDenom3) :
    ((fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 ⟨f, hf⟩ : reducedField hO hB) : (ResidueField O)⸨X⸩) =
      reduce2 hO hB ⟨a, ha⟩ := by
  change fractionReduction hO hB f = _
  rw [fraction_reduction_eq_div hO hB ha B.one_mem (reduction_one_ne_zero hO hB) (by simp [e]), reduction_one, div_one]

include hϖ hι hSpanTop19 hClearDenom3 in
theorem fraction_reduction_surjective (hreg : ∀ y : regularOff2 j, ∃ f : K, j f = y) :
    Function.Surjective (fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3) := by
  rintro ⟨x, hx⟩
  obtain ⟨b, d, h | rfl⟩ := (mem_reducedField_iff hO hB x).1 hx
  · obtain ⟨hdDecompNeZero, rfl⟩ := h
    obtain ⟨fb, hRegularB⟩ := hreg b.1
    obtain ⟨fd, hRegularD⟩ := hreg d.1
    have d0 : (d.1 : F⸨X⸩) ≠ 0 := fun e0 => hdDecompNeZero (by
      have : d = 0 := Subtype.ext (Subtype.ext e0)
      rw [this, map_zero])
    have e : j (fb / fd) * d.1 = b.1 := by
      rw [map_div₀, hRegularB, hRegularD, div_mul_cancel₀ _ d0]
    have hf : fb / fd ∈ fractionValuationSubring hO hB hϖ hι hSpanTop19 hClearDenom3 := ⟨b.1, d.1, b.2, d.2, hdDecompNeZero, e⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    change fractionReduction hO hB (fb / fd) = _
    rw [fraction_reduction_eq_div hO hB b.2 d.2 hdDecompNeZero e]
  · exact ⟨0, Subtype.ext (by rw [map_zero]; rfl)⟩

include hϖ hι hSpanTop19 hClearDenom3 in
theorem reduction_image_constants :
    fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 '' {f | f.1 ∈ (algebraMap F K).range} =
      (algebraMap (ResidueField O) (reducedField hO hB)).range := by
  ext x
  constructor
  · rintro ⟨⟨f, hf⟩, ⟨c, rfl⟩, rfl⟩
    have hc : w c ≤ 1 := (constant_mem_fraction_valuation_iff hO hB hϖ hι hSpanTop19 hClearDenom3 c).1 hf
    refine ⟨residue O ⟨c, (hO c).2 hc⟩, Subtype.ext ?_⟩
    rw [fraction_reduction_eq_reduction hO hB hϖ hι hSpanTop19 hClearDenom3 ((algebra_map_mem_iff_valuation_le_one hB c).2 hc) (j.commutes c) hf,
      reduction_algebraMap hO hB ⟨c, (hO c).2 hc⟩]
    rfl
  · rintro ⟨r, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective r
    have hc : w c.1 ≤ 1 := (hO _).1 c.2
    have hf := (constant_mem_fraction_valuation_iff hO hB hϖ hι hSpanTop19 hClearDenom3 c.1).2 hc
    refine ⟨⟨_, hf⟩, ⟨c.1, rfl⟩, Subtype.ext ?_⟩
    rw [fraction_reduction_eq_reduction hO hB hϖ hι hSpanTop19 hClearDenom3 ((algebra_map_mem_iff_valuation_le_one hB c.1).2 hc) (j.commutes _) hf,
      reduction_algebraMap hO hB c]
    rfl

omit [IsDiscreteValuationRing O] in
include hO hB in
theorem reduced_algebra_clears_denominators :
    Field.PoleBoundedDimension.IsFractionFieldExpansion (reducedField hO hB).val (reducedAlgebra hO hB) := by
  refine ⟨fun y hy => ⟨⟨y, IntermediateField.subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
  obtain ⟨b, d, h | h⟩ := (mem_reducedField_iff hO hB f.1).1 f.2
  · obtain ⟨hdDecompNeZero, e⟩ := h
    refine ⟨reduce2 hO hB d, ⟨d, rfl⟩, hdDecompNeZero, ?_⟩
    change reduce2 hO hB d * f.1 ∈ reducedAlgebra hO hB
    rw [e, mul_div_cancel₀ _ hdDecompNeZero]
    exact ⟨b, rfl⟩
  · refine ⟨1, (reducedAlgebra hO hB).one_mem, one_ne_zero, ?_⟩
    change 1 * f.1 ∈ reducedAlgebra hO hB
    rw [h, mul_zero]
    exact (reducedAlgebra hO hB).zero_mem

end

section
open IsLocalRing

set_option maxHeartbeats 800000 in
theorem exists_reducible_pole_parameter [NumberField F] (before : CurveArithmeticPrerequisites) (single : PoleOrderDegreeAndClosure)
    {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff2 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] (hg : 0 < g) (hgen : HasRiemannRochGenus F K g) (ht : ∃ t, (j t).order = 1)
    (h : IsSmoothFormDisk g w ι μ) (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤)
    (order_nonpos_and_gap_encard_eq : Approximation3.IsGenusGapAlgebra g (reducedAlgebra hO hB)) (normal : IsIntegrallyClosed (reducedAlgebra hO hB)) :
    ∃ (V : ValuationSubring K) (φ : V), IsReduciblePoleParameter g w j φ ∧
      ∀ f (a : regularOff2 j), j f = a.1 → (a ∈ B ↔ f ∈ V) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have pl := before.place_properties F K g j hgen ht
  have gp := before.order_nonpos_and_gap_encard_eq F K g j hgen ht
  have hreg : ∀ y : regularOff2 j, ∃ f : K, j f = y := fun y => by
    obtain ⟨f, -, e⟩ := (pl.1 y).1 y.2
    exact ⟨f, e⟩
  have hClearDenom3 : ∀ f : K, ∃ c : K, c ≠ 0 ∧ j c ∈ regularOff2 j ∧ j (c * f) ∈ regularOff2 j :=
    fun f => by
    obtain ⟨c, c0, hc, hcf⟩ := gp.2.2 f
    exact ⟨c, c0, (pl.1 _).2 ⟨c, hc, rfl⟩, (pl.1 _).2 ⟨_, hcf, rfl⟩⟩
  have hι : Function.Injective ι := by
    intro x y e
    by_contra hNonzero
    have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
    have lead := (h.2.1 (x - y)).2
    rw [z, HahnSeries.leadingCoeff_zero] at lead
    have hxy : (x - y).1 ≠ 0 := fun e0 => hNonzero (sub_eq_zero.1 (Subtype.ext e0))
    exact mul_ne_zero (zpow_ne_zero _ h.1)
      ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm
  obtain ⟨a, ha, ord, lead⟩ := exists_monic_pole_mem_of_two_mul_le hg h B hB (2 * g) le_rfl
  obtain ⟨phiVal, hoff, hjPhiEq⟩ := (pl.1 a.1).1 a.2
  have hφ : phiVal ∈ fractionValuationSubring hO hB hϖ hι hSpanTop19 hClearDenom3 :=
    (mem_iff_mem_fraction_valuation hO hB hϖ hι hSpanTop19 hClearDenom3 phiVal a hjPhiEq).1 ha
  have hOrderEq6 : (j phiVal).order = -((2 * g : ℕ) : ℤ) := by
    rw [hjPhiEq, ← (h.2.1 a).1, ord]
  refine ⟨fractionValuationSubring hO hB hϖ hι hSpanTop19 hClearDenom3, ⟨phiVal, hφ⟩, ⟨?_, hoff, by rw [hOrderEq6]; omega⟩,
    fun f a' e => mem_iff_mem_fraction_valuation hO hB hϖ hι hSpanTop19 hClearDenom3 f a' e⟩
  have R := before.residueInput2 (ResidueField O) (reducedField hO hB) g (reducedField hO hB).val
    (reducedAlgebra hO hB) order_nonpos_and_gap_encard_eq normal (reduced_algebra_clears_denominators hO hB)
  have hApplied := fraction_reduction_eq_reduction hO hB hϖ hι hSpanTop19 hClearDenom3 ha hjPhiEq hφ
  have hProjOrder : ((reducedField hO hB).val (fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 ⟨phiVal, hφ⟩)).order =
      -((2 * g : ℕ) : ℤ) := by
    change ((fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 ⟨phiVal, hφ⟩ : reducedField hO hB) :
      (ResidueField O)⸨X⸩).order = _
    rw [hApplied, (reduction_order_of_leadingCoeff_one hO hB (b := ⟨a, ha⟩) lead).1, ord]
  have hBefore := before.place_properties (ResidueField O) (reducedField hO hB) g (reducedField hO hB).val R.1 R.2.1
  have hField : Field.IsRegularAwayFromCenter (reducedField hO hB).val (fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 ⟨phiVal, hφ⟩) := by
    have mem : (reducedField hO hB).val (fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 ⟨phiVal, hφ⟩) ∈
        regularOff2 (reducedField hO hB).val := by
      rw [R.2.2]
      change ((fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 ⟨phiVal, hφ⟩ : reducedField hO hB) :
        (ResidueField O)⸨X⸩) ∈ reducedAlgebra hO hB
      rw [hApplied]
      exact ⟨_, rfl⟩
    obtain ⟨f', hf', e'⟩ := (hBefore.1 _).1 mem
    rwa [show f' = fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3 ⟨phiVal, hφ⟩ from Subtype.ext e'] at hf'
  have s1 := single F K g j hgen ht phiVal (2 * g) hoff hOrderEq6 (by omega)
  have s2 := single (ResidueField O) (reducedField hO hB) g (reducedField hO hB).val R.1 R.2.1 _ (2 * g)
    hField hProjOrder (by omega)
  refine ⟨ResidueField O, reducedField hO hB, inferInstance, inferInstance, inferInstance,
    fractionReduction2 hO hB hϖ hι hSpanTop19 hClearDenom3, fun c => constant_mem_fraction_valuation_iff hO hB hϖ hι hSpanTop19 hClearDenom3 c,
    fraction_reduction_surjective hO hB hϖ hι hSpanTop19 hClearDenom3 hreg, reduction_image_constants hO hB hϖ hι hSpanTop19 hClearDenom3, R.1,
    ?_, s2.2.1.trans s1.2.1.symm⟩
  rintro ⟨c, hc⟩
  have e1 := congrArg (fun x : reducedField hO hB => (x : (ResidueField O)⸨X⸩).order) hc
  rw [hApplied, (reduction_order_of_leadingCoeff_one hO hB (b := ⟨a, ha⟩) lead).1, ord] at e1
  change (algebraMap (ResidueField O) (ResidueField O)⸨X⸩ c).order = _ at e1
  rw [MilnorWood2.Genus2.algebraMap_eq_single_zero] at e1
  by_cases c0 : c = 0
  · rw [c0, HahnSeries.single_eq_zero, HahnSeries.order_zero] at e1
    omega
  · rw [HahnSeries.order_single c0] at e1
    omega

end

section
open IsLocalRing Genus2

set_option maxHeartbeats 800000 in
theorem exists_pole_data_with_generic_ring_eq_range [NumberField F] (before : CurveArithmeticPrerequisites) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff2 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : HasRiemannRochGenus F K g) (ht : ∃ t, (j t).order = 1) (h : IsSmoothFormDisk g w ι μ)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤) :
    ∃ D : SaturatedFiltration O.toSubring g, D.IsStandard ∧ (D.map (algebraMap O.toSubring F)).ring = ι.range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have gp := before.order_nonpos_and_gap_encard_eq F K g j hgen ht
  have hA : Approximation3.IsGenusGapAlgebra g ι.range := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change (ι x).order ≤ 0
      rw [(h.2.1 x).1]
      exact gp.1.1 x.1 x.2
    · have : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -(k : ℤ)} =
          {k : ℕ | ∀ f ∈ regularOff2 j, f.order ≠ -(k : ℤ)} := by
        ext k
        constructor
        · intro H f hf
          have := H (ι ⟨f, hf⟩) ⟨_, rfl⟩
          rwa [(h.2.1 _).1] at this
        · rintro H _ ⟨x, rfl⟩
          change (ι x).order ≠ _
          rw [(h.2.1 x).1]
          exact H x.1 x.2
      rw [this]
      exact gp.1.2
  obtain ⟨C, hC, -, hCells⟩ := (before.cells.order_zero_constant_coeff.hMinimalVectors F g ι.range).1 hA.1 hA.2
  have : IsFractionRing O.toSubring F := (inferInstance : IsFractionRing O F)
  have : IsDiscreteValuationRing O.toSubring := (inferInstance : IsDiscreteValuationRing O)
  obtain ⟨D, hD, hRingRange, -⟩ := before.cells.model O.toSubring F g C hg hC (fun k hk => by
      obtain ⟨a, ord, lead, int⟩ := exists_integral_monic_pole_of_mem_icc h hk
      refine ⟨ι a, hCells ▸ ⟨a, rfl⟩, ⟨?_, fun n hn => ?_⟩, fun n => ⟨⟨_, (hO _).2 (int n)⟩, rfl⟩⟩
      · rw [← ord, ← HahnSeries.leadingCoeff_eq, lead]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [ord]; exact hn))
    (fun k _ => by
      obtain ⟨x, hx⟩ : C.f k ∈ ι.range := hCells ▸ Algebra.subset_adjoin ⟨k, rfl⟩
      obtain ⟨m, hm⟩ := exists_uniformizer_pow_smul_mem hO hB hϖ hSpanTop19 x
      refine ⟨ϖ.1 ^ m, pow_ne_zero _ fun e => hϖ.ne_zero (Subtype.ext e), fun n => ?_⟩
      have := (hB _).1 hm n
      rw [iota_smul] at this
      refine ⟨⟨_, (hO _).2 ?_⟩, rfl⟩
      rw [← hx]
      exact this)
  exact ⟨D, hD, hRingRange.trans hCells⟩

end

section
open IsLocalRing Genus2
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

omit [Algebra F K] in
theorem laurent_map_coeff {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (y : R⸨X⸩) (n : ℤ) :
    (laurentSeriesMap ρ y).coeff n = ρ (y.coeff n) := rfl

omit [Algebra F K] in
theorem laurent_map_smul {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (c : R) (y : R⸨X⸩) :
    laurentSeriesMap ρ (c • y) = ρ c • laurentSeriesMap ρ y := by
  ext n
  rw [laurent_map_coeff, HahnSeries.coeff_smul, HahnSeries.coeff_smul, laurent_map_coeff, smul_eq_mul,
    smul_eq_mul, map_mul]

omit [Algebra F K] in
theorem finite_nonzero_nonpositive_coeffs {R : Type} [CommRing R] (y : R⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have := HahnSeries.order_le_of_coeff_ne_zero hl
  simp only [Set.mem_Iic]
  omega

set_option maxHeartbeats 800000 in
include hO hB in
theorem mem_filtration_ring_iff_exists_lift (before : CurveArithmeticPrerequisites) {D : SaturatedFiltration O.toSubring g}
    (hD : D.IsStandard) (hRingRange : (D.map (algebraMap O.toSubring F)).ring = ι.range) (y : O⸨X⸩) :
    y ∈ D.ring ↔ ∃ b : B, lift hO hB b = y := by
  have reduceSpec := before.cells.order_zero_constant_coeff.hReduce O.toSubring g D hD
  have hSmoothF := reduceSpec.2.2.2.2.2.1 F (algebraMap O.toSubring F)
  have bl' := before.cells.order_zero_constant_coeff.hReduce F g _ hSmoothF.1
  constructor
  · intro hy
    have hm : laurentSeriesMap (algebraMap O.toSubring F) y ∈ ι.range := hRingRange ▸ hSmoothF.2.2.2.1 y hy
    obtain ⟨x, hx⟩ := hm
    have hxB : x ∈ B := (hB x).2 fun n => by
      have e : (ι x).coeff n = (y.coeff n).1 := congrArg (fun z => HahnSeries.coeff z n) hx
      rw [e]
      exact (hO _).1 (y.coeff n).2
    refine ⟨⟨x, hxB⟩, ?_⟩
    ext n
    exact congrArg (fun z => HahnSeries.coeff z n) hx
  · rintro ⟨b, rfl⟩
    rw [reduceSpec.1]
    apply laurent_map_injective (algebraMap O.toSubring F) (fun x y e => Subtype.ext e)
    have hfin : (Function.support fun l : ℕ => (lift hO hB b).coeff (-(l : ℤ)) • D.f l).Finite :=
      (finite_nonzero_nonpositive_coeffs (lift hO hB b)).subset fun l hl h0 => hl (by
        show (lift hO hB b).coeff (-(l : ℤ)) • D.f l = 0
        rw [h0, zero_smul])
    rw [map_finsum _ hfin]
    have hι' : ι b.1 ∈ (D.map (algebraMap O.toSubring F)).ring := hRingRange ▸ ⟨b.1, rfl⟩
    change laurentSeriesMap O.subtype (lift hO hB b) = _
    rw [map_subtype_lift, (bl'.1 _).1 hι']
    refine finsum_congr fun l => ?_
    rw [laurent_map_smul]
    rfl

end

section
open IsLocalRing Genus2

omit [Algebra F K] in
theorem integrallyClosed_iff_clear_denominator {R L : Type} [CommRing R] [Field L] [Algebra R L]
    {S : Subalgebra R L} : IsIntegrallyClosed S ↔
      ∀ y : L, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let i : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (g := Algebra.ofId S L)
    Subtype.val_injective
  have hi : Function.Injective i := i.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : i (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, i.commutes, i.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff i hi).1 (e ▸ hy))
    rw [← e, ← hc, i.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map i) ⟨a, a.2, ha0, ?_⟩⟩, hi (i.commutes _)⟩
    rw [map_div₀, i.commutes, i.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

omit [Algebra F K] in
theorem integrallyClosed_of_filtration_map {k L : Type} [Field k] [Field L] (basis : MilnorWood2.Genus2.BasisReduction)
    (ρ : k →+* L)
    {C : SaturatedFiltration k g} (hC : C.IsStandard) (h : IsIntegrallyClosed (C.map ρ).ring) :
    IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 L ρ
  refine integrallyClosed_iff_clear_denominator.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring :=
    ((laurentSeriesMap ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : laurentSeriesMap ρ y ∈ (C.map ρ).ring := integrallyClosed_iff_clear_denominator.1 h _
    (hy.map_of_comp_eq φ (laurentSeriesMap ρ) (RingHom.ext fun _ => rfl))
    ⟨laurentSeriesMap ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (laurentSeriesMap ρ).injective ((((basis L g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((laurentSeriesMap ρ).toAddMonoidHom.map_finsum_of_preimage_zero
    (fun x hx => (map_eq_zero (laurentSeriesMap ρ)).1 hx) _).trans (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

end

section
open IsLocalRing Genus2
variable {O : ValuationSubring F} {B : Subalgebra O.toSubring (regularOff2 j)}
  (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1)

theorem injective_of_smooth_disk (h : IsSmoothFormDisk g w ι μ) : Function.Injective ι := by
  intro x y e
  by_contra hNonzero
  have z : ι (x - y) = 0 := by rw [map_sub, e, sub_self]
  have lead := (h.2.1 (x - y)).2
  rw [z, HahnSeries.leadingCoeff_zero] at lead
  have hxy : (x - y).1 ≠ 0 := fun e0 => hNonzero (sub_eq_zero.1 (Subtype.ext e0))
  exact mul_ne_zero (zpow_ne_zero _ h.1)
    ((map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 hxy)) lead.symm

include hO hB in
theorem lift_algebra_map (r : O.toSubring) :
    lift hO hB (algebraMap O.toSubring B r) = algebraMap O.toSubring (O.toSubring)⸨X⸩ r := by
  apply laurent_map_injective O.subtype Subtype.val_injective
  rw [map_subtype_lift]
  change ι (algebraMap F (regularOff2 j) r.1) = _
  rw [ι.commutes, MilnorWood2.Genus2.algebraMap_eq_single_zero, MilnorWood2.Genus2.algebraMap_eq_single_zero]
  ext n
  rw [laurent_map_coeff]
  by_cases hn : n = 0
  · subst hn
    rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    rfl
  · rw [HahnSeries.coeff_single_of_ne hn, HahnSeries.coeff_single_of_ne hn, map_zero]

set_option maxHeartbeats 800000 in
include hO hB in
theorem exists_differential_equiv_rat (before : CurveArithmeticPrerequisites) (hι : Function.Injective ι) {D : SaturatedFiltration O.toSubring g}
    (hD : D.IsStandard) (hRingRange : (D.map (algebraMap O.toSubring F)).ring = ι.range) :
    Nonempty (B ≃ₐ[O.toSubring] D.ring) := by
  have mem : ∀ b : B, lift hO hB b ∈ D.ring := fun b =>
    (mem_filtration_ring_iff_exists_lift hO hB before hD hRingRange _).2 ⟨b, rfl⟩
  let f : B →ₐ[O.toSubring] D.ring :=
    { toFun := fun b => ⟨lift hO hB b, mem b⟩
      map_one' := Subtype.ext ((liftRingHom2 hO hB).map_one)
      map_mul' := fun a b => Subtype.ext ((liftRingHom2 hO hB).map_mul a b)
      map_zero' := Subtype.ext ((liftRingHom2 hO hB).map_zero)
      map_add' := fun a b => Subtype.ext ((liftRingHom2 hO hB).map_add a b)
      commutes' := fun r => Subtype.ext (lift_algebra_map hO hB r) }
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b e => ?_, fun y => ?_⟩⟩
  · have e' : lift hO hB a = lift hO hB b := congrArg Subtype.val e
    have e'' := congrArg (laurentSeriesMap O.subtype) e'
    rw [map_subtype_lift, map_subtype_lift] at e''
    exact Subtype.ext (hι e'')
  · obtain ⟨b, hb⟩ := (mem_filtration_ring_iff_exists_lift hO hB before hD hRingRange y.1).1 y.2
    exact ⟨b, Subtype.ext hb⟩

end

section
open IsLocalRing Genus2

set_option maxHeartbeats 800000 in
theorem genus_gap_and_normal_of_smooth [NumberField F] (before : CurveArithmeticPrerequisites) {O : ValuationSubring F}
    {B : Subalgebra O.toSubring (regularOff2 j)} (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hB : ∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) [IsDiscreteValuationRing O] (hg : 0 < g)
    (hgen : HasRiemannRochGenus F K g) (ht : ∃ t, (j t).order = 1) (h : IsSmoothFormDisk g w ι μ)
    (hSpanTop19 : Submodule.span F (B : Set (regularOff2 j)) = ⊤) [Algebra.Smooth O.toSubring B] :
    Approximation3.IsGenusGapAlgebra g (reducedAlgebra hO hB) ∧ IsIntegrallyClosed (reducedAlgebra hO hB) := by
  obtain ⟨D, hD, hRingRange⟩ := exists_pole_data_with_generic_ring_eq_range before hO hB hg hgen ht h hSpanTop19
  have hι := injective_of_smooth_disk h
  have : IsLocalRing O.toSubring := (inferInstance : IsLocalRing O)
  obtain ⟨e⟩ := exists_differential_equiv_rat hO hB before hι hD hRingRange
  have hSmooth : Algebra.Smooth O.toSubring D.ring := Algebra.Smooth.of_equiv e
  have cot := (before.cells.hModelInput5 g).2 O.toSubring D hD hSmooth
    (AlgebraicClosure (ResidueField O.toSubring))
    ((algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))).comp (residue O.toSubring))
  have reduceSpec := before.cells.order_zero_constant_coeff.hReduce O.toSubring g D hD
  have hSmoothRes := reduceSpec.2.2.2.2.2.1 (ResidueField O.toSubring) (residue O.toSubring)
  have hIntClosed : IsIntegrallyClosed (D.map (residue O.toSubring)).ring :=
    integrallyClosed_of_filtration_map before.cells.order_zero_constant_coeff.hReduce
      (algebraMap _ (AlgebraicClosure (ResidueField O.toSubring))) hSmoothRes.1 cot
  have hCellsRes := (before.cells.order_zero_constant_coeff.hMinimalVectors (ResidueField O.toSubring) g
    (D.map (residue O.toSubring)).ring).2 _ hSmoothRes.1 rfl
  have eq : ((reducedAlgebra hO hB : Subalgebra (ResidueField O) (ResidueField O)⸨X⸩) :
      Set (ResidueField O)⸨X⸩) = ((D.map (residue O.toSubring)).ring : Set _) := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      exact hSmoothRes.2.2.2.1 (lift hO hB b) ((mem_filtration_ring_iff_exists_lift hO hB before hD hRingRange _).2 ⟨b, rfl⟩)
    · intro hx
      change x ∈ Algebra.adjoin _ _ at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        obtain ⟨b, hb⟩ := (mem_filtration_ring_iff_exists_lift hO hB before hD hRingRange (D.f l)).1
          (Algebra.subset_adjoin ⟨l, rfl⟩)
        refine ⟨b, ?_⟩
        change laurentSeriesMap (residue O) (lift hO hB b) = _
        rw [hb]
        rfl
      | algebraMap r => exact (reducedAlgebra hO hB).algebraMap_mem r
      | add x y _ _ hx hy => exact (reducedAlgebra hO hB).add_mem hx hy
      | mul x y _ _ hx hy => exact (reducedAlgebra hO hB).mul_mem hx hy
  have local_legendre_equation : reducedAlgebra hO hB = (D.map (residue O.toSubring)).ring := SetLike.coe_injective eq
  rw [local_legendre_equation]
  exact ⟨⟨hCellsRes.1, hCellsRes.2.1⟩, hIntClosed⟩

end

end PoleDataFromPoleOrder

theorem PoleDataFromPoleOrder : PoleDataOfPoleOrderFormula := by
  intro before single F K _ _ _ _ g w O j hO hgen ht hg ι μ B h hB hSpanTop19 hFinal
  obtain ⟨⟨hBase, fin⟩, -⟩ := before.hSubspaceInput F K w O ∅ g hO
  obtain ⟨order_nonpos_and_gap_encard_eq, normal⟩ :=
    PoleDataFromPoleOrder.genus_gap_and_normal_of_smooth (w := w.1) before hO hB hg hgen ht h hSpanTop19
  exact PoleDataFromPoleOrder.exists_reducible_pole_parameter (w := w.1) before single hO hB hg hgen ht h hSpanTop19 order_nonpos_and_gap_encard_eq normal

end ArithmeticCore.SmoothCurveData
