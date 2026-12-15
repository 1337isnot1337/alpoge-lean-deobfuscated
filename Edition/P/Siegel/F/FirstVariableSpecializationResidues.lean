/- Reading edition
Studies specializing the first variable of integer polynomials to zero and valuations
where the first coordinate is small and the others are units. It derives residue
approximations, integral preimages and derivation identities for polynomial evaluation.
-/

import P.Siegel.D.DifferentialOperatorValuationEstimates

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev tailCoords2 (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def polyEval2 {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem rat_poly_eval_eq_aeval {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : polyEval2 T f = MvPolynomial.aeval T f := rfl
theorem polyEval_mem_of_gens_mem {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : polyEval2 x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem hasSmallQuotient_of_inversions {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    IsSpanQuotient (baseKernel y) (polyEval2 y') := by
  refine has_small_quotient_of_closure (algebraicIndependent_iff_injective_aeval.1 h) (polyEval_mem_of_gens_mem _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [var_mem_adjoin y i, inv_mem (var_mem_adjoin y i)]
  · have : y' i ∈ Subfield.closure (Set.range (polyEval2 y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem isUnit_natCast_mvPolynomial {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure ZilberPinkHolds2 (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ baseKernel (tailCoords2 T), c ≠ 0 → O.valuation c = 1

theorem ZilberPinkHolds2.mem_hom_iff_intertwines (h : ZilberPinkHolds2 T O) {c : L} (hc : c ∈ baseKernel (tailCoords2 T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem ZilberPinkHolds2.eq (h : ZilberPinkHolds2 T O) {a c c' : L} (hc : c ∈ baseKernel (tailCoords2 T)) (hc' : c' ∈ baseKernel (tailCoords2 T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem hkLeM2 (T : Fin (n + 1) → L) : baseKernel (tailCoords2 T) ≤ baseKernel T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def hK6 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem specialize_first_X_zero : hK6 n (MvPolynomial.X 0) = 0 := by simp [hK6]
theorem specialize_first_X_succ (i : Fin n) : hK6 n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [hK6]
theorem X_zero_dvd_sub_specialize (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (hK6 n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [specialize_first_X_zero]
    · rw [map_mul, specialize_first_X_succ, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem specialize_first_rename_succ (F : MvPolynomial (Fin n) ℤ) : hK6 n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, specialize_first_X_succ]
theorem specialize_first_ne_zero {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : hK6 n J ≠ 0 := fun e =>
  h (by simpa [e] using X_zero_dvd_sub_specialize J)
theorem int_poly_eval_tail_rename (F : MvPolynomial (Fin n) ℤ) : intPolyEval (tailCoords2 T) F = intPolyEval T (MvPolynomial.rename Fin.succ F) := by
  rw [eval_hom_apply, eval_hom_apply, MvPolynomial.aeval_rename]; rfl
theorem algebraicIndependent_tail (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (tailCoords2 T) := h.comp _ (Fin.succ_injective n)

theorem Over.zpow_pow_eq_one (h : AlgebraicIndependent ℚ T) (hO : Over (intPolyEval T) (MvPolynomial.X 0) O) : ZilberPinkHolds2 T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (intPolyEval (tailCoords2 T) F) = 1 := fun F hF => by
    rw [int_poly_eval_tail_rename]
    refine hO.scaleParameter fun d => hF ?_
    have := map_dvd (hK6 n) d
    rwa [specialize_first_X_zero, specialize_first_rename_succ, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (discrete_of_over_var h hO).lt, fun c hc h0 => ?_⟩
  have hF := has_small_quotient_adjoin (algebraicIndependent_tail h)
  obtain ⟨x, y, hy, e⟩ := hF.rescaleUnit ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.discriminant_ne_zero_of_adjoint hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.residue_eq_zero_iff10 (hO : Over (intPolyEval T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (intPolyEval T J - intPolyEval (tailCoords2 T) (hK6 n J)) < 1 := by
  rw [int_poly_eval_tail_rename, ← map_sub]; exact (hO _).2.2 (X_zero_dvd_sub_specialize J)

abbrev polyExtEval (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem poly_ext_eval_X : polyExtEval j s X = s := eval₂_X _ _
theorem poly_ext_eval_C (x : P) : polyExtEval j s (C x) = j x := eval₂_C _ _
theorem poly_ext_eval_mem {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    polyExtEval j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem IsSpanQuotient.k (hκ : IsSpanQuotient (baseKernel (tailCoords2 T)) j) (x : P) : j x ∈ baseKernel (tailCoords2 T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem ZilberPinkHolds2.over (h : ZilberPinkHolds2 T O) (hκ : IsSpanQuotient (baseKernel (tailCoords2 T)) j) (hs : O.valuation s < 1) : Over (polyExtEval j s) X O := by
  have m := poly_ext_eval_mem O (fun x => h.mem_hom_iff_intertwines (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (polyExtEval j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, poly_ext_eval_X]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, poly_ext_eval_C] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem ZilberPinkHolds2.rescaleUnit (h : ZilberPinkHolds2 T O) (hκ : IsSpanQuotient (baseKernel (tailCoords2 T)) j) (hs : O.valuation s < 1) (hK : s ∈ baseKernel T) {c : P}
    (hc : T 0 = j c * s) : IsSpanQuotient (baseKernel T) (polyExtEval j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, polyExtEval j s x ∈ Subfield.closure (Set.range (polyExtEval j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine has_small_quotient_of_closure ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (poly_ext_eval_mem _ (fun x => hkLeM2 T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, poly_ext_eval_X] at hx
    have := (h.over hκ hs).scaleParameter ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, poly_ext_eval_C, poly_ext_eval_X, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.rescaleUnit ⟨_, var_mem_adjoin (tailCoords2 T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [poly_ext_eval_C, poly_ext_eval_C, ← e, mul_div_cancel_right₀ _ (hκ.discriminant_ne_zero_of_adjoint hy)] at this

theorem ZilberPinkHolds2.exists_tail_residue_approx (h : ZilberPinkHolds2 T O) (hκ : IsSpanQuotient (baseKernel (tailCoords2 T)) j) (b : baseKernel T) (hb : (b : L) ∈ O) :
    ∃ c ∈ baseKernel (tailCoords2 T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.rescaleUnit hκ h.lt (var_mem_adjoin T 0) (c := 1) (by simp)).reduce2 b
  have hMapCoeffZeroNeZero : j (y.coeff 0) ≠ 0 := hκ.discriminant_ne_zero_of_adjoint fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, poly_ext_eval_C] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (polyExtEval j (T 0) x - j (x.coeff 0) - b * (polyExtEval j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) hMapCoeffZeroNeZero, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem residue_eq_zero_iff9 (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem ZilberPinkHolds2.exists_preimage_of_integral_residue (h : ZilberPinkHolds2 T O) (hκ : IsSpanQuotient (baseKernel (tailCoords2 T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (polyExtEval j s).IsIntegralElem b) (hc : c ∈ baseKernel (tailCoords2 T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have hbMemO : b ∈ O := (mem_all_valuation_iff_integral _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (polyExtEval j s).codRestrict O fun x => (hO x).1
  let ι : baseKernel (tailCoords2 T) →+* O := (algebraMap (baseKernel (tailCoords2 T)) L).codRestrict O fun x => h.mem_hom_iff_intertwines x.2
  let baseKernelMap : P →+* baseKernel (tailCoords2 T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (baseKernelMap.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (baseKernelMap (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff9]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, poly_ext_eval_C] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, hbMemO⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, hbMemO⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff9]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, hbMemO⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.exists_preimage_of_isIntegral (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (baseKernelMap.comp constantCoeff) (algebraMap (baseKernel (tailCoords2 T)) L) _).symm.trans (by rw [h4, map_zero])

theorem ZilberPinkHolds2.tagCoordMap (ext : ResiduePowerLifting) (h : ZilberPinkHolds2 T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : diagonalEqualizer T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - intPolyEval (tailCoords2 T) F) < 1) : HasPermutationExpansion F D B := by
  intro t r h1 h2
  have hκ := hasSmallQuotient_of_inversions (y := tailCoords2 T) (algebraicIndependent_tail hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ integralClosureSubring T, (polyExtEval (polyEval2 (tailCoords2 T)) (T 0)).IsIntegralElem b := fun b hb => (mem_all_valuation_iff_integral _).2 fun V hV =>
    mem_rational_hull_iff.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : integralClosureSubring T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((integralClosureSubring T).subtype.codRestrict O fun b => (mem_all_valuation_iff_integral _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : integralClosureSubring T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (residue_eq_zero_iff9 _)
  let restrictedPolyMap : (MvPolynomial (Fin n) ℚ)[X] →+* integralClosureSubring T := (polyExtEval (polyEval2 (tailCoords2 T)) (T 0)).codRestrict _
    (poly_ext_eval_mem _ (polyEval_mem_of_gens_mem _ (fun i => var_mem_rational_hull T _) (rat_mem_rational_hull T)) (var_mem_rational_hull T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp restrictedPolyMap) ((polyEval2 t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q restrictedPolyMap (integralClosureSubring T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (restrictedPolyMap x)).1 hx))
        change polyEval2 t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (polyExtEval (polyEval2 (tailCoords2 T)) (T 0) x) = polyEval2 t (x.coeff 0) := fun x =>
    (val_coe _ (restrictedPolyMap x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (tailCoords2 T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : intPolyEval (tailCoords2 T) F ∈ integralClosureSubring T := aeval_mem _ (fun i => var_mem_rational_hull T _) F
  have e := val_sub19 (ψ.comp ρ.rangeRestrict) ha.mem_adjoin m
  rw [val_of_cleared_denominator _ (sub_mem ha.mem_adjoin m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, eval_hom_apply,
    val_aeval6 _ fun i => var_mem_rational_hull T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem derivation_ratCast_eq_zero2 (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem derivation_tail_field_eq_zero (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ baseKernel (tailCoords2 T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact derivation_ratCast_eq_zero2 δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem derivation_poly_ext_eval (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (polyExtEval j s x) = polyExtEval j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, poly_ext_eval_X, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (baseKernel T) L]

theorem comap_mem {V : ValuationSubring L} (g : L ≃ₐ[baseKernel T] L) {a : L} (ha : a ∈ baseKernel T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem ZilberPinkHolds2.exists_preimage_pow_mul (h : ZilberPinkHolds2 T O) (hκ : IsSpanQuotient (baseKernel (tailCoords2 T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ baseKernel T) (hw₀ : w₀ ∈ baseKernel (tailCoords2 T))
    (w0 : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → productOperator δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[baseKernel T] L, O.valuation (g (productOperator δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[baseKernel T] L) (hc : c ∈ baseKernel (tailCoords2 T))
    (l : O.valuation (∑ i ∈ B, g i (productOperator δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, hJSpec⟩ := (h.rescaleUnit hκ h.lt (var_mem_adjoin T 0) (c := 1) (by simp)).exists_preimage_of_isIntegral (b := ⟨w, hw⟩)
    ((mem_all_valuation_iff_integral _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at hJSpec
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, poly_ext_eval_C, hJSpec] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ w0
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have hsMemBaseKernel : s ∈ baseKernel T := by
    have := div_mem (var_mem_adjoin T 0) (hkLeM2 T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ w0] at this
  have hValSEqValTZero : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have hDeltaSEqS : δ s = s := by
    rw [hs, δ.leibniz, derivation_tail_field_eq_zero δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ w0 d0
  have hStrictBound := hValSEqValTZero.trans_lt h.lt
  have hF := h.rescaleUnit hκ hStrictBound hsMemBaseKernel (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ hStrictBound
  have hDerivResult := derivation_poly_ext_eval δ (fun x => derivation_tail_field_eq_zero δ d1 (hκ.k x)) hDeltaSEqS
  have hK := hF.shiftDerivation δ fun x => ⟨_, hDerivResult x⟩
  have hEvalScaledX : polyExtEval j s (C c₀ * X) = T 0 := by rw [map_mul, poly_ext_eval_C, poly_ext_eval_X, e0, hs]
  set transformedJ : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have hWFactorization : w = w₀ * polyExtEval j s transformedJ := by
    have : polyExtEval j s (J.divX.comp (C c₀ * X)) = polyExtEval j (T 0) J.divX := by rw [← hEvalScaledX]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, poly_ext_eval_X, ← hJSpec]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, poly_ext_eval_X, poly_ext_eval_C, e0]
    linear_combination polyExtEval j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have hNeZero14 : transformedJ ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have hConjugateQuotientMem : ∀ g : L ≃ₐ[baseKernel T] L, g (productOperator δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, hValSEqValTZero]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (productOperator δ Λ f) / s ^ k) hNeZero14 fun π hπ hPiAux => by
    suffices ∃ V, Over (polyExtEval j s) π V ∧ ∀ g : L ≃ₐ[baseKernel T] L, g (productOperator δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, hsMemBaseKernel⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.of_dvd5 prime_X hπ dX, hConjugateQuotientMem⟩
    obtain ⟨V, hV⟩ := exists_valuation_over_prime _ L (polyExtEval j s) π hF.inj hπ
    refine ⟨V, hV, fun g => mem_of_unit_mul_mem4 (w := s ^ k) (by
      have := hV.scaleParameter dX
      rw [poly_ext_eval_X] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => comap_mem g (hkLeM2 T (hκ.k x)) (by simpa using (hV (C x)).1)
    have hTZeroMemComap : T 0 ∈ V.comap (g : L →+* L) := comap_mem g (var_mem_adjoin T 0) (hEvalScaledX ▸ (hV _).1)
    by_cases hDvdConst : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => w0 (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd hDvdConst (C_ne_zero.2 c0)
      have ld := (hV.additional_joint_input_proof hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).derivation_valuation_le δ
        (hV.valuation_derivation_le_of_over hF hπ δ (fun x => hDerivResult x ▸ (hV _).1) (by rw [hDerivResult, derivative_of_natDegree_zero hd]; simp))
      rw [← diff_op_comm_alg_equiv δ g (derivation_commutes_algEquiv δ hK g), ← V.valuation_le_one_iff]
      exact (valuation_diff_op_le δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 hTZeroMemComap)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 hTZeroMemComap (comap_mem g (inv_mem (mul_mem (var_mem_adjoin T 0) hw)) ?_))
      have u1 := hV.scaleParameter hDvdConst
      have hMappedX := hV.scaleParameter dX
      rw [poly_ext_eval_C, e0] at u1; rw [poly_ext_eval_X] at hMappedX
      rw [← V.valuation_le_one_iff, map_inv₀, hWFactorization, hs, map_mul, map_mul, map_mul, u1, hMappedX, hV.scaleParameter hPiAux]; simp
  refine h.exists_preimage_of_integral_residue hκ hStrictBound hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have hQuotientSumMem : ∑ i ∈ B, g i (productOperator δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => hConjugateQuotientMem _
  have hQuotientSumRescale : ∑ i ∈ B, g i (productOperator δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (productOperator δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ transformedJ - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one transformedJ m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (productOperator δ Λ f) / s ^ k
  have e : polyExtEval j s transformedJ ^ m * a - w₀ ^ k * c = (polyExtEval j s transformedJ ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (productOperator δ Λ f) / T 0 ^ k - c) := by
    linear_combination hQuotientSumRescale
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hQuotientSumMem)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end Siegel2.FrobeniusProjectiveFiltration
