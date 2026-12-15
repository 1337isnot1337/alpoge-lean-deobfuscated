import MordellPlaneCurves.ValuationCore

/-!
# Cartier operator, `p`-basis expansions, and trace commutation

Standalone translation of project 11 Cartier-operator modules:
- `P.M24544` (lines 1–24): `p`-basis expansion coefficients `cartierCoeffs` and Cartier operator `cartierOp`
- `P.M74169` (lines 1–269): unique `p`-basis expansion, additivity, `p`-power linearity, and polynomial evaluation
- `P.M49547` (lines 1–183): vanishing on derivations, change-of-parameter formula, and kernel characterization
- `P.M66750` (lines 1–65): commutation of the Cartier operator with the field trace
-/

noncomputable section

open MordellPlaneCurvesReading.FunctionField IntermediateField
open scoped WithZero

namespace MordellPlaneCurvesReading

-- Project 11 · P.M24544 · lines 12–24
section CartierDefs

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

-- Project 11 · P.M24544 · lines 16–19 · w964422
omit [IsAlgClosed k] [HasParameter k F] in
open Classical in
/-- Coefficients `(c₀, ..., c_{p-1})` in the unique expansion `h = ∑ i, c i ^ p * x ^ i`,
or `0` when no unique expansion exists. -/
def cartierCoeffs (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

-- Project 11 · P.M24544 · lines 21–22 · w413698
omit [IsAlgClosed k] [HasParameter k F] in
/-- Cartier operator `C_x(h)` extracting the `(p - 1)`-st `p`-basis coefficient `c_{p-1}`. -/
def cartierOp (x h : F) : F :=
  cartierCoeffs p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end CartierDefs

-- Project 11 · P.M74169 · lines 12–269
section PExpansionAndProperties

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

-- Project 11 · P.M74169 · lines 16–17
private def HasPExpansion (x h : F) : Prop :=
  ∃ c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)

-- Project 11 · P.M74169 · lines 19–26
omit [IsAlgClosed k] [HasParameter k F] [CharP F p] in
private theorem mul_pow_eq_sum_single (g : F) (j : Fin p) :
    g ^ p * x ^ (j : ℕ) = ∑ i : Fin p, (Pi.single j g : Fin p → F) i ^ p * x ^ (i : ℕ) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb, zero_pow (Fact.out : p.Prime).ne_zero]
  · simp

-- Project 11 · P.M74169 · lines 28–30
omit [IsAlgClosed k] [HasParameter k F] [CharP F p] in
private theorem hasPExpansion_zero : HasPExpansion p x (0 : F) :=
  ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

-- Project 11 · P.M74169 · lines 32–37
omit [IsAlgClosed k] [HasParameter k F] in
private theorem hasPExpansion_add {h h' : F} (hh : HasPExpansion p x h)
    (hh' : HasPExpansion p x h') : HasPExpansion p x (h + h') := by
  obtain ⟨c, rfl⟩ := hh
  obtain ⟨c', rfl⟩ := hh'
  exact ⟨c + c', by simp [add_pow_char, add_mul, Finset.sum_add_distrib]⟩

-- Project 11 · P.M74169 · lines 39–43
omit [IsAlgClosed k] [HasParameter k F] [Fact p.Prime] [CharP F p] in
private theorem hasPExpansion_pow_mul (f : F) {h : F} (hh : HasPExpansion p x h) :
    HasPExpansion p x (f ^ p * h) := by
  obtain ⟨c, rfl⟩ := hh
  exact ⟨fun i => f * c i, by simp [Finset.mul_sum, mul_pow, mul_assoc]⟩

-- Project 11 · P.M74169 · lines 45–54
omit [IsAlgClosed k] [HasParameter k F] in
private theorem hasPExpansion_sum {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, HasPExpansion p x (g i)) : HasPExpansion p x (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPExpansion_zero p (x := x)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasPExpansion_add p (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

-- Project 11 · P.M74169 · lines 56–63
omit [IsAlgClosed k] [HasParameter k F] [CharP F p] in
private theorem hasPExpansion_pow_mul_pow (g : F) (n : ℕ) :
    HasPExpansion p x (g ^ p * x ^ n) := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨Pi.single ⟨n % p, Nat.mod_lt n hp⟩ (g * x ^ (n / p)), ?_⟩
  rw [← mul_pow_eq_sum_single]
  conv_lhs => rw [← Nat.div_add_mod n p]
  simp only [mul_pow, pow_add, ← pow_mul, mul_comm (n / p) p, mul_assoc]

-- Project 11 · P.M74169 · lines 65–72
omit [IsAlgClosed k] [HasParameter k F] in
private theorem hasPExpansion_pow_mul_right (m : ℕ) {h : F} (hh : HasPExpansion p x h) :
    HasPExpansion p x (x ^ m * h) := by
  obtain ⟨c, rfl⟩ := hh
  rw [Finset.mul_sum]
  refine hasPExpansion_sum p _ _ fun i _ => ?_
  rw [mul_left_comm, ← pow_add]
  exact hasPExpansion_pow_mul_pow p (c i) _

-- Project 11 · P.M74169 · lines 74–82
omit [HasParameter k F] in
private theorem hasPExpansion_aeval_mul (R : Polynomial k) {h : F}
    (hh : HasPExpansion p x h) : HasPExpansion p x (Polynomial.aeval x R * h) := by
  induction R using Polynomial.induction_on' with
  | add R S hR hS => rw [map_add, add_mul]; exact hasPExpansion_add p hR hS
  | monomial n a =>
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
    rw [Polynomial.aeval_monomial, map_pow, mul_assoc]
    exact hasPExpansion_pow_mul p _ (hasPExpansion_pow_mul_right p n hh)

-- Project 11 · P.M74169 · lines 84–112
omit [HasParameter k F] in
private theorem hasPExpansion_of_separating (hx : isSeparatingParameter k x) (h : F) :
    HasPExpansion p x h := by
  have := hx.2
  have htop := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := k⟮x⟯) (E := F) p 1
    (v := id) (by rw [Set.range_id, Submodule.span_univ])
  have hmem : h ∈ Submodule.span k⟮x⟯ (Set.range fun y : F => id y ^ p ^ 1) := by
    rw [htop]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    simpa using hasPExpansion_pow_mul_pow p (x := x) f 0
  | zero => exact hasPExpansion_zero p
  | add y z _ _ hy hz => exact hasPExpansion_add p hy hz
  | smul a y _ hy =>
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : F)).1 a.2
    have ha : (a : F) =
        ((Polynomial.aeval x s)⁻¹) ^ p * Polynomial.aeval x (r * s ^ (p - 1)) := by
      rw [hrs, map_mul, map_pow]
      by_cases hs : Polynomial.aeval x s = 0
      · simp [hs, zero_pow (Fact.out : p.Prime).ne_zero]
      · have hp := (Fact.out : p.Prime).pos
        have e : Polynomial.aeval x s ^ p =
            Polynomial.aeval x s ^ (p - 1) * Polynomial.aeval x s := by
          rw [← pow_succ, Nat.sub_add_cancel hp]
        rw [inv_pow, e]
        field_simp
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ha, mul_assoc]
    exact hasPExpansion_pow_mul p _ (hasPExpansion_aeval_mul p _ hy)

-- Project 11 · P.M74169 · lines 114–148
omit [IsAlgClosed k] [HasParameter k F] [Fact p.Prime] in
private theorem eq_zero_of_sum_deriv_zero (D : Derivation k F F) (hD : D x = 1) :
    ∀ n, n ≤ p → ∀ a : ℕ → F, (∀ i, D (a i) = 0) →
      ∑ i ∈ Finset.range n, a i * x ^ i = 0 → ∀ i < n, a i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn a ha hs
    have hDerivTerm : ∀ i, D (a i * x ^ i) = (i : F) * a i * x ^ (i - 1) := by
      intro i
      rw [Derivation.leibniz, Derivation.leibniz_pow, ha, hD]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
      ring
    have hd := congrArg D hs
    rw [map_sum, map_zero] at hd
    simp only [hDerivTerm] at hd
    rw [Finset.sum_range_succ'] at hd
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel] at hd
    have hb := ih (by omega) (fun i => ((i + 1 : ℕ) : F) * a (i + 1))
      (fun i => by simp [Derivation.leibniz, ha]) (by simpa using hd)
    have hsucc : ∀ i < n, a (i + 1) = 0 := by
      intro i hi
      have hCoeffNeZero : ((i + 1 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p]
        exact fun hdvd => absurd (Nat.le_of_dvd (Nat.succ_pos i) hdvd) (by omega)
      exact (mul_eq_zero.1 (hb i hi)).resolve_left hCoeffNeZero
    have h0 : a 0 = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi =>
        by rw [hsucc i (Finset.mem_range.1 hi), zero_mul]] at hs
      simpa using hs
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact hsucc i (by omega)

-- Project 11 · P.M74169 · lines 150–172 · w892709
/-- Every `h : F` admits a unique `p`-basis expansion `h = ∑ i : Fin p, c i ^ p * x ^ i`
with respect to a separating parameter `x`. -/
theorem existsUnique_p_expansion (hx : isSeparatingParameter k x) (h : F) :
    ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) := by
  obtain ⟨c, hc⟩ := hasPExpansion_of_separating p hx h
  refine ⟨c, hc, fun c' hc' => ?_⟩
  set D := dualDerivation k x
  have hD : D x = 1 := deriv_self_of_separating hx
  have hp := (Fact.out : p.Prime)
  let a : ℕ → F := fun i => if hi : i < p then (c' ⟨i, hi⟩ - c ⟨i, hi⟩) ^ p else 0
  have hsum : ∑ i ∈ Finset.range p, a i * x ^ i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => a i * x ^ i) p]
    have := hc'.symm.trans hc
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    simpa [a, sub_pow_char, sub_mul] using this
  have hD0 : ∀ i, D (a i) = 0 := by
    intro i
    simp only [a]
    split_ifs
    · rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    · exact D.map_zero
  funext i
  have := eq_zero_of_sum_deriv_zero p D hD p le_rfl a hD0 hsum i i.2
  simp only [a, i.2, ↓reduceDIte] at this
  exact (sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 this))

-- Project 11 · P.M74169 · lines 174–178
private theorem cartierCoeffs_eq_of_expansion (hx : isSeparatingParameter k x) {h : F} {c : Fin p → F}
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) : cartierCoeffs p x h = c := by
  have hu := existsUnique_p_expansion p hx h
  simp only [cartierCoeffs, hu, ↓reduceDIte]
  exact hu.unique hu.exists.choose_spec hc

-- Project 11 · P.M74169 · line 180
private def topFin : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

-- Project 11 · P.M74169 · lines 182–184
private theorem cartierOp_eq_coeff_top (hx : isSeparatingParameter k x) {h : F} {c : Fin p → F}
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) : cartierOp p x h = c (topFin p) := by
  rw [cartierOp, cartierCoeffs_eq_of_expansion p hx hc]; rfl

-- Project 11 · P.M74169 · lines 186–192 · w301947
/-- Additivity of the Cartier operator `cartierOp p x`. -/
theorem cartierOp_add (hx : isSeparatingParameter k x) (h h' : F) :
    cartierOp p x (h + h') = cartierOp p x h + cartierOp p x h' := by
  obtain ⟨c, hc⟩ := hasPExpansion_of_separating p hx h
  obtain ⟨c', hc'⟩ := hasPExpansion_of_separating p hx h'
  rw [cartierOp_eq_coeff_top p hx hc, cartierOp_eq_coeff_top p hx hc',
    cartierOp_eq_coeff_top p hx (c := c + c')]
  · rfl
  · rw [hc, hc']; simp [add_pow_char, add_mul, Finset.sum_add_distrib]

-- Project 11 · P.M74169 · lines 194–198 · w481417
/-- `p`-power semilinearity of the Cartier operator: `C_x(f^p * h) = f * C_x(h)`. -/
theorem cartierOp_pow_mul (hx : isSeparatingParameter k x) (f h : F) :
    cartierOp p x (f ^ p * h) = f * cartierOp p x h := by
  obtain ⟨c, hc⟩ := hasPExpansion_of_separating p hx h
  rw [cartierOp_eq_coeff_top p hx hc, cartierOp_eq_coeff_top p hx (c := fun i => f * c i)]
  rw [hc]; simp [Finset.mul_sum, mul_pow, mul_assoc]

-- Project 11 · P.M74169 · lines 200–202
private theorem cartierOp_pow_mul_single (hx : isSeparatingParameter k x) (g : F) (j : Fin p) :
    cartierOp p x (g ^ p * x ^ (j : ℕ)) = (Pi.single j g : Fin p → F) (topFin p) :=
  cartierOp_eq_coeff_top p hx (mul_pow_eq_sum_single p g j)

-- Project 11 · P.M74169 · lines 204–206 · w505093
/-- Normalization of the Cartier operator: `C_x(x ^ (p - 1)) = 1`. -/
theorem cartierOp_pow_pred (hx : isSeparatingParameter k x) :
    cartierOp p x (x ^ (p - 1)) = 1 := by
  have := cartierOp_pow_mul_single p hx 1 (topFin p)
  simpa [topFin] using this

-- Project 11 · P.M74169 · lines 208–254
private theorem exists_cartierOp_aeval (hx : isSeparatingParameter k x) (q : Polynomial k) :
    ∃ r : Polynomial k, (∀ i, r.coeff i ^ p = q.coeff (p * i + p - 1)) ∧
      cartierOp p x (Polynomial.aeval x q) = Polynomial.aeval x r := by
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  have hp := (Fact.out : p.Prime)
  induction q using Polynomial.induction_on' with
  | add q q' hq hq' =>
    obtain ⟨r, hr, hEval⟩ := hq
    obtain ⟨r', hr', hEval'⟩ := hq'
    refine ⟨r + r', fun i => ?_, ?_⟩
    · simp [add_pow_char, hr, hr']
    · rw [map_add, cartierOp_add p hx, hEval, hEval', map_add]
  | monomial m a =>
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
    have hm := Nat.div_add_mod m p
    have hModLt := Nat.mod_lt m hp.pos
    have hMonomial : Polynomial.aeval x (Polynomial.monomial m (b ^ p)) =
        (algebraMap k F b * x ^ (m / p)) ^ p * x ^ ((⟨m % p, hModLt⟩ : Fin p) : ℕ) := by
      rw [Polynomial.aeval_monomial, map_pow, mul_pow, ← pow_mul, mul_assoc, ← pow_add,
        mul_comm (m / p) p, hm]
    rw [hMonomial, cartierOp_pow_mul_single p hx]
    by_cases hj : m % p = p - 1
    · refine ⟨Polynomial.monomial (m / p) b, fun i => ?_, ?_⟩
      · simp only [Polynomial.coeff_monomial]
        by_cases hi : m / p = i
        · subst hi
          have e : (m = p * (m / p) + p - 1) = True := eq_true (by omega)
          simp only [↓reduceIte, e]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hi), ite_eq_right_iff.2, zero_pow hp.ne_zero]
          intro h
          exfalso
          apply hi
          have h2 : p * i + (p - 1) = p * (m / p) + (p - 1) := by omega
          exact (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h2)).symm
      · rw [Polynomial.aeval_monomial]
        have : (⟨m % p, hModLt⟩ : Fin p) = topFin p := Fin.ext hj
        rw [this, Pi.single_eq_same]
    · refine ⟨0, fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_zero, zero_pow hp.ne_zero, Polynomial.coeff_monomial, eq_comm,
          ite_eq_right_iff]
        intro h
        exfalso
        apply hj
        have h2 : m = p - 1 + p * i := by omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · have : (⟨m % p, hModLt⟩ : Fin p) ≠ topFin p := fun h => hj (Fin.ext_iff.1 h)
        rw [Pi.single_eq_of_ne' this, map_zero]

-- Project 11 · P.M74169 · lines 256–267 · w822650
/-- Action of the Cartier operator on polynomials in `x`. -/
theorem cartierOp_aeval (hx : isSeparatingParameter k x) (q r : Polynomial k)
    (hr : ∀ i, r.coeff i ^ p = q.coeff (p * i + p - 1)) :
    cartierOp p x (Polynomial.aeval x q) = Polynomial.aeval x r := by
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  obtain ⟨r', hr', hc⟩ := exists_cartierOp_aeval p hx q
  rw [hc]
  congr 1
  ext i
  have := (hr' i).trans (hr i).symm
  rw [← sub_eq_zero, ← sub_pow_char, pow_eq_zero_iff (Fact.out : p.Prime).ne_zero,
    sub_eq_zero] at this
  exact this

end PExpansionAndProperties

-- Project 11 · P.M49547 · lines 12–183
section CartierDerivationsAndKernel

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

-- Project 11 · P.M49547 · lines 16–18
omit [IsAlgClosed k] [HasParameter k F] [Fact p.Prime] in
private theorem deriv_pow_char (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

-- Project 11 · P.M49547 · lines 20–23
omit [IsAlgClosed k] [HasParameter k F] [Algebra k F] in
private theorem natCast_pow_char (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

-- Project 11 · P.M49547 · lines 25–30
omit [Fact p.Prime] in
private theorem dualDerivation_pow_mul_pow (hx : isSeparatingParameter k x) (c : F) (n : ℕ) :
    dualDerivation k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, deriv_pow_char p (dualDerivation k x) c, Derivation.leibniz_pow,
    deriv_self_of_separating hx]
  simp [smul_eq_mul, nsmul_eq_mul]

-- Project 11 · P.M49547 · lines 32–38
private theorem cartierOp_eq_top_coeff (hx : isSeparatingParameter k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    cartierOp p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := existsUnique_p_expansion p hx h
  unfold cartierOp cartierCoeffs
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

-- Project 11 · P.M49547 · lines 40–43
private theorem cartierOp_zero (hx : isSeparatingParameter k x) : cartierOp p x 0 = 0 := by
  have h := cartierOp_add p hx 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

-- Project 11 · P.M49547 · lines 45–47
private theorem cartierOp_sum (hx : isSeparatingParameter k x) {ι : Type} (s : Finset ι)
    (f : ι → F) : cartierOp p x (∑ i ∈ s, f i) = ∑ i ∈ s, cartierOp p x (f i) :=
  map_sum (AddMonoidHom.mk' (cartierOp p x) (cartierOp_add p hx)) f s

-- Project 11 · P.M49547 · lines 49–52
private theorem cartierOp_natCast_mul (hx : isSeparatingParameter k x) (n : ℕ) (h : F) :
    cartierOp p x (n * h) = n * cartierOp p x h := by
  conv_lhs => rw [← natCast_pow_char p n]
  exact cartierOp_pow_mul p hx _ h

-- Project 11 · P.M49547 · lines 54–65
private theorem cartierOp_pow_eq_zero (hx : isSeparatingParameter k x) {m : ℕ}
    (hm : m < p - 1) : cartierOp p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [cartierOp_eq_top_coeff p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

-- Project 11 · P.M49547 · lines 67–74 · w930913
/-- The Cartier operator vanishes on exact derivatives `dualDerivation k x u`. -/
theorem cartierOp_deriv_eq_zero (hx : isSeparatingParameter k x) (u : F) :
    cartierOp p x (dualDerivation k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := existsUnique_p_expansion p hx u
  rw [hc, map_sum, cartierOp_sum p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dualDerivation_pow_mul_pow p hx, cartierOp_pow_mul p hx, cartierOp_natCast_mul p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [cartierOp_pow_eq_zero p hx (by omega), mul_zero, mul_zero]

-- Project 11 · P.M49547 · lines 76–85
private theorem cartierOp_pow_mul_deriv_eq_zero (hx : isSeparatingParameter k x) (u : F)
    {i : ℕ} (hi : i < p - 1) : cartierOp p x (u ^ i * dualDerivation k x u) = 0 := by
  have hCoeffNeZero : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * dualDerivation k x u) =
      dualDerivation k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (cartierOp p x) key
  rw [cartierOp_natCast_mul p hx, cartierOp_deriv_eq_zero p hx] at this
  exact (mul_eq_zero.mp this).resolve_left hCoeffNeZero

-- Project 11 · P.M49547 · lines 87–88
variable (k) in
private def cartierDerivFun (x f : F) : F :=
  cartierOp p x (f ^ (p - 1) * dualDerivation k x f)

-- Project 11 · P.M49547 · lines 90–99
private theorem cartierDerivFun_mul (hx : isSeparatingParameter k x) (f g : F) :
    cartierDerivFun k p x (f * g) =
      f * cartierDerivFun k p x g + g * cartierDerivFun k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * dualDerivation k x (f * g) =
      f ^ p * (g ^ (p - 1) * dualDerivation k x g) +
        g ^ p * (f ^ (p - 1) * dualDerivation k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [cartierDerivFun]
  rw [e, cartierOp_add p hx, cartierOp_pow_mul p hx, cartierOp_pow_mul p hx]

-- Project 11 · P.M49547 · lines 101–115
private theorem cartierDerivFun_one_add (hx : isSeparatingParameter k x) (u : F) :
    cartierDerivFun k p x (1 + u) = cartierDerivFun k p x u := by
  simp only [cartierDerivFun]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    cartierOp_sum p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb hbNe
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * dualDerivation k x u =
        ((p - 1).choose b : F) * (u ^ b * dualDerivation k x u) := by ring
    rw [e, cartierOp_natCast_mul p hx, cartierOp_pow_mul_deriv_eq_zero p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

-- Project 11 · P.M49547 · lines 117–126
private theorem cartierDerivFun_add (hx : isSeparatingParameter k x) (f g : F) :
    cartierDerivFun k p x (f + g) = cartierDerivFun k p x f + cartierDerivFun k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [cartierDerivFun, cartierOp_zero p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, cartierDerivFun_mul p hx, cartierDerivFun_one_add p hx]
    conv_rhs => rw [e2, cartierDerivFun_mul p hx]
    ring

-- Project 11 · P.M49547 · lines 128–138
private def cartierDerivation (hx : isSeparatingParameter k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := cartierDerivFun k p x
      map_add' := cartierDerivFun_add p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [cartierDerivFun_mul p hx]
        simp [cartierDerivFun, Derivation.map_algebraMap, cartierOp_zero p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact cartierDerivFun_mul p hx f g

-- Project 11 · P.M49547 · lines 140–148
private theorem cartierOp_pow_pred_mul_deriv (hx : isSeparatingParameter k x) (t : F) :
    cartierOp p x (t ^ (p - 1) * dualDerivation k x t) = dualDerivation k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (derivation_eq_smul_normalized hx (cartierDerivation p hx))
  have h1 : cartierDerivation p hx x = 1 := by
    change cartierOp p x (x ^ (p - 1) * dualDerivation k x x) = 1
    rw [deriv_self_of_separating hx, mul_one, cartierOp_pow_pred p hx]
  simp only [h1, one_smul] at h
  exact h

-- Project 11 · P.M49547 · lines 150–162 · w132332
/-- Change-of-parameter formula for the Cartier operator:
`C_x(h * dt/dx) = C_t(h) * dt/dx`. -/
theorem cartierOp_mul_deriv {t : F} (hx : isSeparatingParameter k x)
    (ht : isSeparatingParameter k t) (h : F) :
    cartierOp p x (h * dualDerivation k x t) = cartierOp p t h * dualDerivation k x t := by
  obtain ⟨c, hc, -⟩ := existsUnique_p_expansion p ht h
  rw [cartierOp_eq_top_coeff p ht c hc, hc, Finset.sum_mul, cartierOp_sum p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, cartierOp_pow_mul p hx, cartierOp_pow_pred_mul_deriv p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, cartierOp_pow_mul p hx, cartierOp_pow_mul_deriv_eq_zero p hx t hi', mul_zero]
  · simp

-- Project 11 · P.M49547 · lines 164–181 · w794051
/-- Kernel characterization for the Cartier operator: `C_x(h) = 0` iff `h = du/dx` for some `u`. -/
theorem cartierOp_eq_zero_iff_exists_deriv (hx : isSeparatingParameter k x) (h : F) :
    cartierOp p x h = 0 ↔ ∃ u : F, h = dualDerivation k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ cartierOp_deriv_eq_zero p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := existsUnique_p_expansion p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← cartierOp_eq_top_coeff p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dualDerivation_pow_mul_pow p hx, Nat.add_sub_cancel, mul_pow, inv_pow, natCast_pow_char p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have hIdxNeZero : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end CartierDerivationsAndKernel

-- Project 11 · P.M66750 · lines 12–63
section FieldTrace

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [HasParameter k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

-- Project 11 · P.M66750 · lines 18–24
omit [Fact p.Prime] [IsAlgClosed k] [HasParameter k F] in
private theorem cartierCoeffs_eq_of_unique {L : Type} [Field L] [CharP L p] {y h : L}
    {c : Fin p → L} (hu : ∃! c : Fin p → L, h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ))
    (hc : h = ∑ i : Fin p, c i ^ p * y ^ (i : ℕ)) : cartierCoeffs p y h = c := by
  unfold cartierCoeffs
  split_ifs
  exact hu.unique hu.exists.choose_spec hc

-- Project 11 · P.M66750 · lines 26–40
omit [IsAlgClosed k] [HasParameter k F] in
private theorem trace_pow_char {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] [CharP K p] (a : L) :
    Algebra.trace K L (a ^ p) = Algebra.trace K L a ^ p := by
  by_cases hfin : FiniteDimensional K L
  · have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [trace_eq_sum_embeddings (E := AlgebraicClosure K), (algebraMap K _).map_pow,
      trace_eq_sum_embeddings (E := AlgebraicClosure K), sum_pow_char]
    simp_rw [map_pow]
  · have hb : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) :=
      fun ⟨_, ⟨b⟩⟩ => hfin (Module.Basis.finiteDimensional_of_finite b)
    simp only [Algebra.trace_eq_zero_of_not_exists_basis K hb, LinearMap.zero_apply,
      zero_pow (Fact.out : p.Prime).ne_zero]

-- Project 11 · P.M66750 · lines 42–61 · w782097
/-- The Cartier operator commutes with the field trace `Algebra.trace k⟮x⟯ F`. -/
theorem trace_cartierOp {x : F} (hx : isSeparatingParameter k x) [HasParameter k k⟮x⟯]
    (w : k⟮x⟯) (hwK : isSeparatingParameter k w) (hwF : isSeparatingParameter k (w : F))
    (h : F) :
    Algebra.trace k⟮x⟯ F (cartierOp p (w : F) h) = cartierOp p w (Algebra.trace k⟮x⟯ F h) := by
  have := hx.2
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  obtain ⟨c, hc, -⟩ := existsUnique_p_expansion p hwF h
  have hcx : cartierCoeffs p (w : F) h = c :=
    cartierCoeffs_eq_of_unique p (existsUnique_p_expansion p hwF h) hc
  have hTraceExp : Algebra.trace k⟮x⟯ F h = ∑ i : Fin p,
      Algebra.trace k⟮x⟯ F (c i) ^ p * w ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : (w : F) ^ (i : ℕ) = algebraMap k⟮x⟯ F (w ^ (i : ℕ)) := by
      rw [map_pow]
      rfl
    rw [hxi, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, trace_pow_char, mul_comm]
  have hu := existsUnique_p_expansion p hwK (Algebra.trace k⟮x⟯ F h)
  unfold cartierOp
  rw [cartierCoeffs_eq_of_unique p hu hTraceExp, hcx]

end FieldTrace

end MordellPlaneCurvesReading
