/- Reading edition
Develops lattice translation rules for theta coordinates, bilinearity of the symplectic
pairing, character identities, and proportionality under addition laws, then proves
proportional torsion points lie in the lattice.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.B.BihomogeneousEvaluationScaling
import P.AdditionalResults.G.GenusTwoThetaSquareProducts
import P.AdditionalResults.L.LevelFourThetaParametrization

namespace ThetaArithmetic.T.ThetaInjectivity

open Matrix MvPolynomial Transcendence.K Torsion5
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RatCharSpace (Fin g) → k}

open TwistedTheta in
theorem thetaCoord_add_lattice (h : AbstractTheta r e θ) {m : ℕ} (m0 : m ≠ 0) (a : RatCharSpace (Fin g)) {l} (hl : l ∈ intLattice (Fin g)) :
    levelThetaCoord m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + hyPolar a l)) • levelThetaCoord m e θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * hf3 _ (hpq2 b) l = z := by
    obtain ⟨w, rfl⟩ := mem_int_lattice_iff.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, nsmul_torsion_rep m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← rat_symp_eq_bilin, hyPolar, hApprox13, dotProduct]⟩
  rw [Pi.smul_apply, levelThetaCoord, levelThetaCoord, smul_add, add_right_comm, h.remaining_condition _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)), ← char_two_mul_int h z, ← h.add,
    ← hz]
  congr 2
  simp only [rat_symp_eq_bilin, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem addition_law_proportional_product {T I : Type} [AddCommGroup T] {x : T → I → k} (h : HasBihomogeneousAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, BihomogeneousScaling.scale_transfer_props h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev integerSubgroup : AddSubgroup ℚ := AddSubgroup.zmultiples 1

theorem mem_integers_iff {t : ℚ} : t ∈ integerSubgroup ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

theorem mem_int_lattice_iff {a : RatCharSpace (Fin g)} : a ∈ intLattice (Fin g) ↔ (∀ i, a.1 i ∈ integerSubgroup) ∧ ∀ i, a.2 i ∈ integerSubgroup := by
  simp only [intLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

theorem dot_product_integral_of_integral {u v : Fin g → ℚ} (hu : ∀ i, u i ∈ integerSubgroup) (hWitness : ∀ i, v i ∈ integerSubgroup) : u ⬝ᵥ v ∈ integerSubgroup :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := mem_integers_iff.1 (hu i)
    obtain ⟨y, hy⟩ := mem_integers_iff.1 (hWitness i)
    exact mem_integers_iff.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

theorem symplectic_pairing_integral {a b : RatCharSpace (Fin g)} (ha : a ∈ intLattice (Fin g)) (hb : b ∈ intLattice (Fin g)) : hyPolar a b ∈ integerSubgroup :=
  sub_mem (dot_product_integral_of_integral (mem_int_lattice_iff.1 ha).1 (mem_int_lattice_iff.1 hb).2) (dot_product_integral_of_integral (mem_int_lattice_iff.1 ha).2 (mem_int_lattice_iff.1 hb).1)

theorem mem_lattice_of_pairing_integral {a : RatCharSpace (Fin g)} (h : ∀ w ∈ intLattice (Fin g), hyPolar w a ∈ integerSubgroup) : a ∈ intLattice (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ integerSubgroup := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine mem_int_lattice_iff.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [hyPolar] using h (0, Pi.single i 1) (mem_int_lattice_iff.2 ⟨fun _ => zero_mem _, s i⟩)
  · simpa [hyPolar] using h (Pi.single i 1, 0) (mem_int_lattice_iff.2 ⟨s i, fun _ => zero_mem _⟩)

theorem pairing_smul_left2 (t : ℚ) (a b : RatCharSpace (Fin g)) : hyPolar (t • a) b = t * hyPolar a b := by
  simp [hyPolar, mul_sub]

theorem pairing_smul_right2 (t : ℚ) (a b : RatCharSpace (Fin g)) : hyPolar a (t • b) = t * hyPolar a b := by
  simp [hyPolar, mul_sub]

theorem pairing_add_left2 (a a' b : RatCharSpace (Fin g)) : hyPolar (a + a') b = hyPolar a b + hyPolar a' b := by
  simp only [hyPolar, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem ratSymp_antisymm (a b : RatCharSpace (Fin g)) : hyPolar a b = -hyPolar b a := by
  simp only [hyPolar, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem pairing_zero_left2 (b : RatCharSpace (Fin g)) : hyPolar 0 b = 0 := by simp [hyPolar]

theorem exists_torsion_rep_mod {M : ℕ} (hM : M ≠ 0) {u : RatCharSpace (Fin g)} (hu : M • u ∈ intLattice (Fin g)) :
    ∃ b : LayeredIndex (Fin g) M, u - hpq2 b ∈ intLattice (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ integerSubgroup → ∃ j : Fin M, t - (j : ℚ) / M ∈ integerSubgroup := fun t ht => by
    obtain ⟨z, hz⟩ := mem_integers_iff.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, mem_integers_iff.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((mem_int_lattice_iff.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((mem_int_lattice_iff.1 hu).2 i)
  exact ⟨(b₁, b₂), mem_int_lattice_iff.2 ⟨h₁, h₂⟩⟩

section
variable (h : AbstractTheta r e θ)
include h

theorem constantCoeff_eq_one : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem char_mul_neg_eq_one (t : ℚ) : e t * e (-t) = 1 := by rw [← h.add, add_neg_cancel, constantCoeff_eq_one h]

theorem ne_zero3 (t : ℚ) : e t ≠ 0 := left_ne_zero_of_mul_eq_one (char_mul_neg_eq_one h t)

theorem char_nat_mul_eq_pow (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [constantCoeff_eq_one h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem char_int_mul_eq_one_iff (z : ℤ) (t : ℚ) : e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← char_nat_mul_eq_pow h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := char_mul_neg_eq_one h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

theorem char_two_mul_int {t : ℚ} (ht : t ∈ integerSubgroup) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := mem_integers_iff.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, char_int_mul_eq_one_iff h, this, one_pow]

theorem mem_integers_of_mul_mem (he : HasPrimitiveRootValues e) {m : ℕ} (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ integerSubgroup)
    (h₁ : e (2 * t) = 1) : t ∈ integerSubgroup := by
  obtain ⟨z, hz⟩ := mem_integers_iff.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by rw [hz]; field_simp, char_int_mul_eq_one_iff h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact mem_integers_iff.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

theorem mem_intLattice_of_levelThetaCoord_eq_smul_zero (h₀ : (r : k) ≠ 0) (hs : NonvanishingOnTorsionCosets r θ) (he : HasPrimitiveRootValues e) {a : RatCharSpace (Fin g)}
    (ha : r • a ∈ intLattice (Fin g)) {c : k} (hc : levelThetaCoord (r ^ 2) e θ a = c • levelThetaCoord (r ^ 2) e θ 0) :
    a ∈ intLattice (Fin g) := by
  have hrNe : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hrNe
  have hl : r ^ 2 • a ∈ intLattice (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ intLattice (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * hyPolar u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, hBetaBound, hBetaSpec⟩ := hs u
    obtain ⟨b, hb⟩ := exists_torsion_rep_mod (pow_ne_zero 2 hrNe) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem hBetaBound r))
    have p1 := h.remaining_condition (hpq2 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (hpq2 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ hBetaSpec)
    have hCoordEq := congrFun hc b
    simp only [levelThetaCoord, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at hCoordEq
    rw [add_comm, h.remaining_condition _ _ hl, ratSymp_antisymm _ 0, pairing_zero_left2, neg_zero, constantCoeff_eq_one h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at hCoordEq
    have hSympMem : hyPolar β (r ^ 2 • a) ∈ integerSubgroup := by
      have := symplectic_pairing_integral hBetaBound ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, pairing_smul_left2, ← pairing_smul_right2, Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have hDiffMem := char_two_mul_int h (sub_mem (symplectic_pairing_integral hb hl) hSympMem)
    have hSympEq : hyPolar u (r ^ 2 • a) = hyPolar (hpq2 b) (r ^ 2 • a) +
        (hyPolar (u + β - hpq2 b) (r ^ 2 • a) - hyPolar β (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← pairing_add_left2, add_sub_cancel, pairing_add_left2, add_sub_cancel_right]
    rw [hSympEq, mul_add, h.add, hDiffMem, mul_one, ← hCoordEq, h.add, two_mul, h.add]
    ring
  have hKeyZero := key 0 (by simp)
  rw [pairing_zero_left2, mul_zero, constantCoeff_eq_one h, mul_one] at hKeyZero
  refine mem_lattice_of_pairing_integral fun w hw => mem_integers_of_mul_mem h he h₀ ?_ ?_
  · rw [← pairing_smul_right2, Nat.cast_smul_eq_nsmul]
    exact symplectic_pairing_integral hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← hKeyZero, mul_eq_left₀ (ne_zero3 h _), pairing_smul_left2, ← Nat.cast_smul_eq_nsmul ℚ, pairing_smul_right2, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem exists_proportional_translate {T I : Type} [AddCommGroup T] {x : T → I → k} (h : HasBihomogeneousAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, addition_law_proportional_product h e]
  ring

theorem inj (h : AbstractTheta r e θ) (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : NonvanishingOnTorsionCosets r θ) (he : HasPrimitiveRootValues e)
    {a : RatCharSpace (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ intLattice (Fin g)) {c : k}
    (hc : levelThetaCoord (r ^ 2) e θ a = c • levelThetaCoord (r ^ 2) e θ 0) : a ∈ intLattice (Fin g) := by
  have L := level_square_coords_addition_law h hr.two_le h₀ hs
  have remaining_condition := fun a l hl => thetaCoord_add_lattice h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => mem_intLattice_of_levelThetaCoord_eq_smul_zero h h₀ hs he (a := a) ha (c := c) hc
  generalize levelThetaCoord (r ^ 2) e θ = x at L remaining_condition st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => exists_proportional_translate L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := addition_law_proportional_product L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have hCoordEq26 := q w w
    have hRemaining2 := q w (y - w)
    rw [e1, sub_self] at hCoordEq26
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at hRemaining2
    rw [hCoordEq26, hRemaining2]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have hCPow : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (remaining_condition 0 _ ha))
  rw [div_self z0, one_pow, mul_one, pairing_zero_left2, add_zero] at K1
  have four : r ^ 4 • a ∈ intLattice (Fin g) := mem_lattice_of_pairing_integral fun l hl => mem_integers_of_mul_mem h he hm (by
    rw [← pairing_smul_right2, Nat.cast_smul_eq_nsmul, smul_comm]
    exact symplectic_pairing_integral hl (nsmul_mem ha _)) (by
    have hCoordEq26 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (remaining_condition _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (ne_zero3 h _), ← hCPow, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, pairing_smul_left2, ← Nat.cast_smul_eq_nsmul ℚ, pairing_smul_right2, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at hCoordEq26
    have hRemaining2 := remaining_condition a l hl
    have hZeroCase := remaining_condition 0 l hl
    have hC0 := hC 0
    rw [add_zero] at hC0
    rw [zero_add, pairing_zero_left2, add_zero] at hZeroCase
    rw [hC, hZeroCase, hC0, smul_smul, smul_smul, hCoordEq26, mul_add, h.add, ratSymp_antisymm a] at hRemaining2
    have hEEq : e ((r ^ 2 : ℕ) ^ 2 * hyPolar l a) = e ((r ^ 2 : ℕ) ^ 2 * -hyPolar l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (ne_zero3 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ hRemaining2)
    have hAddEq := char_mul_neg_eq_one h ((r ^ 2 : ℕ) ^ 2 * hyPolar l a)
    rw [← mul_neg, ← hEEq, ← h.add] at hAddEq
    rw [← hAddEq, ← Nat.cast_smul_eq_nsmul ℚ, pairing_smul_right2]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ intLattice (Fin g) → a ∈ intLattice (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end ThetaArithmetic.T.ThetaInjectivity
