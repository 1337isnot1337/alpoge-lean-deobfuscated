/- Reading edition
Uses quadratic characters and quartic identities to lift theta matches through doubling
and represent matching on each dyadic torsion level by integer matrices.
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
import P.AdditionalResults.D.DyadicThetaProportionalityAddition

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : RatCharSpace n → k} {a a' b b' : RatCharSpace n}
open Torsion5.TwistedTheta

theorem exists_sign_character_of_quartics {G : Type} [AddCommGroup G] {z z' : G → k} {w : k}
    (H : ∀ a b c d γ, a + b + c + d = 2 • γ → z a * z b * z c * z d = w * (z' a * z' b * z' c * z' d))
    (s : ∀ β, ∃ γ, z (β + 2 • γ) ≠ 0) : ∃ (c : k) (χ : G → k), c ≠ 0 ∧ χ 0 = 1 ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x, χ x ^ 2 = 1) ∧ ∀ β, z β = c * χ β * z' β := by
  choose γ s using s
  have e := fun β => H _ _ _ _ (2 • (β + 2 • γ β)) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) +
    (β + 2 • γ β) = _ by module)
  have s' : ∀ β, z' (β + 2 • γ β) ≠ 0 := fun β o => by simpa [o, s β] using e β
  obtain ⟨ρ, r⟩ : ∃ ρ : G → k, ∀ β, z (β + 2 • γ β) = ρ β * z' (β + 2 • γ β) :=
    ⟨_, fun β => (div_mul_cancel₀ _ (s' β)).symm⟩
  have r₀ : ∀ β, ρ β ≠ 0 := fun β => left_ne_zero_of_mul (r β ▸ s β)
  have q : ∀ a b c d δ, a + b + c + d = 2 • δ → ρ a * ρ b * ρ c * ρ d = w := fun a b c d δ u => by
    have := H _ _ _ _ (δ + γ a + γ b + γ c + γ d) (show a + 2 • γ a + (b + 2 • γ b) + (c + 2 • γ c) +
      (d + 2 • γ d) = _ by linear_combination (norm := module) u)
    simp only [r] at this
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (s' a) (s' b)) (s' c)) (s' d)) ?_
    linear_combination this
  have o := r₀ 0
  refine ⟨ρ 0, fun x => ρ x / ρ 0, o, div_self o, fun x y => ?_, fun x => ?_, fun β => ?_⟩
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero (r₀ (x + y)) o) ?_
    linear_combination q (x + y) (x + y) 0 0 (x + y) (by module) - q x y (x + y) 0 (x + y) (by module)
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero o o) ?_
    linear_combination q x x 0 0 x (by module) - q 0 0 0 0 0 (by module)
  · have := H _ _ _ _ (2 • β + 3 • γ β) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) + β = _ by
      module)
    rw [r, ← q β β β β (2 • β) (by module)] at this
    rw [mul_div_cancel₀ _ o]
    refine mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero (r₀ β) (s' β))) ?_
    linear_combination this

theorem of_int_pair_add (x y : (n → ℤ) × (n → ℤ)) : hApprox13 (x + y) = hApprox13 x + hApprox13 y := by ext i <;> simp [hApprox13]

theorem of_int_pair_mem_lattice (x : (n → ℤ) × (n → ℤ)) : hApprox13 x ∈ intLattice n := mem_int_lattice_iff.2 ⟨x, rfl⟩

theorem rat_symp_basis_pair (l : (n → ℤ) × (n → ℤ)) (i : n) : hyPolar (hApprox13 (Pi.single i 1, 0)) (hApprox13 l) = l.2 i ∧
    hyPolar (hApprox13 (0, Pi.single i 1)) (hApprox13 l) = (-l.1 i : ℤ) := by
  simp [hyPolar, hApprox13, dotProduct, Pi.single_apply]

theorem exists_lattice_sign_character (h : AbstractTheta 2 E θ) {χ : (n → ℤ) × (n → ℤ) → k} (h₀ : χ 0 = 1)
    (h₁ : ∀ x y, χ (x + y) = χ x * χ y) (h₂ : ∀ x, χ x ^ 2 = 1) :
    ∃ l, ∀ x, χ x = E (hyPolar (hApprox13 x) (hApprox13 l)) := by
  classical
  let l : (n → ℤ) × (n → ℤ) := (fun i => if χ (0, Pi.single i 1) = 1 then 0 else -1,
    fun i => if χ (Pi.single i 1, 0) = 1 then 0 else 1)
  have ad : ∀ x y, E (hyPolar (hApprox13 (x + y)) (hApprox13 l)) = E (hyPolar (hApprox13 x) (hApprox13 l)) * E (hyPolar (hApprox13 y) (hApprox13 l)) :=
    fun x y => by rw [← h.add, of_int_pair_add, rat_symp_eq_bilin, rat_symp_eq_bilin, rat_symp_eq_bilin, map_add, LinearMap.add_apply]
  have z : E (hyPolar (hApprox13 0) (hApprox13 l)) = 1 := by simp [hyPolar, hApprox13, dotProduct, constantCoeff_eq_one h]
  let P : AddSubgroup ((n → ℤ) × (n → ℤ)) :=
    { carrier := {x | χ x = E (hyPolar (hApprox13 x) (hApprox13 l))}
      zero_mem' := h₀.trans z.symm
      add_mem' := fun {x y} a b => (h₁ x y).trans (by rw [ad, ← a, ← b])
      neg_mem' := fun {x} a => mul_left_cancel₀ (ne_zero3 h (hyPolar (hApprox13 x) (hApprox13 l))) (by
        rw [← ad, ← a, ← h₁, add_neg_cancel, h₀, z]) }
  have u : ∀ x, χ x = E (if χ x = 1 then 0 else 1) := fun x => by
    split_ifs with c
    · rw [c, constantCoeff_eq_one h]
    · rw [h.one, (sq_eq_one_iff.1 (h₂ x)).resolve_left c]
  refine ⟨l, fun x => show x ∈ P from ?_⟩
  rw [show x = ∑ i, x.1 i • (Pi.single i 1, 0) + ∑ i, x.2 i • (0, Pi.single i 1) by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine add_mem (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
    (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
  · rw [(rat_symp_basis_pair l i).1]
    simp [l]
  · rw [(rat_symp_basis_pair l i).2]
    split_ifs with c <;> simp [l, c]

theorem theta_translate_lattice_shifts (h : AbstractTheta 2 E θ) (A β : RatCharSpace n) {l} (hl : l ∈ intLattice n) :
    T E θ A (β + l) = E (l.1 ⬝ᵥ l.2 + hyPolar β l) * T E θ A β ∧
      T E θ (A + l) β = E (l.1 ⬝ᵥ l.2 + hyPolar A l) * E (2 * hyPolar β l) * T E θ A β := by
  rw [T, T, T, ← add_assoc, add_right_comm A l, h.remaining_condition _ l hl]
  simp only [← mul_assoc, ← h.add, rat_symp_eq_bilin, map_add, LinearMap.add_apply, rat_symp_bilin_skew l A]
  constructor <;> congr 2 <;> ring

theorem proportional_iff_quarter_periods (h : RiemannThetaRelations E θ) (h' : RiemannThetaRelations E θ') : ThetaCompatible E θ θ' a a' ↔ ∃ c, c ≠ 0 ∧
    ∀ β, 4 • β ∈ intLattice n → T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  refine exists_congr fun c => and_congr_right' ?_
  refine ⟨fun e β m => ?_, fun e => funext fun b => e _ (nsmul_torsion_rep_mem four_ne_zero b)⟩
  obtain ⟨z, hz⟩ := mem_int_lattice_iff.1 m
  obtain ⟨b, l, -⟩ := exists_torsion_rep_mod four_ne_zero hz
  rw [← add_sub_cancel (hpq2 b) β, (theta_translate_lattice_shifts h.thetaRel _ _ l).1, (theta_translate_lattice_shifts h'.thetaRel _ _ l).1, mul_left_comm]
  exact congrArg _ (congrFun e b)

theorem ThetaCompatible.refl2 : ThetaCompatible E θ θ a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem ThetaCompatible.symm (p : ThetaCompatible E θ θ' a a') : ThetaCompatible E θ' θ a' a :=
  let ⟨c, u, v⟩ := p
  ⟨(c⁻¹ : k), inv_ne_zero u, by rw [v, inv_smul_smul₀ u]⟩

theorem ThetaCompatible.trans {thetaDoublePrime} (p : ThetaCompatible E θ θ' a a') (q : ThetaCompatible E θ' thetaDoublePrime a' b) : ThetaCompatible E θ thetaDoublePrime a b :=
  let ⟨c, u, v⟩ := p
  let ⟨d, x, y⟩ := q
  ⟨c * d, mul_ne_zero u x, by rw [v, y, smul_smul]⟩

theorem pow_two_smul_mem_of_le {i j : ℕ} (h : 2 ^ i • a ∈ intLattice n) (l : i ≤ j) : 2 ^ j • a ∈ intLattice n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem h _

theorem hYBound8.add (h : hYBound8 a) (h' : hYBound8 b) : hYBound8 (a + b) :=
  let ⟨i, u⟩ := h
  let ⟨j, v⟩ := h'
  ⟨i + j, by rw [smul_add]; exact add_mem (pow_two_smul_mem_of_le u le_self_add) (pow_two_smul_mem_of_le v le_add_self)⟩

theorem hYBound8.neg2 (h : hYBound8 a) : hYBound8 (-a) := h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

theorem hYBound8.smul (h : hYBound8 a) (m : ℕ) : hYBound8 (m • a) :=
  h.imp fun _ u => by rw [smul_comm]; exact nsmul_mem u m

theorem exists_nonzero_in_parity_class (h : RiemannThetaRelations E θ) (s : SubFamily θ) (d : hYBound8 a) (x : (n → ℤ) × (n → ℤ)) :
    ∃ y, T E θ a ((4 : ℚ)⁻¹ • hApprox13 (x + 2 • y)) ≠ 0 := by
  obtain ⟨b, u, v⟩ := s (a + (4 : ℚ)⁻¹ • hApprox13 x) (d.add ⟨2, by
    convert of_int_pair_mem_lattice x using 1
    module⟩)
  obtain ⟨y, hy⟩ := mem_int_lattice_iff.1 u
  refine ⟨y, mul_ne_zero (ne_zero3 h.thetaRel _) ?_⟩
  convert v using 2
  rw [two_smul, of_int_pair_add, of_int_pair_add, ← hy]
  module

theorem quarter_int_pair_four_smul_mem (x : (n → ℤ) × (n → ℤ)) : 4 • (4 : ℚ)⁻¹ • hApprox13 x ∈ intLattice n := by
  convert of_int_pair_mem_lattice x using 1
  module

theorem double_lattice_shift_character (h : AbstractTheta 2 E θ) (A : RatCharSpace n) (l : (n → ℤ) × (n → ℤ)) : ∃ c, c ≠ 0 ∧ ∀ x,
    T E θ (A + 2 • hApprox13 l) ((4 : ℚ)⁻¹ • hApprox13 x) = c * E (hyPolar (hApprox13 x) (hApprox13 l)) * T E θ A ((4 : ℚ)⁻¹ • hApprox13 x) := by
  refine ⟨_, ne_zero3 h ((2 • hApprox13 l).1 ⬝ᵥ (2 • hApprox13 l).2 + hyPolar A (2 • hApprox13 l)), fun x => (theta_translate_lattice_shifts h _ _ (nsmul_mem (of_int_pair_mem_lattice l) 2)).2.trans ?_⟩
  congr 3
  simp only [rat_symp_eq_bilin, map_smul, two_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem quartic_products_of_double_match (h : RiemannThetaRelations E θ) (h' : RiemannThetaRelations E θ') (t : (2 : k) ≠ 0) {c c₀ : k} {x y z w : RatCharSpace n}
    (p : ∀ b : LayeredIndex n 4, T E θ (4 • (-(2 • a : RatCharSpace n))) (hpq2 b) = c * T E θ' (4 • (-(2 • a' : RatCharSpace n))) (hpq2 b))
    (o : ∀ b : LayeredIndex n 4, T E θ 0 (hpq2 b) = c₀ * T E θ' 0 (hpq2 b)) (hx : 4 • x ∈ intLattice n) (hy : 4 • y ∈ intLattice n)
    (hz : 4 • z ∈ intLattice n) (hw : 4 • w ∈ intLattice n) (q : 2 • (x + y + z + -w) ∈ intLattice n) :
    T E θ (4 • a) x * T E θ (4 • a) y * T E θ (4 • a) z * T E θ (4 • a) w = c₀ ^ 3 * c *
      (T E θ' (4 • a') x * T E θ' (4 • a') y * T E θ' (4 • a') z * T E θ' (4 • a') w) := by
  obtain ⟨κ, ι, r⟩ := exists_complex_compatible_form E ![x, y, z, -w] (fun j => by
    fin_cases j
    exacts [hx, hy, hz, show 4 • -w ∈ _ by rw [smul_neg]; exact neg_mem hw])
    (by rw [Fin.sum_univ_four]; exact q)
  have m : ∀ A : RatCharSpace n, ∑ j, ![A, A, A, -A] j = 2 • A := fun A => by
    rw [Fin.sum_univ_four]
    change A + A + A + -A = _
    module
  have g : ∀ A : RatCharSpace n, 4 • (-(2 • A : RatCharSpace n)) = -(4 • A : RatCharSpace n) - 4 • A := fun A => by module
  rw [g, g] at p
  generalize 4 • a = A at p ⊢
  generalize 4 • a' = A' at p ⊢
  have r₁ := r θ h _ _ (m A)
  have r₂ := r θ' h' _ _ (m A')
  simp only [Fin.prod_univ_four, cons_val, twisted_theta_neg h.thetaRel, twisted_theta_neg h'.thetaRel, sub_self, p, o] at r₁ r₂
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card n) t) ?_
  rw [r₁, mul_left_comm, r₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable (h : RiemannThetaRelations E θ) (h' : RiemannThetaRelations E θ') (t : (2 : k) ≠ 0) (s : SubFamily θ) (s' : SubFamily θ') (o : ThetaCompatible E θ θ' 0 0)
include h t s

theorem ThetaCompatible.inj (d : hYBound8 a) (p : ThetaCompatible E θ θ a 0) : a ∈ intLattice n := by
  obtain ⟨j, hj⟩ := d
  induction j generalizing a with
  | zero => simpa using hj
  | succ j ih =>
  obtain ⟨l, hl⟩ := mem_int_lattice_iff.1 (ih (a := a + a) (by
    simpa using ThetaCompatible.add h h t s s .refl2 ⟨_, hj⟩ ⟨_, hj⟩ p p) (by rwa [← two_smul ℕ, smul_smul]))
  obtain ⟨c, -, p⟩ := (proportional_iff_quarter_periods h h).1 p
  obtain ⟨d, d₀, q⟩ := double_lattice_shift_character h.thetaRel 0 l
  rw [show 4 • a = 0 + 2 • hApprox13 l by rw [← hl]; module, smul_zero] at p
  have ev : ∀ x, d * E (hyPolar (hApprox13 x) (hApprox13 l)) = c := fun x => by
    obtain ⟨y, u⟩ := exists_nonzero_in_parity_class h s (a := 0) ⟨0, by simp⟩ x
    rw [← mul_right_cancel₀ u ((q _).symm.trans (p _ (quarter_int_pair_four_smul_mem _))), show hyPolar (hApprox13 (x + 2 • y)) (hApprox13 l) =
      hyPolar (hApprox13 x) (hApprox13 l) + 2 * (y.1 ⬝ᵥ l.2 - y.2 ⬝ᵥ l.1 : ℤ) by
        simp [hyPolar, hApprox13, dotProduct, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
        ring, h.thetaRel.add, char_two_mul_int h.thetaRel, mul_one]
  have one : ∀ x (z : ℤ), hyPolar (hApprox13 x) (hApprox13 l) = z → 2 ∣ z := fun x z e => by_contra fun u => by
    have := mul_left_cancel₀ d₀ ((ev x).trans (ev 0).symm)
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    rw [e, show hyPolar (hApprox13 0) (hApprox13 l) = 0 by simp [hyPolar, hApprox13, dotProduct], constantCoeff_eq_one h.thetaRel] at this
    push_cast at this
    rw [h.thetaRel.add, char_two_mul_int h.thetaRel, h.thetaRel.one] at this
    exact t (by linear_combination -this)
  choose u hu using fun i => one (0, Pi.single i (-1)) (l.1 i) (by
    simp [hyPolar, hApprox13, dotProduct, Pi.single_apply])
  choose v hWitness using fun i => one (Pi.single i 1, 0) (l.2 i) (by
    simp [hyPolar, hApprox13, dotProduct, Pi.single_apply])
  refine mem_int_lattice_iff.2 ⟨(u, v), ?_⟩
  ext i
  · have := congrFun (congrArg Prod.fst hl) i
    simp [hApprox13, hu] at this ⊢
    linarith
  · have := congrFun (congrArg Prod.snd hl) i
    simp [hApprox13, hWitness] at this ⊢
    linarith

include h' s' o

theorem ThetaCompatible.cellsFromWires (d : hYBound8 a) (p : ThetaCompatible E θ θ' (2 • a) (2 • a')) :
    ∃ l, 2 • l ∈ intLattice n ∧ ThetaCompatible E θ θ' a (a' + l) := by
  obtain ⟨c, -, p⟩ := p.neg2 h h'
  obtain ⟨c₀, -, o⟩ := o
  obtain ⟨e, χ, e₀, χ₀, χ₁, χ₂, u⟩ := exists_sign_character_of_quartics (w := c₀ ^ 3 * c)
    (z := fun x => T E θ (4 • a) ((4 : ℚ)⁻¹ • hApprox13 x)) (z' := fun x => T E θ' (4 • a') ((4 : ℚ)⁻¹ • hApprox13 x))
    (fun x y z w γ q => quartic_products_of_double_match h h' t (congrFun p) (fun b => by
      simpa only [levelThetaCoord, T, smul_zero, Pi.smul_apply, smul_eq_mul] using congrFun o b) (quarter_int_pair_four_smul_mem x) (quarter_int_pair_four_smul_mem y) (quarter_int_pair_four_smul_mem z) (quarter_int_pair_four_smul_mem w) (by
      have := congrArg hApprox13 q
      rw [two_smul] at this
      simp only [of_int_pair_add] at this
      convert sub_mem (of_int_pair_mem_lattice γ) (of_int_pair_mem_lattice w) using 1
      linear_combination (norm := module) (2 : ℚ)⁻¹ • this)) (exists_nonzero_in_parity_class h s (d.smul 4))
  obtain ⟨l, hl⟩ := exists_lattice_sign_character h.thetaRel χ₀ χ₁ χ₂
  obtain ⟨f, f₀, q⟩ := double_lattice_shift_character h'.thetaRel (4 • a') l
  refine ⟨(2 : ℚ)⁻¹ • hApprox13 l, by
    rw [show 2 • (2 : ℚ)⁻¹ • hApprox13 l = hApprox13 l by module]; exact of_int_pair_mem_lattice l, (proportional_iff_quarter_periods h h').2
    ⟨e / f, div_ne_zero e₀ f₀, fun β m => ?_⟩⟩
  obtain ⟨x, hx⟩ := mem_int_lattice_iff.1 m
  obtain rfl : β = (4 : ℚ)⁻¹ • hApprox13 x := by rw [← hx]; module
  rw [show 4 • (a' + (2 : ℚ)⁻¹ • hApprox13 l) = 4 • a' + 2 • hApprox13 l by module, q, ← hl]
  refine (u x).trans ?_
  field_simp

theorem exists_dyadic_match (j : ℕ) : ∀ a : RatCharSpace n, 2 ^ j • a ∈ intLattice n → ∃ a', 2 ^ j • a' ∈ intLattice n ∧ ThetaCompatible E θ θ' a a' := by
  induction j with
  | zero => exact fun a m => ⟨0, by simp, o.remaining_condition h h' (by simpa using m) (by simp)⟩
  | succ j ih =>
    intro a m
    obtain ⟨b, u, v⟩ := ih (2 • a) (by rwa [smul_smul])
    obtain ⟨b, rfl⟩ : ∃ b', b = 2 • b' := ⟨(2 : ℚ)⁻¹ • b, by module⟩
    obtain ⟨l, x, y⟩ := ThetaCompatible.cellsFromWires h h' t s s' o ⟨_, m⟩ v
    refine ⟨_, ?_, y⟩
    rw [pow_succ, mul_smul, smul_add, smul_add]
    exact add_mem u (nsmul_mem x _)

theorem match_unique_mod_lattice (d : hYBound8 a) (d' : hYBound8 a') (d'' : hYBound8 b') (p : ThetaCompatible E θ θ' a a') (q : ThetaCompatible E θ θ' a b') :
    a' - b' ∈ intLattice n := by
  have := ThetaCompatible.add h h' t s s' o d d.neg2 p (q.neg2 h h')
  rw [add_neg_cancel] at this
  rw [sub_eq_add_neg]
  exact (this.symm.trans o).inj h' t s' (d'.add d''.neg2)

theorem exists_dyadic_matching_matrix (j : ℕ) : ∃ A : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : RatCharSpace n, 2 ^ j • a ∈ intLattice n →
    2 ^ j • matrixActPair A a ∈ intLattice n ∧ ThetaCompatible E θ θ' a (matrixActPair A a) := by
  let Γ : AddSubgroup (RatCharSpace n × RatCharSpace n) :=
    { carrier := {x | 2 ^ j • x.1 ∈ intLattice n ∧ 2 ^ j • x.2 ∈ intLattice n ∧ ThetaCompatible E θ θ' x.1 x.2}
      zero_mem' := ⟨by simp, by simp, o⟩
      add_mem' := fun u v => ⟨by simpa using add_mem u.1 v.1, by simpa using add_mem u.2.1 v.2.1,
        ThetaCompatible.add h h' t s s' o ⟨_, u.1⟩ ⟨_, v.1⟩ u.2.2 v.2.2⟩
      neg_mem' := fun u => ⟨by simpa using u.1, by simpa using u.2.1, u.2.2.neg2 h h'⟩ }
  let ε : n ⊕ n → (n → ℤ) × (n → ℤ) := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)
  have hSmulMem : ∀ {a : RatCharSpace n}, 2 ^ j • a ∈ intLattice n ↔ ∃ x, a = ((2 : ℚ) ^ j)⁻¹ • hApprox13 x := fun {a} =>
    mem_int_lattice_iff.trans (exists_congr fun x => by
      rw [eq_inv_smul_iff₀ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat])
  choose b b₁ b₂ using fun i => exists_dyadic_match h h' t s s' o j _ (hSmulMem.2 ⟨ε i, rfl⟩)
  choose z hz using fun i => hSmulMem.1 (b₁ i)
  refine ⟨of fun i i' => Sum.elim (z i').1 (z i').2 i, fun a m => ?_⟩
  obtain ⟨x, rfl⟩ := hSmulMem.1 m
  have := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.zsmul_mem
    (x := (((2 : ℚ) ^ j)⁻¹ • hApprox13 (ε i), b i)) ⟨hSmulMem.2 ⟨_, rfl⟩, b₁ i, b₂ i⟩ (Sum.elim x.1 x.2 i)
  refine And.right (show (_, _) ∈ Γ from ?_)
  convert this using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, hApprox13, ε, matrixActPair, hz, mulVec, dotProduct, Pi.single_apply,
    mul_comm, mul_left_comm, mul_assoc]

theorem torsion_card_eq_of_base_change (j : ℕ) : ∃ A B : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : RatCharSpace n, 2 ^ j • a ∈ intLattice n →
    matrixActPair B (matrixActPair A a) - a ∈ intLattice n ∧ ∀ a', hYBound8 a' → (ThetaCompatible E θ θ' a a' ↔ a' - matrixActPair A a ∈ intLattice n) := by
  obtain ⟨A, hA⟩ := exists_dyadic_matching_matrix h h' t s s' o j
  obtain ⟨B, hB⟩ := exists_dyadic_matching_matrix h' h t s' s o.symm j
  refine ⟨A, B, fun a m => ?_⟩
  obtain ⟨u, v⟩ := hA a m
  obtain ⟨x, y⟩ := hB _ u
  exact ⟨match_unique_mod_lattice h' h t s' s o.symm ⟨_, u⟩ ⟨_, x⟩ ⟨_, m⟩ y v.symm, fun a' d =>
    ⟨fun p => match_unique_mod_lattice h h' t s s' o ⟨_, m⟩ d ⟨_, u⟩ p v, fun l => v.remaining_condition h h' (by simp) l⟩⟩

end diagonalEqualizer.K

end
