/- Reading edition
P.M68889 · How far apart can polarizations on isomorphic abelian varieties be?

A and B are isomorphic abelian varieties of dimension g over a number field K, and t ≥ 2g. Each
has uniformization data (P.M01729): a real matrix j of size 2g for the complex structure on the
period lattice, and matrices for the Galois action on torsion points. Write j, ρ for A and
j', ρ' for B. E and E' are polarization forms of exponent t! for j and j' (P.M10297), with
ρ(s)ᵀ E ρ(s) = χ(s) E and ρ'(s)ᵀ E' ρ'(s) = χ(s) E' for the same χ. Finally, every additive
φ : End(j) → ℤ has some b in End(j) with trace(a b) = t! φ(a) for all a in End(j). Then there is
an invertible integer matrix w that carries j to j' and each ρ(s) to ρ'(s), such that
  jᵀ (c E − wᵀ E' w) and jᵀ (c wᵀ E' w − E) are positive semidefinite
with c = polarizationComparisonConst t (source lines 92–114).

1. The isomorphism as a matrix (lines 49–74). By P.M33288 the isomorphism A → B and its inverse
   are given on torsion points by integer matrices a and b, and a satisfies a j = j' a. The
   product b a represents the identity of A, as the matrix 1 does. Both therefore agree modulo
   every N, so b a = 1 and a is invertible. The isomorphism is defined over K, so it commutes
   with the Galois action and ρ'(s) a = a ρ(s).
2. Both forms on A (lines 18–37). The matrix aᵀ E' a is a polarization form for j, again of
   exponent t!, and it is invariant under ρ and χ.
3. Choose the isomorphism. Line 106 uses Galois stability of End(j) from P.M33288. Applying
   P.M67127 to E and aᵀ E' a gives a unit u commuting with j and every ρ(s), with uᵀ aᵀ E' a u
   bounded by a multiple of E. Take w = a u (lines 101–114).
4. The other direction. P.M30911 turns this upper bound into a bound for E by a multiple of
   wᵀ E' w. The constant c in line 76 is the sum of the two bounds. Enlarging a multiple keeps the
   difference positive semidefinite (lines 83–90).

The last theorem (lines 116–123) assumes EffectiveTraceDualAndPolarization β for a computable β.
For the fields and abelian varieties in that statement, it gives the trace duality above with a
factor (H n)! for a computable H. Forms of exponent k! are then treated with t = H n + k + 2 β n,
and the first of the two inequalities gives EffectivePolarizedIsomorphismBound β. P.M23438 uses
the comparison with both inequalities.
-/

import P.Periods.P.PeriodMatricesAndGaloisHomomorphisms
import P.Periods.E.EquivariantIntegralFormComparison
import P.Periods.R.ReverseBoundsForPositiveForms
import P.Periods.E.EffectivePeriodEncodingIsomorphism

namespace PeriodLatticeRealization

open Matrix AbelianVarietyGalois

section MatrixForms
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' : Matrix κ κ ℝ} {E a : Matrix κ κ ℤ} {k k' : ℕ}

omit [DecidableEq κ] in
private theorem map_intCast_mul4 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem IsPolarizationForm.conj_of_intertwines (h : IsPolarizationForm j' E k) (unit : IsUnit a) (linear : IntertwinesComplex j j' a) :
    IsPolarizationForm j (aᵀ * E * a) k := by
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  obtain ⟨E', hPolarE⟩ := h.exponent
  refine ⟨by simp [h.alternating, mul_assoc], ?_, b * E' * bᵀ, ?_⟩
  · have real : IsUnit (a.map ((↑) : ℤ → ℝ)) := unit.map (Int.castRingHom ℝ).mapMatrix
    have pos := h.positive.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit real)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← show _ = _ from linear, transpose_mul,
      mul_assoc jᵀ, mul_assoc jᵀ, ← transpose_map, ← map_intCast_mul4, ← map_intCast_mul4] at pos
  · calc _ = b * (E' * (a * b)ᵀ * E) * a := by simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [right, transpose_one, mul_one, hPolarE, mul_smul_comm, smul_mul_assoc, mul_one, left]

omit [DecidableEq κ] in
private theorem ScalesPolarization.conj_of_intertwines {r r' : Matrix κ κ ProfiniteIntegers2} {c : ProfiniteIntegers2} (h : ScalesPolarization r' c E E)
    (ha : IntertwinesGalois r r' a a) : ScalesPolarization r c (aᵀ * E * a) (aᵀ * E * a) := by
  unfold ScalesPolarization IntertwinesGalois at *
  rw [map_intCast_mul4, map_intCast_mul4, transpose_map]
  calc _ = (a.map (↑) * r)ᵀ * E.map (↑) * (a.map (↑) * r) := by simp only [transpose_mul, mul_assoc]
    _ = (a.map (↑))ᵀ * (r'ᵀ * E.map (↑) * r') * a.map (↑) := by simp only [← ha, transpose_mul, mul_assoc]
    _ = _ := by rw [h, mul_smul_comm, smul_mul_assoc]

end MatrixForms

open CategoryTheory

private theorem isGeometricHom_of_comp_eq {K : ComplexSubfield} {A B : AbelianVariety3 K} {f : A.X ⟶ B.X} {φ : GeometricPoint2 A →+ GeometricPoint2 B}
    (h : ∀ P, (φ P).hom = P.hom ≫ f) : IsGeometricHom φ :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition], fun P s h₁ _ => by
    rw [← Category.assoc, h₁]
    exact congrArg CommaMorphism.left (h P)⟩

theorem Isomorphic2.exists_unimodular_intertwiner {K : ComplexSubfield} [NumberField K] {A B : AbelianVariety3 K} (h : Isomorphic2 A B) {e : AlgNumbers →+* ℂ} {g : ℕ}
    (F : UniformizationData A e g) (F' : UniformizationData B e g) : ∃ a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, IsUnit a ∧
      IntertwinesComplex F.complex F'.complex a ∧ ∀ s, IntertwinesGalois (F.law s) (F'.law s) a a := by
  obtain ⟨f, φ, hφ⟩ := h
  have left : Function.LeftInverse (fun P : GeometricPoint2 B => (Additive.ofMul (P.hom ≫ f.inv) : GeometricPoint2 A)) φ := fun P =>
    congrArg Additive.ofMul ((congrArg (· ≫ f.inv) (hφ P)).trans (by
      rw [Category.assoc, f.hom_inv_id]
      exact Category.comp_id _))
  have right : Function.RightInverse (fun P : GeometricPoint2 B => (Additive.ofMul (P.hom ≫ f.inv) : GeometricPoint2 A)) φ := fun P => by
    refine Additive.toMul.injective ((hφ _).trans ?_)
    change (P.hom ≫ f.inv) ≫ f.hom = P.hom
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨a, la, ha⟩ := F.exists_intertwiner_of_hom F' (isGeometricHom_of_comp_eq hφ)
  obtain ⟨b, -, hb⟩ := F'.exists_intertwiner_of_hom F (isGeometricHom_of_comp_eq (φ := φ.inverse _ left right) fun _ => rfl)
  have h₁ : F.RepresentsTorsionMap F (AddMonoidHom.id _) (b * a) := fun q => by
    rw [map_intCast_mul4, ← mulVec_mulVec, ← hb, ← ha]
    exact (left _).symm
  have h₂ : F.RepresentsTorsionMap F (AddMonoidHom.id _) 1 := fun q => by
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl
  have one := (UniformizationData.galois_compat_iff_torsion_action h₁ h₂ 1).2 fun _ _ => rfl
  rw [IntertwinesGalois, map_one, one_mul, mul_one] at one
  refine ⟨a, IsUnit.of_mul_eq_one_right b (ProfiniteIntegers2.map_injective12 one), la, fun s =>
    (UniformizationData.galois_compat_iff_torsion_action ha ha s).2 fun N m => Additive.toMul.injective (Eq.trans ?_ (hφ _).symm)⟩
  change specOverMap _ (galois_comp_algebra_map s) ≫ (φ _).hom = (specOverMap _ (galois_comp_algebra_map s) ≫ CoordinateFamily.hom _) ≫ f.hom
  rw [hφ, Category.assoc]

def polarizationComparisonConst (t : ℕ) : ℕ := equivariantFormComparisonBound t + t.factorial * (t.factorial * equivariantFormComparisonBound t + 1) ^ t

theorem computable_polarizationComparisonConst : Computable polarizationComparisonConst := by
  have h := computable_equivariant_form_bound
  have f : Computable fun t : ℕ => t.factorial := Computable2.tailComplementSum.factorial2 .id
  exact Computable2.tailComplementSum.add h (Computable2.tailComplementSum.mul f (Computable2.tailComplementSum.pow (Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul f h) (.const 1)) .id))

private theorem posSemidef_smul_sub_mono {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {X Y : Matrix κ κ ℤ} {m n : ℕ}
    (hX : (jᵀ * X.map ((↑) : ℤ → ℝ)).PosDef) (h : (jᵀ * (m • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef) (le : m ≤ n) :
    (jᵀ * (n • X - Y).map ((↑) : ℤ → ℝ)).PosSemidef := by
  induction le with
  | refl => exact h
  | step _ ih =>
    rw [succ_nsmul, add_sub_right_comm, Matrix.map_add _ Int.cast_add, mul_add]
    exact ih.add hX.posSemidef

theorem Isomorphic2.exists_polarization_comparison {K : ComplexSubfield} [NumberField K] {A B : AbelianVariety3 K} (iso : Isomorphic2 A B) {e : AlgNumbers →+* ℂ}
    {g t : ℕ} (F : UniformizationData A e g) (F' : UniformizationData B e g) {χ : absoluteGaloisGroup K →* ProfiniteIntegers2}
    {E E' : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} (ht : 2 * g ≤ t) (dual : HasTraceDuality F.complex t.factorial)
    (hE : IsPolarizationForm F.complex E t.factorial) (hPolarE : IsPolarizationForm F'.complex E' t.factorial)
    (inv : ∀ s, ScalesPolarization (F.law s) (χ s) E E) (inv' : ∀ s, ScalesPolarization (F'.law s) (χ s) E' E') :
    ∃ a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, IsUnit a ∧ IntertwinesComplex F.complex F'.complex a ∧
      (∀ s, IntertwinesGalois (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (polarizationComparisonConst t • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
        (F.complexᵀ * (polarizationComparisonConst t • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef := by
  obtain ⟨a, unit, la, hIsoEq⟩ := iso.exists_unimodular_intertwiner F F'
  have card : Fintype.card (symplecticIndex g) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨u, unit', hComplex, hGalois, small⟩ := exists_equivariant_unit_bounded_form _ _ F.complex F.law χ E (aᵀ * E' * a) t card dual hE
    (hPolarE.conj_of_intertwines unit la) inv (fun s => (inv' s).conj_of_intertwines (hIsoEq s)) fun s a ha => (galois_descent_of_period_matrices K A A e g F F a ha).1 s
  have linear : IntertwinesComplex F.complex F'.complex (a * u) := by
    unfold IntertwinesComplex at *
    rw [map_intCast_mul4, mul_assoc, hComplex, ← mul_assoc, la, mul_assoc]
  have pos := (hPolarE.conj_of_intertwines (unit.mul unit') linear).positive
  rw [show uᵀ * (aᵀ * E' * a) * u = (a * u)ᵀ * E' * (a * u) by simp only [transpose_mul, mul_assoc]] at small
  refine ⟨a * u, unit.mul unit', linear, fun s => ?_, posSemidef_smul_sub_mono hE.positive small le_self_add,
    posSemidef_smul_sub_mono pos (hE.reverse_comparison t.factorial_ne_zero pos small card) le_add_self⟩
  rw [IntertwinesGalois, map_intCast_mul4, ← mul_assoc, hIsoEq s, mul_assoc, hGalois s, mul_assoc]

theorem polarizationComparisonBound_of_traceDual {β : ℕ → ℕ} (hβ : Computable β) (b : EffectiveTraceDualAndPolarization β) : EffectivePolarizedIsomorphismBound β := by
  obtain ⟨H, hH, b⟩ := b
  refine ⟨fun n k => polarizationComparisonConst (H n + k + 2 * β n), computable_polarizationComparisonConst.comp (by fun_prop),
    fun n k K _ A e g F hb hg hK good B F' χ E E' _ hE hPolarE inv inv' iso => ?_⟩
  have d : k.factorial ∣ (H n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (iso.exists_polarization_comparison F F' (by omega) ((b n K A e g F hb hg hK good).1.of_dvd3
    (Nat.factorial_dvd_factorial (by omega))) (hE.of_dvd3 d) (hPolarE.of_dvd3 d) inv inv').imp
      fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end PeriodLatticeRealization
