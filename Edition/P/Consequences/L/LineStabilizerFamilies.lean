/- Reading edition
Builds families of shifted lines indexed by units for the stabilizer of a line in (ℤ/p)²,
proving the stabilizer has p³ elements and the families are invariant, equivariant and
disjoint.
-/

import P.Consequences.I.IndependentSumStepStatements

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

open Matrix
open scoped Classical

namespace StabilizerLineFamilies

variable {p : ℕ}

theorem mem_span_iff_cross_eq_zero [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) (w : Fin 2 → ZMod p) :
    (∃ t : ZMod p, w = t • ν) ↔ ν 0 * w 1 - ν 1 * w 0 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    by_cases h0 : ν 0 = 0
    · have h1 : ν 1 ≠ 0 := by
        intro h1
        exact hν (funext fun i => by fin_cases i <;> simp [h0, h1])
      have hw : w 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.1 h).resolve_left h1
      refine ⟨w 1 / ν 1, funext fun i => ?_⟩
      fin_cases i <;> simp [hw, h0, div_mul_cancel₀ _ h1]
    · refine ⟨w 0 / ν 0, funext fun i => ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination h

theorem exists_matrix_vecMul_eq [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) (w : Fin 2 → ZMod p) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), ν ᵥ* M = w := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hν
  refine ⟨fun r c => if r = k then (ν k)⁻¹ * w c else 0, funext fun c => ?_⟩
  simp [vecMul, dotProduct, mul_ite, ← mul_assoc, mul_inv_cancel₀ hk]

noncomputable def vecMulDetHom (ν : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
  AddMonoidHom.mk' (fun a => ν 0 * (ν ᵥ* a) 1 - ν 1 * (ν ᵥ* a) 0) fun a b => by
    simp only [vecMul_add, Pi.add_apply]
    ring

theorem rowLineStabilizer_eq_ker [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) :
    rowLineStabilizer ν = ((vecMulDetHom ν).ker : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  ext a
  simp only [rowLineStabilizer, Set.mem_ofPred_eq, SetLike.mem_coe, AddMonoidHom.mem_ker]
  exact mem_span_iff_cross_eq_zero hν _

theorem shearValue_surjective [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) :
    Function.Surjective (vecMulDetHom ν) := by
  obtain ⟨M, hM⟩ := exists_matrix_vecMul_eq hν (Pi.single 1 1)
  have h1 : vecMulDetHom ν M = ν 0 := by
    simp [vecMulDetHom, hM]
  have h2 : ∀ (s : ZMod p) (a : Matrix (Fin 2) (Fin 2) (ZMod p)), vecMulDetHom ν (s • a) = s * vecMulDetHom ν a := by
    intro s a
    simp only [vecMulDetHom, AddMonoidHom.mk'_apply, vecMul_smul, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨N, hN⟩ := exists_matrix_vecMul_eq hν (Pi.single 0 1)
  have h3 : vecMulDetHom ν N = -ν 1 := by
    simp [vecMulDetHom, hN]
  intro y
  by_cases h0 : ν 0 = 0
  · have hNuOneNeZero : ν 1 ≠ 0 := by
      intro hNuOneNeZero
      exact hν (funext fun i => by fin_cases i <;> simp [h0, hNuOneNeZero])
    refine ⟨(-y / ν 1) • N, ?_⟩
    rw [h2, h3]
    field_simp
  · refine ⟨(y / ν 0) • M, ?_⟩
    rw [h2, h1]
    field_simp

theorem rowLineStabilizer_ncard [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) : (rowLineStabilizer ν).ncard = p ^ 3 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hcard := (vecMulDetHom ν).ker.card_mul_index
  rw [AddSubgroup.index_ker, (vecMulDetHom ν).range_eq_top.2 (shearValue_surjective hν), AddSubgroup.card_top,
    Nat.card_zmod] at hcard
  have hM : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 3 * p := by
    simp [Nat.card_eq_fintype_card, Matrix]
    ring
  rw [hM] at hcard
  rw [rowLineStabilizer_eq_ker hν, ← Nat.card_coe_set_eq]
  exact Nat.eq_of_mul_eq_mul_right hp hcard

noncomputable def shiftedLineSet [Fact p.Prime] (ν : Fin 2 → ZMod p) (c : (ZMod p)ˣ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => a ≠ 0 ∧ ∃ t : ZMod p, a = (c : ZMod p) • (ν ᵥ* m) + t • ν

theorem mem_shiftedLineSet [Fact p.Prime] {ν : Fin 2 → ZMod p} {c : (ZMod p)ˣ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p)} {a : Fin 2 → ZMod p} :
    a ∈ shiftedLineSet ν c m ↔ a ≠ 0 ∧ ∃ t : ZMod p, a = (c : ZMod p) • (ν ᵥ* m) + t • ν := by
  simp [shiftedLineSet]

theorem shiftedLineSet_add_stabilizer [Fact p.Prime] {ν : Fin 2 → ZMod p} (c : (ZMod p)ˣ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ rowLineStabilizer ν) :
    shiftedLineSet ν c (m + a) = shiftedLineSet ν c m := by
  obtain ⟨s, hs⟩ := ha
  ext x
  simp only [mem_shiftedLineSet, vecMul_add, hs]
  constructor
  · rintro ⟨hx, t, rfl⟩
    exact ⟨hx, c * s + t, by module⟩
  · rintro ⟨hx, t, rfl⟩
    exact ⟨hx, t - c * s, by module⟩

theorem shiftedLineSet_mul_unit [Fact p.Prime] {ν : Fin 2 → ZMod p} (hν : ν ≠ 0) (c : (ZMod p)ˣ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ rowLineStabilizer ν)
    (hu : IsUnit g) : shiftedLineSet ν c (m * g) = (shiftedLineSet ν c m).image (· ᵥ* g) := by
  obtain ⟨s, hs⟩ := hg
  obtain ⟨G, rfl⟩ := hu
  have hinv : ∀ v : Fin 2 → ZMod p, v ᵥ* (G : Matrix (Fin 2) (Fin 2) (ZMod p)) ᵥ* ↑G⁻¹ = v := by
    intro v
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hν
    rw [← hinv ν, hs, zero_smul, zero_vecMul]
  ext y
  simp only [Finset.mem_image, mem_shiftedLineSet, ← vecMul_vecMul]
  constructor
  · rintro ⟨hy, t, rfl⟩
    have hx : ((c : ZMod p) • (ν ᵥ* m) + (t * s⁻¹) • ν) ᵥ* (G : Matrix (Fin 2) (Fin 2) (ZMod p)) =
        (c : ZMod p) • (ν ᵥ* m ᵥ* (G : Matrix (Fin 2) (Fin 2) (ZMod p))) + t • ν := by
      rw [add_vecMul, smul_vecMul, smul_vecMul, hs, smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    refine ⟨_, ⟨?_, t * s⁻¹, rfl⟩, hx⟩
    intro h0
    rw [h0, zero_vecMul] at hx
    exact hy hx.symm
  · rintro ⟨x, ⟨hx, t, rfl⟩, rfl⟩
    refine ⟨?_, t * s, ?_⟩
    · intro h0
      apply hx
      rw [← hinv (_ + _), h0, zero_vecMul]
    · rw [add_vecMul, smul_vecMul, smul_vecMul, hs, smul_smul]

end StabilizerLineFamilies

theorem stabilizer_line_family_holds : StabilizerLineFamilies := by
  intro p _ ν _ hν he
  choose X hX using fun h : (ZMod p)ˣ =>
    StabilizerLineFamilies.exists_matrix_vecMul_eq hν (((h⁻¹ : (ZMod p)ˣ) : ZMod p) • basisVecFirst p)
  refine ⟨StabilizerLineFamilies.shiftedLineSet ν, X, StabilizerLineFamilies.rowLineStabilizer_ncard hν,
    fun i m h => (StabilizerLineFamilies.mem_shiftedLineSet.1 h).1 rfl,
    fun i m a ha => StabilizerLineFamilies.shiftedLineSet_add_stabilizer i m ha,
    fun i m g hg hu => StabilizerLineFamilies.shiftedLineSet_mul_unit hν i m hg hu, ?_, ?_⟩
  · intro i j k hjk
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [StabilizerLineFamilies.mem_shiftedLineSet, hX] at ha hb
    obtain ⟨-, t, rfl⟩ := ha
    obtain ⟨-, t', h⟩ := hb
    set d : ZMod p := (i : ZMod p) * ↑j⁻¹ - i * ↑k⁻¹ with hdDef
    have hd : d ≠ 0 := by
      intro hd
      apply hjk
      have h1 : ((i * j⁻¹ : (ZMod p)ˣ) : ZMod p) = ((i * k⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        rw [Units.val_mul, Units.val_mul]
        exact sub_eq_zero.1 hd
      exact inv_inj.1 (mul_left_cancel (Units.ext h1))
    have h2 : d • basisVecFirst p = (t' - t) • ν := by
      rw [hdDef]
      simp only [smul_smul] at h
      linear_combination (norm := module) h
    apply he (d⁻¹ * (t' - t))
    rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · intro i
    ext a
    simp only [StabilizerLineFamilies.mem_shiftedLineSet, affineLine, Finset.mem_filter, Finset.mem_univ, true_and, hX,
      smul_smul, Units.mul_inv, one_smul]
    constructor
    · exact And.right
    · rintro ⟨t, rfl⟩
      refine ⟨fun h => he (-t) ?_, t, rfl⟩
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
