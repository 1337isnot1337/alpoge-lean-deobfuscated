/- Reading edition
Proves uniqueness of integral matrices from their actions at every torsion level and
verifies compatibility of conjugation with addition and multiplication.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.TorsionEndomorphismConjugation
open NumberFieldHeights4 CategoryTheory MonObj Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

def conjByGL (v : GL α ℤ) (a : Matrix α α ℤ) : Matrix α α ℤ := v.1 * a * v⁻¹.1

theorem inv_conj_conj (v : GL α ℤ) (a : Matrix α α ℤ) : v⁻¹.1 * conjByGL v a * v.1 = a := by
  simp only [conjByGL, Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]

theorem conj_inv_conj (v : GL α ℤ) (a : Matrix α α ℤ) : conjByGL v (v⁻¹.1 * a * v.1) = a := by
  simp only [conjByGL, Matrix.mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, Matrix.mul_one]

theorem conj_mul2 (v : GL α ℤ) (a b : Matrix α α ℤ) : conjByGL v (a * b) = conjByGL v a * conjByGL v b := by
  simp only [conjByGL, Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem conj_add (v : GL α ℤ) (a b : Matrix α α ℤ) : conjByGL v (a + b) = conjByGL v a + conjByGL v b := by
  simp only [conjByGL, Matrix.mul_add, Matrix.add_mul]

theorem int_matrix_ext_of_mod_mul_vec {a b : Matrix α α ℤ} (h : ∀ n : ℕ+, ∀ p : α → ZMod n, intMatrixCast4 (ZMod n) a *ᵥ p = intMatrixCast4 (ZMod n) b *ᵥ p) :
    a = b := by
  ext x y
  let n : ℕ+ := ⟨(b x y - a x y).natAbs + 1, Nat.succ_pos _⟩
  have h2 := congrFun (h n (Pi.single y 1)) x
  simp only [mulVec_single_one, intMatrixCast4, col_apply, map_apply] at h2
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub (a x y) (b x y) (n : ℕ)).1 h2
  have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by
    rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  omega

variable {F : Type} [Field F] {i : F →+* Algebraic2} {G : GroupSchemeOver F} {t : TorsionFamily α (PointsOverEmbedding i G)}

theorem eq_of_torsion_compatible (ht : IsTorsionParametrization t) {f : G ⟶ G} {a b : Matrix α α ℤ} (ha : IsTorsionCompatible t t f a) (hb : IsTorsionCompatible t t f b) :
    a = b :=
  int_matrix_ext_of_mod_mul_vec fun n p => Multiplicative.ofAdd.injective ((ht n).1 ((ha n p).symm.trans (hb n p)))

theorem comp {f f' : G ⟶ G} {a b : Matrix α α ℤ} (ha : IsTorsionCompatible t t f a) (hb : IsTorsionCompatible t t f' b) :
    IsTorsionCompatible t t (f ≫ f') (b * a) := by
  intro n p
  have e : (f ≫ f').hom.hom = f.hom.hom ≫ f'.hom.hom := rfl
  rw [e, ← Category.assoc, ha n p, hb n, int_matrix_cast_mul, ← mulVec_mulVec]

theorem add {f f' f'' : G ⟶ G} {a b : Matrix α α ℤ} (ha : IsTorsionCompatible t t f a) (hb : IsTorsionCompatible t t f' b)
    (h : f''.hom.hom = f.hom.hom * f'.hom.hom) : IsTorsionCompatible t t f'' (a + b) := by
  intro n p
  rw [h, MonObj.comp_mul, ha n p, hb n p, ← map_mul (t n), domainActionMatrix_add, add_mulVec, ofAdd_add]

end TorsionPoints2.P.TorsionEndomorphismConjugation

open TorsionPoints2.P.TorsionEndomorphismConjugation in
theorem TorsionPoints2.P.first_supplement_of_conjugation : TorsionPoints2.EndOrderFromDual := by
  intro F α _ _ _ i G t U v O ht D hO
  have hMor : ∀ a : O, ∃ f, IsTorsionCompatible t t f (conjByGL v a) := fun a => D.mor _ ((hO a).1 a.2)
  let φ : O → (G ⟶ G) := fun a => (hMor a).choose
  have hφ : ∀ a : O, IsTorsionCompatible t t (φ a) (conjByGL v a) := fun a => (hMor a).choose_spec
  have inj : Function.Injective φ := by
    intro a b h
    have h1 : conjByGL v a = conjByGL v b := eq_of_torsion_compatible ht (hφ a) (by rw [h]; exact hφ b)
    apply Subtype.ext
    rw [← inv_conj_conj v a, h1, inv_conj_conj]
  have surj : Function.Surjective φ := by
    intro f
    obtain ⟨a, ha, hf, -⟩ := D.mat f
    have hm : v⁻¹.1 * a * v.1 ∈ O := (hO _).2 (by
      show conjByGL v (v⁻¹.1 * a * v.1) ∈ U
      rw [conj_inv_conj]; exact ha)
    refine ⟨⟨v⁻¹.1 * a * v.1, hm⟩, ?_⟩
    have h2 := hφ ⟨v⁻¹.1 * a * v.1, hm⟩
    rw [show conjByGL v ((⟨v⁻¹.1 * a * v.1, hm⟩ : O) : Matrix α α ℤ) = a from conj_inv_conj v a] at h2
    exact D.ext _ _ a h2 hf
  let e := Equiv.ofBijective φ ⟨inj, surj⟩
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · rw [he, he, he]
    apply D.ext _ _ (conjByGL v ((a * b : O) : Matrix α α ℤ)) (hφ _)
    rw [Subring.coe_mul, conj_mul2]
    exact comp (hφ b) (hφ a)
  · rw [he, he, he]
    obtain ⟨f'', hf''⟩ := D.add (φ a) (φ b)
    have h5 : φ (a + b) = f'' := D.ext _ _ _ (hφ (a + b)) (by
      rw [Subring.coe_add, conj_add]; exact add (hφ a) (hφ b) hf'')
    rw [h5, hf'']
