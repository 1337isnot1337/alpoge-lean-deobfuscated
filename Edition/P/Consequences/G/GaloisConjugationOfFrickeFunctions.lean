/- Reading edition
Develops the action of SL2(ℤ) on labelled nonzero mod p vectors and diagonal rescalings,
showing a field automorphism matching two j-values yields a mod p matrix relating scaled
Fricke functions.
-/

module
public import P.Consequences.F.FrickeValuesAndGaloisFrame
import P.Consequences.M.ModularCorollaryAssemblyChain
import P.Consequences.C.ConjugateExpansionsAndModularOrbits
import P.Consequences.C.CyclotomicSubringAutomorphismLifts

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem rootOfUnity_isPrimitive : IsPrimitiveRoot (rootOfUnity p) p := by
  have hCharPow : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  show IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [hCharPow, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [hCharPow, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

private theorem ringEquiv_rootOfUnity_pow (σ : ℂ ≃+* ℂ) :
    ∃ c : ZMod p, c ≠ 0 ∧ σ (rootOfUnity p) = rootOfUnity p ^ c.val := by
  have hζ : IsPrimitiveRoot (rootOfUnity p) p := rootOfUnity_isPrimitive
  have hξ : IsPrimitiveRoot (σ (rootOfUnity p)) p := hζ.map_of_injective σ.injective
  obtain ⟨i, hi, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  refine ⟨i, fun h0 => ?_, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h0
    obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h0 hi
    rw [pow_zero] at hk
    have h1 : rootOfUnity p = 1 := σ.injective (by rw [map_one]; exact hk.symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hk]

private theorem det_sl_two_mod_eq_one2 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem sl_two_reduction_mul2 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem mulVec_map_ne_zero (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply hWitness
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, det_sl_two_mod_eq_one2, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private theorem diag_mulVec (c : ZMod p) (v : Fin 2 → ZMod p) :
    (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![c * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem scaled_vec_ne_zero {c : ZMod p} (hc : c ≠ 0) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    ![c * v 0, v 1] ≠ 0 := by
  intro h
  apply hWitness
  ext i
  fin_cases i
  · simpa [hc] using congrFun h 0
  · simpa using congrFun h 1

@[ext]
private structure LabeledNonzeroVector (p : ℕ) where
  v : Fin 2 → ZMod p
  ne : v ≠ 0
  k : Fin 3

private instance LabeledNonzeroVector.instFinite2 : Finite (LabeledNonzeroVector p) :=
  Finite.of_injective (fun a : LabeledNonzeroVector p => (a.v, a.k)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact LabeledNonzeroVector.ext h.1 h.2

private noncomputable instance LabeledNonzeroVector.instMulAction : MulAction SL(2, ℤ) (LabeledNonzeroVector p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v, mulVec_map_ne_zero g a.ne, a.k⟩
  one_smul a := by
    refine LabeledNonzeroVector.ext ?_ rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.v = a.v
    simp
  mul_smul g h a := by
    refine LabeledNonzeroVector.ext ?_ rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.v =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.v)
    rw [Matrix.mulVec_mulVec, sl_two_reduction_mul2]

private noncomputable def scaledFrickeValue (a : LabeledNonzeroVector p) (τ : ℍ) : ℂ :=
  (frickeScale a.k p : ℂ) * frickeFunction a.k p a.v τ

private noncomputable def scaleFirstCoordEquiv {c : ZMod p} (hc : c ≠ 0) : LabeledNonzeroVector p ≃ LabeledNonzeroVector p where
  toFun a := ⟨![c * a.v 0, a.v 1], scaled_vec_ne_zero hc a.ne, a.k⟩
  invFun a := ⟨![c⁻¹ * a.v 0, a.v 1], scaled_vec_ne_zero (inv_ne_zero hc) a.ne, a.k⟩
  left_inv a := LabeledNonzeroVector.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl
  right_inv a := LabeledNonzeroVector.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl

theorem exists_galois_matrix_of_j_conj (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (h : σ (modularJ τ₁) = modularJ τ₂) :
    ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), CyclotomicFrickeCompatible σ τ₁ τ₂ S := by
  classical
  obtain ⟨-, -, -, -, hAuxFact, -⟩ := j_invariant_core_facts
  obtain ⟨-, hLocal, hComp, hGalois, -⟩ := modular_polynomial_facts
  obtain ⟨c, hc0, hc⟩ := ringEquiv_rootOfUnity_pow (p := p) σ
  let s : (⊤ : Subfield ℂ) →+* ℂ := σ.toRingHom.comp (⊤ : Subfield ℂ).subtype
  obtain ⟨hTopLeft, hTopRight⟩ := exists_cyclotomic_aut_of_embedding (p := p) ⊤ (fun _ _ => trivial) s
  choose β hβ hBetaEq16 using fun a : LabeledNonzeroVector p => hComp a.k p a.v a.ne
  let β' : LabeledNonzeroVector p → ℕ → cyclotomicIntegers p := fun a n => ⟨β a n, hβ a n⟩
  have hf : ∀ a, HasShiftedQExpansion2 p p (scaledFrickeValue a) fun n => (β' a n : ℂ) := hBetaEq16
  have hinv : ∀ (g : SL(2, ℤ)) (a : LabeledNonzeroVector p) τ, scaledFrickeValue (g • a) (g • τ) = scaledFrickeValue a τ := by
    intro g a τ
    change (frickeScale a.k p : ℂ) *
        frickeFunction a.k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v) (g • τ) = _
    rw [hLocal]
    rfl
  have hl : ∀ a n, hTopLeft (β' a n) = β' (scaleFirstCoordEquiv hc0 a) n := by
    intro a n
    apply Subtype.ext
    rw [← hTopRight _ (hβ a n)]
    exact hGalois a.k p a.v c σ (β a) (β (scaleFirstCoordEquiv hc0 a)) a.ne hc0 hc (hBetaEq16 a)
      (hBetaEq16 (scaleFirstCoordEquiv hc0 a)) n
  obtain ⟨g, hg⟩ := exists_sl2_galois_specialization modular_function_polynomial_in_j hAuxFact scaledFrickeValue β' p hf hinv hTopLeft
    (scaleFirstCoordEquiv hc0) hl ⊤ (fun _ _ => trivial) s hTopRight τ₁ τ₂ (fun _ => trivial) trivial h.symm
  let gi := (g⁻¹).1.map ((↑) : ℤ → ZMod p)
  refine ⟨!![c, 0; 0, 1] * gi, ?_, fun k w => ?_⟩
  · rw [det_mul, det_sl_two_mod_eq_one2, mul_one, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact hc
  by_cases hw : w = 0
  · subst hw
    rw [Matrix.mulVec_zero, fricke_function_zero_vector, fricke_function_zero_vector, map_zero]
  have hWitness : gi.mulVec w ≠ 0 := mulVec_map_ne_zero g⁻¹ hw
  have hMulVecInv : (g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← sl_two_reduction_mul2, mul_inv_cancel]
    simp
  have h1 : σ ((frickeScale k p : ℂ) *
      frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w)) τ₁) =
      (frickeScale k p : ℂ) * frickeFunction k p ![c * gi.mulVec w 0, gi.mulVec w 1] τ₂ :=
    hg ⟨gi.mulVec w, hWitness, k⟩
  rw [map_mul, map_natCast, hMulVecInv] at h1
  have hM : (frickeScale k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  rw [← Matrix.mulVec_mulVec, diag_mulVec]
  exact mul_left_cancel₀ hM h1

end ArithmeticResults.DegreeTheory
