/- Reading edition
Encodes exponent vectors as binary digit assignments with shifted monomials, shows the
encoding is injective, and represents any bounded-norm Laurent polynomial with variables
in range as a signed sum of encoded monomials.
-/

module
public import P.Auxiliary.F.FrameReductionComposition
import P.Auxiliary.N.NormRankToolkitForLineFamilies

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MonomialEncoding
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section

def centeredExponent (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (binaryEncode v : ℤ) - 2 ^ d)

abbrev ComplexSubfield (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def encodedMonomial {i d : ℕ} (φ : ComplexSubfield i d → F) : LaurentPoly := ∏ j : Fin (i + 1), mono j (centeredExponent d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma normFromZero_encodedMonomial_le (hD : 2 ^ d ≤ D) (φ : ComplexSubfield i d → F) : norm2 D (encodedMonomial φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [encodedMonomial] using LayeredLineFamily.norm_prod_le_pow_two (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (centeredExponent d fun t => φ (j, t))) fun j => by
      have h1 : ((binaryEncode fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ binaryEncode_lt_two_pow fun t => φ (j, t)
      refine (norm_mono_le_two (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [centeredExponent] <;> linarith [Nat.cast_nonneg (α := ℤ) (binaryEncode fun t => φ (j, t))]

lemma varsInRange_encodedMonomial (φ : ComplexSubfield i d → F) : VarsInRange 0 (i + 1) (encodedMonomial φ) :=
  VarsInRange.abelianProd fun j _ => supportedIn_mono _ (Nat.zero_le _) j.isLt

lemma prod_mono_eq_monomialOf {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = monomialOf (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, monomialOf, AddMonoidAlgebra.prod_single]

lemma mono_sign_eq_mul (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : LaurentPoly) := by
  cases s <;> simp [mono]

def discriminant_estimates_le_bound (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encodeState (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : ComplexSubfield i d) : F := binaryDecode (d + 1) (discriminant_estimates_le_bound d c p a.1) a.2

lemma binaryEncode_digitAssignment (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    binaryEncode (fun t => encodeState d c p (j, t)) = discriminant_estimates_le_bound d c p j := by
  show binaryEncode (binaryDecode (d + 1) (discriminant_estimates_le_bound d c p j)) = _
  refine binaryEncode_binaryDecode ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [discriminant_estimates_le_bound, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [discriminant_estimates_le_bound, Fin.snoc_castSucc]; omega

lemma encode_state_injective (h : c + m < 2 ^ d) : (encodeState (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : discriminant_estimates_le_bound d c p j = discriminant_estimates_le_bound d c q j := by
    rw [← binaryEncode_digitAssignment h p j, ← binaryEncode_digitAssignment h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [discriminant_estimates_le_bound, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma encodedMonomial_digitAssignment (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    encodedMonomial (encodeState d c p) = monomialOf (exponentVector Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [encodedMonomial, centeredExponent, binaryEncode_digitAssignment h, Fin.prod_univ_castSucc, discriminant_estimates_le_bound, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [prod_mono_eq_monomialOf, exponentVector]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

theorem exists_signed_monomial_representation {w : LaurentPoly} (hD : 0 < D) (hn : norm2 D w ≤ 2 ^ m) (he : VarsInRange 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (ComplexSubfield i d → F) → SignType, AgreesOffVar i (∑ φ, encodedMonomial φ * (β φ : LaurentPoly)) w := by
  obtain ⟨b, hb⟩ := dual_core_variant (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e hEMem j hj => ⟨⟨j, (he e hEMem j hj).2⟩, rfl⟩
  have hi := encode_state_injective (i := i) (m := m) h
  let β := Function.extend (encodeState (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => encodedMonomial (encodeState d (D * m) p) * ((b p.1 p.2 : SignType) : LaurentPoly))
    (fun φ => encodedMonomial φ * (β φ : LaurentPoly)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, encodedMonomial_digitAssignment h, mul_assoc, ← mono_sign_eq_mul] using hb

end
end AuxiliaryTheory.SignedSumProduct.MonomialEncoding
