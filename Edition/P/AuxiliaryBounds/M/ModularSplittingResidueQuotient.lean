/- Reading edition
Splits ℤ/AB into residue modulo A and a quotient digit via an explicit equivalence,
preserving nondegeneracy and identifying the resulting partition elements with a
residue-quotient pair.
-/

module
public import P.AuxiliaryBounds.R.ResidueQuotientMixtureBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

def residueLow {commonModulus : ℕ} (targetModulus : ℕ) (L : SampleDomain → ZMod commonModulus) : SampleDomain → ZMod targetModulus := fun ω => ((L ω).val : ZMod targetModulus)

def quotientDigit {commonModulus : ℕ} (targetModulus v : ℕ) [NeZero v] (L : SampleDomain → ZMod commonModulus) : SampleDomain → Fin v :=
  fun ω => ⟨((L ω).val / targetModulus) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem eq_of_mod_div_eq {commonModulus : ℕ} [NeZero commonModulus] (targetModulus : ℕ) {x y : ZMod commonModulus} (h1 : x.val % targetModulus = y.val % targetModulus)
    (h2 : x.val / targetModulus = y.val / targetModulus) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val targetModulus, ← Nat.mod_add_div y.val targetModulus, h1, h2])

theorem div_lt_of_lt_mul2 {a targetModulus v : ℕ} (hBasePos3 : 0 < targetModulus) (ha : a < targetModulus * v) : a / targetModulus < v :=
  (Nat.div_lt_iff_lt_mul hBasePos3).2 (by rwa [mul_comm] at ha)

def zmodSplitEquiv {commonModulus : ℕ} [NeZero commonModulus] (targetModulus v : ℕ) [NeZero targetModulus] [NeZero v] (h : targetModulus * v = commonModulus) :
    ZMod commonModulus ≃ ZMod targetModulus × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod targetModulus), ⟨(x.val / targetModulus) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have hBasePos3 : 0 < targetModulus := Nat.pos_of_ne_zero (NeZero.ne targetModulus)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hValEq := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at hValEq
      rw [Nat.mod_eq_of_lt (div_lt_of_lt_mul2 hBasePos3 (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (div_lt_of_lt_mul2 hBasePos3 (h ▸ ZMod.val_lt y))] at h2
      exact eq_of_mod_div_eq targetModulus hValEq h2, by simp [ZMod.card, h]⟩)

theorem nondegenerate_split2 {κ : Type} [Fintype κ] [DecidableEq κ] {commonModulus : ℕ} [NeZero commonModulus] (targetModulus v : κ → ℕ)
    [∀ k, NeZero (targetModulus k)] [∀ k, NeZero (v k)] (h : ∀ k, targetModulus k * v k = commonModulus) (L : κ → SampleDomain → ZMod commonModulus)
    (hL : Uniform2 fun ω k => L k ω) :
    Uniform2 fun ω k => (residueLow (targetModulus k) (L k) ω, quotientDigit (targetModulus k) (v k) (L k) ω) := by
  exact Locality.nondegenerate_comp_equiv hL (Equiv.piCongrRight fun k => zmodSplitEquiv (targetModulus k) (v k) (h k))

theorem partition_split_eq_trivial {K : Type} [Field K] (W : EquivariantModel K) (P : ℕ) {commonModulus targetModulus Ω v : ℕ} [NeZero targetModulus] [NeZero v]
    (hA : targetModulus * v = commonModulus) (hPos22 : Ω ∣ targetModulus) (hOmegaPos5 : 0 < Ω) (L : SampleDomain → ZMod commonModulus) :
    partitionValue W (fun ω => (((residueLow targetModulus L ω).val : ZMod P), (residueLow targetModulus L ω).val / Ω, quotientDigit targetModulus v L ω)) =
      partitionValue W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := hPos22
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => div_lt_of_lt_mul2 hpos (ZMod.val_lt _)
  have hDivDecomp : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ hOmegaPos5]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply partitionElement_eq_of_refines
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, residueLow, quotientDigit, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, residueLow, quotientDigit, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [hDivDecomp (L ω).val, hDivDecomp (L ω').val, hc, hr]⟩

theorem partition_trivial_eq_residueQuotient {K : Type} [Field K] (W : EquivariantModel K) (P : ℕ) {commonModulus Ω v' : ℕ} [NeZero commonModulus]
    (hB : commonModulus = Ω * v') (L : SampleDomain → ZMod commonModulus) :
    partitionValue W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = partitionValue W (residueQuotientPair P Ω v' L) := by
  subst hB
  have hOmegaPos5 : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hVPos : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => div_lt_of_lt_mul2 hOmegaPos5 (ZMod.val_lt _)
  apply partitionElement_eq_of_refines
  · intro ω ω' h
    simp only [residueQuotientPair, pair2, project2, lift2, digitQuotient, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [residueQuotientPair, pair2, project2, lift2, digitQuotient, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end ZeroEstimates
