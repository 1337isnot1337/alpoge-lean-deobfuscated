/- Reading edition
Constructs a bijection between cascade input states and pairs of quotient tuples with a
finite complement by combining injectivity and cardinality equality, deducing
nondegeneracy of the quotient family and existence of a complementary variable.
-/

module

public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds
public import P.Zeta.C.CascadeStateInjectivityRecovery
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade.QuotientEncoding

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D]

abbrev CarryInput (S : ScaleConditions) (D : Type) : Type := ResidueVector D S.totalVGram × ((j : Fin S.r) → ResidueVector D (S.N (j + 1)))

def stateBaseVal (p : CarryInput S D) (j : ℕ) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((p.1 c).val : ℤ)
  else if h : j ≤ S.r then ((p.2 ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def carryDigits (p : CarryInput S D) : (j : Fin S.r) → ResidueVector D (S.carryModulus j) := fun j c =>
  ((stateBaseVal p j c / S.P + stateBaseVal p (j + 1) c : ℤ) : ZMod (S.carryModulus j))

theorem N_r_eq_w_mul_P_pow : S.N S.r = S.w * S.P ^ (S.r + S.a) := by
  simp only [ScaleConditions.N, ScaleConditions.Ω, Nat.sub_self, zero_mul, add_zero]
  ring

def lastQuotient (p : CarryInput S D) : D → Fin (S.P ^ (S.r + S.a)) := fun c =>
  ⟨(p.2 ⟨S.r - 1, by have := S.hOneLeR4; omega⟩ c).val / S.w, by
    refine (Nat.div_lt_iff_lt_mul S.hWPos6).2 ?_
    have h1 : (p.2 ⟨S.r - 1, by have := S.hOneLeR4; omega⟩ c).val < S.N (S.r - 1 + 1) := ZMod.val_lt _
    have h2 : S.r - 1 + 1 = S.r := by have := S.hOneLeR4; omega
    have h3 : S.N (S.r - 1 + 1) = S.w * S.P ^ (S.r + S.a) := by rw [h2, N_r_eq_w_mul_P_pow]
    rw [mul_comm]
    exact h1.trans_eq h3⟩

def encodeCarryDigits (S : ScaleConditions) (D : Type) [Fintype D] [DecidableEq D] (p : CarryInput S D) :
    ((j : Fin S.r) → ResidueVector D (S.carryModulus j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  (carryDigits p, Fintype.equivFin _ (lastQuotient p))

theorem encoding_injective2 : Function.Injective (encodeCarryDigits S D) := by
  intro p p' h
  simp only [encodeCarryDigits, Prod.mk.injEq] at h
  obtain ⟨hH, hT⟩ := h
  have hT' := (Fintype.equivFin _).injective hT
  have key : ∀ c, ∀ j ≤ S.r, stateBaseVal p j c = stateBaseVal p' j c := by
    intro c
    refine StateRecovery.eq_of_carry_digits_and_last_quotient_eq S (fun j => stateBaseVal p j c) (fun j => stateBaseVal p' j c) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨((p.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [stateBaseVal]⟩
    · exact ⟨((p'.1 c).val : ℤ), Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _, by simp [stateBaseVal]⟩
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [stateBaseVal, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j h1 h2
      have hj0 : j ≠ 0 := by omega
      have e : j - 1 + 1 = j := by omega
      simp only [stateBaseVal, hj0, h2, dif_neg, dif_pos, not_false_eq_true]
      refine ⟨Int.natCast_nonneg _, ?_⟩
      have := ZMod.val_lt (p'.2 ⟨j - 1, by omega⟩ c)
      have e2 : S.N (j - 1 + 1) = S.N j := by rw [e]
      exact_mod_cast this.trans_eq e2
    · intro j hj
      exact congrFun (congrFun hH ⟨j, hj⟩) c
    · have hr0 : S.r ≠ 0 := by have := S.hOneLeR4; omega
      have hq := congrArg Fin.val (congrFun hT' c)
      simp only [lastQuotient] at hq
      simp only [stateBaseVal, hr0, le_refl, dif_neg, dif_pos, not_false_eq_true]
      rw [← Int.natCast_div, ← Int.natCast_div, hq]
  refine Prod.ext (funext fun c => ?_) (funext fun i => funext fun c => ?_)
  · have h0 := key c 0 (Nat.zero_le _)
    simp only [stateBaseVal, dif_pos] at h0
    have hOmegaNe : (S.Ω : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.Ω
    exact ZMod.val_injective _ (by exact_mod_cast mul_left_cancel₀ hOmegaNe h0)
  · have h1 := key c (i + 1) (by omega)
    have hSuccNe : (i : ℕ) + 1 ≠ 0 := by omega
    have hir : (i : ℕ) + 1 ≤ S.r := by omega
    simp only [stateBaseVal, hSuccNe, hir, dif_neg, dif_pos, not_false_eq_true, Nat.add_sub_cancel] at h1
    exact ZMod.val_injective _ (by exact_mod_cast h1)

theorem card_carry_input_eq_card_output : Fintype.card (CarryInput S D) =
    Fintype.card (((j : Fin S.r) → ResidueVector D (S.carryModulus j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a))))) := by
  have hN : ∀ j, S.N j = S.P * S.carryModulus j := DigitParameters.N_eq_P_mul_quot S
  have h0 : ∏ j : Fin S.r, S.N j = S.P ^ S.r * ∏ j : Fin S.r, S.carryModulus j := by
    simp only [hN, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : (∏ j : Fin S.r, S.N j) * S.N S.r = S.N 0 * ∏ j : Fin S.r, S.N (j + 1) := by
    have a := Fin.prod_univ_castSucc (fun j : Fin (S.r + 1) => S.N j)
    have b := Fin.prod_univ_succ (fun j : Fin (S.r + 1) => S.N j)
    simp only [Fin.coe_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ] at a b
    rw [← a, b]
  rw [DigitParameters.level_zero_eq, N_r_eq_w_mul_P_pow, h0] at h1
  have hpos : 0 < S.P ^ S.r * S.w := Nat.mul_pos (pow_pos (DigitParameters.base_pos S) _) S.hWPos6
  have hbase : S.totalVGram * ∏ j : Fin S.r, S.N (j + 1) = (∏ j : Fin S.r, S.carryModulus j) * S.P ^ (S.r + S.a) := by
    refine Nat.eq_of_mul_eq_mul_left hpos ?_
    calc S.P ^ S.r * S.w * (S.totalVGram * ∏ j : Fin S.r, S.N (j + 1))
        = S.Ω * S.totalVGram * ∏ j : Fin S.r, S.N (j + 1) := by simp only [ScaleConditions.Ω]; ring
      _ = S.P ^ S.r * (∏ j : Fin S.r, S.carryModulus j) * (S.w * S.P ^ (S.r + S.a)) := h1.symm
      _ = S.P ^ S.r * S.w * ((∏ j : Fin S.r, S.carryModulus j) * S.P ^ (S.r + S.a)) := by ring
  simp only [CarryInput, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_pow, Finset.prod_pow, ← mul_pow, ← pow_mul, pow_mul, ← mul_pow, hbase]

def stateEncodingEquiv (S : ScaleConditions) (D : Type) [Fintype D] [DecidableEq D] :
    CarryInput S D ≃ ((j : Fin S.r) → ResidueVector D (S.carryModulus j)) × Fin (Fintype.card (D → Fin (S.P ^ (S.r + S.a)))) :=
  Equiv.ofBijective (encodeCarryDigits S D) ((Fintype.bijective_iff_injective_and_card _).2 ⟨encoding_injective2, card_carry_input_eq_card_output⟩)

variable (L : Construction3 S D)

theorem nondegenerate_V_A : Uniform2 fun ω => (L.V ω, L.A ω) := by
  have h1 := nondegenerate_snd_of_pair (E := fun ω => L.baseCoord7 ω) (E' := fun ω => (L.V ω, L.A ω, L.U ω)) L.exists_uniform_multiplier_of_lifts
  have h2 := nondegenerate_comp_equiv h1 (Equiv.prodAssoc _ _ _).symm
  exact nondegenerate_fst_of_pair (E := fun ω => (L.V ω, L.A ω)) (E' := fun ω => L.U ω) h2

theorem stateEncodingEquiv_apply (ω : SampleDomain) : stateEncodingEquiv S D (L.V ω, L.A ω) =
    ((fun j : Fin S.r => L.H j ω), Fintype.equivFin _ (lastQuotient (L.V ω, L.A ω))) :=
  rfl

theorem nondegenerate_H : Uniform2 fun ω (j : Fin S.r) => L.H j ω := by
  have h := nondegenerate_comp_equiv (nondegenerate_V_A L) (stateEncodingEquiv S D)
  simp only [stateEncodingEquiv_apply] at h
  exact nondegenerate_fst_of_pair h

theorem exists_complement_H_V_A : ∃ (m : ℕ) (C : SampleDomain → Fin m),
    Uniform2 (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ determinedBy C (fun ω => (L.V ω, L.A ω)) ∧
      determinedBy (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) := by
  have h := nondegenerate_comp_equiv (nondegenerate_V_A L) (stateEncodingEquiv S D)
  simp only [stateEncodingEquiv_apply] at h
  refine ⟨_, fun ω => Fintype.equivFin _ (lastQuotient (L.V ω, L.A ω)), h,
    determined_comp (fun ω => (L.V ω, L.A ω)) (fun p => Fintype.equivFin _ (lastQuotient p)), ?_⟩
  intro ω ω' e
  refine (stateEncodingEquiv S D).injective ?_
  rw [stateEncodingEquiv_apply, stateEncodingEquiv_apply]
  exact e

end ZetaTheory.Local2.ModularCascade.QuotientEncoding
