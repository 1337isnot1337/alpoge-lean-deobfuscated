/- Reading edition
Defines digit shifting maps between residues modulo q and triples of residues, proves the
encoding and decoding round trip under admissibility inequalities, and gives monotonicity,
union and counting bounds for probabilities.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace DigitShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def innerDigit (a : ZMod q) : ℕ := a.val % Ω / P

def shiftDown (a : ZMod q) (b : ZMod D) : ZMod q := a - ((P * b.val : ℕ) : ZMod q)

def digitGap (a : ZMod q) (b : ZMod D) : ZMod D := b - ((innerDigit P Ω a : ℕ) : ZMod D)

def leadingCoefficientSpace (a : ZMod q) (b : ZMod D) : ℕ := P * (digitGap P Ω a b).val / Ω

def carryDigit2 (a : ZMod q) (b : ZMod D) : ZMod D := b + ((innerDigit P Ω (shiftDown P a b) : ℕ) : ZMod D)

def Good (a : ZMod q) (b : ZMod D) : Prop :=
  P * b.val ≤ a.val ∧ innerDigit P Ω a ≤ b.val ∧ P ≤ P * (digitGap P Ω a b).val % Ω ∧
    b.val + innerDigit P Ω (shiftDown P a b) < D

def ofResidueLevel (c : ZMod q × ℕ) : ZMod P × ℕ × ZMod D :=
  ((c.1.val : ZMod P), c.1.val / Ω - 1 - c.2,
    (((c.1.val - (c.1.val / Ω - 1 - c.2) * Ω) / P : ℕ) : ZMod D))

def packIndex (c : ZMod P × ℕ × ZMod D) : ℕ :=
  c.2.1 * Ω + (c.1 - ((c.2.1 * Ω : ℕ) : ZMod P)).val + P * c.2.2.val

def toResidueLevel (c : ZMod P × ℕ × ZMod D) : ZMod q × ℕ :=
  ((packIndex P Ω c : ZMod q), packIndex P Ω c / Ω - 1 - c.2.1)

theorem sub_mul_div_eq_and_le {n y : ℕ} (hP : 0 < P) (hPos22 : 0 < Ω) (ha : P * y ≤ n) (hb : n % Ω / P ≤ y)
    (hd : P ≤ P * (y - n % Ω / P) % Ω) :
    (n - P * y) / Ω = n / Ω - 1 - P * (y - n % Ω / P) / Ω ∧ P * (y - n % Ω / P) / Ω + 1 ≤ n / Ω := by
  have hDivModOmega := Nat.div_add_mod n Ω
  have hRemDivModP := Nat.div_add_mod (n % Ω) P
  have hRemModPLt : n % Ω % P < P := Nat.mod_lt _ hP
  have hShiftDivModOmega := Nat.div_add_mod (P * (y - n % Ω / P)) Ω
  have hShiftModLtOmega : P * (y - n % Ω / P) % Ω < Ω := Nat.mod_lt _ hPos22
  have hShiftAddQuotient : P * (y - n % Ω / P) + P * (n % Ω / P) = P * y := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have hCA : Ω * (P * (y - n % Ω / P) / Ω) < Ω * (n / Ω) := by omega
  have hCLtA := Nat.lt_of_mul_lt_mul_left hCA
  refine ⟨?_, by omega⟩
  obtain ⟨V, hV⟩ : ∃ V, V = n / Ω - 1 - P * (y - n % Ω / P) / Ω := ⟨_, rfl⟩
  have hA : n / Ω = V + P * (y - n % Ω / P) / Ω + 1 := by omega
  have hOmegaMulQuotient : Ω * (n / Ω) = Ω * V + Ω * (P * (y - n % Ω / P) / Ω) + Ω := by rw [hA]; ring
  rw [← hV]
  have h1 : (n - P * y - Ω * V) + Ω * V = n - P * y := by omega
  have h2 : n - P * y - Ω * V < Ω := by omega
  exact ((Nat.div_mod_unique hPos22).2 ⟨h1, h2⟩).1

theorem encode_decode_roundtrip [NeZero q] [NeZero D] (hP : 0 < P) (hPos22 : 0 < Ω) {a : ZMod q} {b : ZMod D}
    (h : Good P Ω a b) :
    ofResidueLevel P Ω (a, leadingCoefficientSpace P Ω a b) = (((shiftDown P a b).val : ZMod P), (shiftDown P a b).val / Ω, carryDigit2 P Ω a b) ∧
      toResidueLevel P Ω (((shiftDown P a b).val : ZMod P), (shiftDown P a b).val / Ω, carryDigit2 P Ω a b) = (a, leadingCoefficientSpace P Ω a b) := by
  obtain ⟨ha, hb, hd, hc⟩ := h
  have hb' : a.val % Ω / P ≤ b.val := hb
  have hx : (shiftDown P a b).val = a.val - P * b.val := by
    have h1 : shiftDown P a b = ((a.val - P * b.val : ℕ) : ZMod q) := by
      unfold shiftDown
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt a))]
  have hShiftVal : (digitGap P Ω a b).val = b.val - a.val % Ω / P := by
    have h1 : digitGap P Ω a b = ((b.val - a.val % Ω / P : ℕ) : ZMod D) := by
      unfold digitGap innerDigit
      rw [Nat.cast_sub hb', ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt b))]
  have hs : innerDigit P Ω (shiftDown P a b) = (a.val - P * b.val) % Ω / P := by
    unfold innerDigit
    rw [hx]
  have hny : (carryDigit2 P Ω a b).val = b.val + (a.val - P * b.val) % Ω / P := by
    have hc' : b.val + (a.val - P * b.val) % Ω / P < D := by rw [← hs]; exact hc
    have h1 : carryDigit2 P Ω a b = ((b.val + (a.val - P * b.val) % Ω / P : ℕ) : ZMod D) := by
      unfold carryDigit2
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hc']
  have hcell : leadingCoefficientSpace P Ω a b = P * (b.val - a.val % Ω / P) / Ω := by
    unfold leadingCoefficientSpace
    rw [hShiftVal]
  have hd' : P ≤ P * (b.val - a.val % Ω / P) % Ω := by rw [← hShiftVal]; exact hd
  obtain ⟨hV, hCA⟩ := sub_mul_div_eq_and_le P Ω hP hPos22 ha hb' hd'
  rw [hcell]
  rw [hx]
  generalize hxv : a.val - P * b.val = index8 at hV hny hs
  have hAValDecomp : a.val = index8 + P * b.val := by omega
  have hOutsideDivModOmega := Nat.div_add_mod index8 Ω
  have hOutsideRemDivModP := Nat.div_add_mod (index8 % Ω) P
  have hOutsideRemModPLt : index8 % Ω % P < P := Nat.mod_lt _ hP
  generalize hC : P * (b.val - a.val % Ω / P) / Ω = C at hV hCA
  refine ⟨?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((a.val : ℕ) : ZMod P) = ((index8 : ℕ) : ZMod P)
      rw [hAValDecomp, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    · show a.val / Ω - 1 - C = index8 / Ω
      exact hV.symm
    · show (((a.val - (a.val / Ω - 1 - C) * Ω) / P : ℕ) : ZMod D) = carryDigit2 P Ω a b
      have hAValSubDecomp : a.val - index8 / Ω * Ω = index8 % Ω % P + P * (index8 % Ω / P + b.val) := by
        have hmul : P * (index8 % Ω / P + b.val) = P * (index8 % Ω / P) + P * b.val := Nat.mul_add _ _ _
        have hcomm : index8 / Ω * Ω = Ω * (index8 / Ω) := Nat.mul_comm _ _
        omega
      rw [← hV, hAValSubDecomp, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hOutsideRemModPLt, Nat.zero_add]
      unfold carryDigit2
      rw [hs, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]
  · have hsub : index8 - index8 / Ω * Ω = index8 % Ω := by
      have hcomm : index8 / Ω * Ω = Ω * (index8 / Ω) := Nat.mul_comm _ _
      omega
    have hle : index8 / Ω * Ω ≤ index8 := Nat.div_mul_le_self index8 Ω
    have hw : (((index8 : ℕ) : ZMod P) - ((index8 / Ω * Ω : ℕ) : ZMod P)).val = index8 % Ω % P := by
      rw [← Nat.cast_sub hle, hsub, ZMod.val_natCast]
    have hRecoverAVal : packIndex P Ω (((index8 : ℕ) : ZMod P), index8 / Ω, carryDigit2 P Ω a b) = a.val := by
      unfold packIndex
      simp only
      rw [hw, hny]
      have hmul : P * (b.val + index8 % Ω / P) = P * b.val + P * (index8 % Ω / P) := Nat.mul_add _ _ _
      have hcomm : index8 / Ω * Ω = Ω * (index8 / Ω) := Nat.mul_comm _ _
      omega
    unfold toResidueLevel
    rw [hRecoverAVal, ZMod.natCast_zmod_val]
    refine Prod.ext rfl ?_
    show a.val / Ω - 1 - index8 / Ω = C
    omega

theorem prob_mono8 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun ω hω => h ω hω)

theorem prob_or_le_add (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B := by
  unfold prob
  rw [Set.setOf_or]
  exact measureReal_union_le _ _

theorem prob_le_card_div_of_uniform {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) (p : Γ → Prop) (N : ℕ)
    (h : ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ N) :
    prob (fun ω => p (E ω)) ≤ (N : ℝ) / Fintype.card Γ := by
  classical
  rw [Locality.prob_uniform_pred hE p]
  unfold FiniteEntropy.prob
  gcongr
  exact_mod_cast (@h _)

end DigitShift
end ZeroEstimates
