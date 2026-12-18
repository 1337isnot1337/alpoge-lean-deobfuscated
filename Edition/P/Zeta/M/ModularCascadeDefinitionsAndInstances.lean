/- Reading edition
Defines cascade modulus parameters, their nonzero instances, a tuple of modular
random variables with a uniformity hypothesis, coordinatewise modular casts, alternating
signs, digit values, and recursive coupled variables across cascade levels.
Warning: the field `exists_uniform_multiplier_of_lifts` states uniformity of the tuple.
No multiplier or lift appears. `totalVGram` is a natural power, not a Gram quantity.
-/

module

public import P.ZeroEstimates.F.FieldReductionBasics
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

structure ScaleConditions where
  P : ℕ
  w : ℕ
  υ : ℕ
  a : ℕ
  r : ℕ
  sizeBound3 : ℕ
  hTwoLeP : 2 ≤ P
  hWPos6 : 0 < w
  hOneLeR4 : 1 ≤ r
  hParamPos2 : 0 < sizeBound3

namespace ScaleConditions

variable (S : ScaleConditions)

def Ω : ℕ := S.P ^ S.r * S.w

def N (j : ℕ) : ℕ := S.Ω * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def carryModulus (j : ℕ) : ℕ := S.P ^ (S.r - 1) * S.w * S.P ^ (S.a + (S.r - j) * (S.υ + 1))

def totalVGram : ℕ := S.P ^ (S.a + S.r * (S.υ + 1))

instance instNeZeroP : NeZero S.P := ⟨by have := S.hTwoLeP; omega⟩

instance instNeZeroOmega : NeZero S.Ω := ⟨(Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.hWPos6).ne'⟩

instance instNeZeroN (j : ℕ) : NeZero (S.N j) :=
  ⟨(Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne S.Ω)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance instNeZeroNDivP (j : ℕ) : NeZero (S.carryModulus j) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _) S.hWPos6) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _)).ne'⟩

instance instNeZeroVMod : NeZero S.totalVGram := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

instance instNeZeroUMod : NeZero S.sizeBound3 := ⟨S.hParamPos2.ne'⟩

instance instNeZeroPPow (k : ℕ) : NeZero (S.P ^ k) := ⟨(pow_pos (Nat.pos_of_ne_zero (NeZero.ne S.P)) _).ne'⟩

end ScaleConditions

variable {D : Type} [Fintype D] [DecidableEq D]

structure Construction3 (S : ScaleConditions) (D : Type) [Fintype D] [DecidableEq D] where
  baseCoord7 : SampleDomain → ResidueVector D S.Ω
  V : SampleDomain → ResidueVector D S.totalVGram
  A : SampleDomain → (j : Fin S.r) → ResidueVector D (S.N (j + 1))
  U : SampleDomain → Fin S.r → ResidueVector D S.sizeBound3
  exists_uniform_multiplier_of_lifts : Uniform2 fun ω => (baseCoord7 ω, V ω, A ω, U ω)

def castMod (q : ℕ) {n : ℕ} (x : ResidueVector D n) : ResidueVector D q := fun c => (((x c).val : ℕ) : ZMod q)

def divValMap (P m : ℕ) {n : ℕ} (x : ResidueVector D n) : ResidueVector D m := fun c => (((x c).val / P : ℕ) : ZMod m)

def alternatingSign (j : ℕ) : ℤ := (-1) ^ j

def digitValue (P : ℕ) (j : ℕ) (a T : ℤ) : ℤ :=
  if Even j then (T + a % P) % P - a % P else a % P - (a % P - T) % P

namespace Construction3

variable {S : ScaleConditions} (L : Construction3 S D)

def baseVal3 (j : ℕ) (ω : SampleDomain) (c : D) : ℤ :=
  if h0 : j = 0 then (S.Ω : ℤ) * ((L.V ω c).val : ℤ)
  else if h : j ≤ S.r then ((L.A ω ⟨j - 1, by omega⟩ c).val : ℤ) else 0

def T : ℕ → SampleDomain → D → ℤ
  | 0 => fun ω c => ((L.baseCoord7 ω c).val : ℤ)
  | j + 1 => fun ω c => (T j ω c - digitValue S.P j (L.baseVal3 j ω c) (T j ω c)) / S.P

def X (j : ℕ) : SampleDomain → ResidueVector D (S.N j) := fun ω c => ((L.baseVal3 j ω c + alternatingSign j * L.T j ω c : ℤ) : ZMod (S.N j))

def X' (j : ℕ) : SampleDomain → ResidueVector D (S.N j) := fun ω c =>
  L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j))

def δ (j : ℕ) : SampleDomain → ResidueVector D S.P := fun ω c => ((L.baseVal3 j ω c + alternatingSign j * L.T j ω c : ℤ) : ZMod S.P)

def H (j : ℕ) : SampleDomain → ResidueVector D (S.carryModulus j) := fun ω c => ((L.baseVal3 j ω c / S.P + L.baseVal3 (j + 1) ω c : ℤ) : ZMod (S.carryModulus j))

def upper_companion (k : ℕ) : SampleDomain → ResidueVector D (S.P ^ k) := fun ω => castMod (S.P ^ k) (L.baseCoord7 ω)

end Construction3

end ZetaTheory.Local2.ModularCascade
