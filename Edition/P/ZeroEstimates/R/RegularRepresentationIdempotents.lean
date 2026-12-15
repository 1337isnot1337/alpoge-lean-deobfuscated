/- Reading edition
Defines regular-representation pushforward, pullback, and scalar-action operators on
submodules along with integer equivalence matrices, approximate idempotent sequences
modulo powers of P, and submodule families realized by such sequences.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def regMap (t : Matrix κ' κ O) (S : T.Sub (κ × D)) : T.Sub (κ' × D) := S.map (reg2 ω t)

def regComap (t : Matrix κ' κ O) (S : T.Sub (κ' × D)) : T.Sub (κ × D) := S.comap2 (reg2 ω t)

def regSmul [DecidableEq κ] (a : O) (S : T.Sub (κ × D)) : T.Sub (κ × D) :=
  regMap T ω (a • (1 : Matrix κ κ O)) S

def IsScalarInvariant [DecidableEq κ] (S : T.Sub (κ × D)) : Prop := ∀ a : O, regSmul T ω a S ≤ S

def equivMatrixInt {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a => if e a = b then 1 else 0

def IsApproxIdempotentSeq (P : ℕ) (ε : ℕ → O) : Prop :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

def IsIdempotentFamily2 (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.scale2 N (T.o.pow (κ × D)) = regSmul T ω (ε N) (T.o.pow (κ × D)) ⊔ T.scale2 N (T.o.pow (κ × D))

end ZeroEstimates.Field
