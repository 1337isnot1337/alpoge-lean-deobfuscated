/- Reading edition
Defines Frobenius prime pairs, averaged class-function values, logarithmic Artin series,
the fixing subgroup with its map to the relative Galois group, and matching conditions
linking Galois and Hecke characters.
-/

module

public import P.Zeta.A.ArtinLFunctionStatements
public import P.Zeta.I.InducedCharacterStatements
public import P.Zeta.H.HeckeCharacterLFunctions
public import P.Zeta.G.GaloisCharacterHeckeRealization
public import P.Zeta.F.FrobeniusLogDerivativeData
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace ZetaTheory

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def frobeniusPrimePairs (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def averageFrobeniusValue (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ frobeniusPrimePairs (L := L) v j, φ x.2) / ((frobeniusPrimePairs (L := L) v j).ncard : ℂ)

def artinLogTerm (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  averageFrobeniusValue φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def artinLogSeries (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, artinLogTerm φ s vj

def representationTrace {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def fixingSubgroup3 : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def toRelativeGal (h : fixingSubgroup3 K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def toRelativeGalHom : fixingSubgroup3 K L →* Gal(L/K) where
  toFun := toRelativeGal
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def restrictCharacter (ψ : Gal(L/K) →* ℂˣ) : fixingSubgroup3 K L →* ℂˣ :=
  ψ.comp toRelativeGalHom

open scoped Classical in
def matchesAtFinitePrimes [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
    c.toFun (Q.under (𝓞 K)) = if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0

def matchesAtRealPlaces (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K) : Prop :=
  ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
    φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.realSignPlaces ↔ ψ τ ≠ 1)

def pullbackClassFunction (φ : Gal(L/K) → ℂ) (h : fixingSubgroup3 K L) : ℂ :=
  φ (toRelativeGal h)

def frobeniusLogSeries [IsGalois ℚ L] (σ : Gal(L/ℚ)) (s : ℂ) : ℂ :=
  ∑' pj, frobeniusPowerTerm (ZeroEstimates.frobeniusShare L) σ s pj

end

end ZetaTheory
