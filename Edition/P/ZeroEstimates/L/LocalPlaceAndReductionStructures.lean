/- Reading edition
Defines structures for an integral local place model over a domain and its residue field
reduction, along with matrix pushforward, pullback, defect functionals, and filtration
reduction.
-/

module
public import P.ZeroEstimates.F.FieldReductionBasics

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev toCoordPolynomial {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure IntegralModelData (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : FiniteRankModel.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  mass_eq_one : M.mass2 = 1
  T : Closed2
  embed6 : MeasuredSystem.{0} O
  iso : ∀ (κ : Type) [Fintype κ], embed6.toSubmoduleModel.Sub κ ≃o T.Sub κ
  mapRefl : ∀ {κ : Type} [Fintype κ] (A B : embed6.toSubmoduleModel.Sub κ), T.rel (iso κ A) (iso κ B) = embed6.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : embed6.toSubmoduleModel.Sub κ),
    iso κ' (A.map (toCoordPolynomial t)) = (iso κ A).map t
  invIso : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : embed6.toSubmoduleModel.Sub κ'),
    iso κ (B.comap2 (toCoordPolynomial t)) = (iso κ' B).comap2 t
  mapPair2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : embed6.toSubmoduleModel.Sub κ) (B : embed6.toSubmoduleModel.Sub κ'),
    iso (κ ⊕ κ') (A.blockSum B) = (iso κ A).blockSum (iso κ' B)
  weight5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  shift8 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').comap2 t) ∈ T.C κ
  mapMem3 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.scale2 r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.scale2 r S)).map t)
  compat8 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.scale2 r (S ⊓ iso κ (((iso κ').symm S').comap2 t)) =
      T.scale2 r S ⊓ iso κ (((iso κ').symm (T.scale2 r S')).comap2 t)
  lift8 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  basePlace : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  proj4 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.scale2 (val a : ℝ) S
  placeImage : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  pure2 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.isIntegralSaturated (placeImage S) ∧ T.growthRate (placeImage S) = FiniteRankModel.size2 S
  blockSum3 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    placeImage (S.blockSum S' : M.Sub (κ ⊕ κ')) = (placeImage S).blockSum (placeImage S')
  frobeniusLift_comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    placeImage (S ⊓ S'.comap2 (toF t)) = placeImage S ⊓ iso κ (((iso κ').symm (placeImage S')).comap2 t)
  map_frobenius_lift2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (placeImage S)).map t) ≤ placeImage (S.map (toF t))

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def map25 (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def comap9 (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).comap2 t)

def stageFactor : IndexSet (M.Sub Unit) :=
  IndexSet.mkUniv B.T B.mass_eq_one B.placeImage (fun S => (B.pure2 S).1) (fun S => (B.pure2 S).2)

def tau2 (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.placeImage (S.map (toF t))) (B.map25 t (B.placeImage S))

def localJoinDefect (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.placeImage (S ⊔ S')) (B.placeImage S ⊔ B.placeImage S')

end IntegralModelData

structure ReductionData6 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : FiniteRankModel.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) (ι : O →+* algClosureZMod P)
    (R : FiniteRankModel.{0} (algClosureZMod P)) where
  ker : RingHom.ker ι = 𝔓
  residueMass : R.mass2 = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toSubmoduleModel.Sub κ
  dim_red : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), FiniteRankModel.size2 (M := R) (red S) = FiniteRankModel.size2 S
  red_top : red (⊤ : M.Sub Unit) = ⊤
  red_add : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.blockSum S' : M.Sub (κ ⊕ κ')) = (red S).blockSum (red S')
  red_shift_bounds : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  mapImage : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.tau2 t S
  mapPreimage : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    FiniteRankModel.size2 (M := R) ((red S).map (t.map ι)) = B.T.growthRate (B.map25 t (B.placeImage S))

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

def restrictValue (y : M.F) : R.F := Filtration2.map2 (Z.red (κ := Unit)) (fun S => Z.dim_red S) Z.red_top y

end ReductionData6

end ZeroEstimates.Field
