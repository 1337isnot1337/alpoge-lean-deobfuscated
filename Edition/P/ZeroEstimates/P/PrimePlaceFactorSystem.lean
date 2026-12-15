/- Reading edition
Defines the local factor structure attached to an unramified prime ideal, proves its
existence with prescribed valuation from an approximate idempotent family, and constructs
induced group actions intertwining the embedding.
-/

module
public import P.ZeroEstimates.I.IdempotentFamilySplittingProperties
public import P.ZeroEstimates.S.SplittingClosedConstruction
public import P.ZeroEstimates.F.FactorEmbeddingActionDescent

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure ScalarStableDescent (T : Closed2) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : Closed2
  embed6 : MeasuredSystem.{0} O
  iso : ∀ (κ : Type) [Fintype κ], embed6.toSubmoduleModel.Sub κ ≃o T'.Sub κ
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  transfer6 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ IsScalarInvariant T ω S
  mapInter : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  embed_eq : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  mem_iff7 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.scale2 (-φ) (u κ))) atTop (𝓝 0)
  map_pow3 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.scale2 r S) = T.scale2 r (J κ S)
  actOn2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = regMap T ω (toCoordPolynomial t) (J κ S)
  mapAct : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.comap2 t) = regComap T ω (toCoordPolynomial t) (J κ' S)
  mapActLeft : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = regMap T ω t (J κ S)
  invMap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).comap2 t)) = regComap T ω t (J κ' S)
  mapRefl : ∀ {κ : Type} [Fintype κ] (A B : embed6.toSubmoduleModel.Sub κ), T'.rel (iso κ A) (iso κ B) = embed6.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : embed6.toSubmoduleModel.Sub κ),
    iso κ' (A.map (toCoordPolynomial t)) = (iso κ A).map t
  invIso : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : embed6.toSubmoduleModel.Sub κ'),
    iso κ (B.comap2 (toCoordPolynomial t)) = (iso κ' B).comap2 t
  mapPair2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : embed6.toSubmoduleModel.Sub κ) (B : embed6.toSubmoduleModel.Sub κ'),
    iso (κ ⊕ κ') (A.blockSum B) = (iso κ A).blockSum (iso κ' B)
  weight5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  shift8 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').comap2 t) ∈ T'.C κ
  mapMem3 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.scale2 r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.scale2 r S)).map t)
  compat8 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.scale2 r (S ⊓ iso κ (((iso κ').symm S').comap2 t)) =
      T'.scale2 r S ⊓ iso κ (((iso κ').symm (T'.scale2 r S')).comap2 t)
  lift8 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  basePlace : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  proj4 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.scale2 (val a : ℝ) S

namespace ScalarStableDescent
variable {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (placeData : ScalarStableDescent T ω P 𝔓 u f)

open Classical in
def invJ {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : placeData.T'.Sub κ :=
  if h : ∃ A, placeData.J κ A = S then h.choose else ⊥

end ScalarStableDescent

theorem exists_placeData_with_val [IsDedekindDomain O] (T : Closed2) (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.isPadicScaling P) {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hValEq14 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : IsIdempotentFamily2 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hDetNonzero2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ placeData : ScalarStableDescent T ω P 𝔓 u f, placeData.val = val := by
  classical
  obtain ⟨hNonempty⟩ := nonempty_of_pos T ω f hf
  obtain ⟨B, hB⟩ := exists_directSplitting_of_idempotent hT hε 𝔓 val hValEq14 hP hkAux4 hε0 hu f hf hcard hDetNonzero2
  subst hB
  exact ⟨{ T' := SplittingSublattice.splittingClosed hf hNonempty B
           embed6 := hNonempty.embed6
           iso := hNonempty.iso
           J := hNonempty.J
           transfer6 := hNonempty.transfer6
           mapInter := hNonempty.mapInter
           embed_eq := SplittingSublattice.J_origin_pow
           mem_iff7 := fun _ => Iff.rfl
           map_pow3 := fun r => fun S hS => SplittingSublattice.embed_scale_eq_tensorPow hS r
           actOn2 := hNonempty.actOn2
           mapAct := hNonempty.mapAct
           mapActLeft := SplittingSublattice.J_iso_map_eq_regMap
           invMap := SplittingSublattice.J_iso_comap_eq_regComap
           mapRefl := hNonempty.mapRefl
           iso_map := hNonempty.iso_map
           invIso := hNonempty.invIso
           mapPair2 := hNonempty.mapPair2
           weight5 := SplittingSublattice.iso_map_mem_closedSupported
           shift8 := SplittingSublattice.inf_iso_comap_mem_closedSupported
           mapMem3 := fun r => fun t S hS => SplittingSublattice.scale_iso_map r t hS
           compat8 := fun r => fun t S hS S' hS' => SplittingSublattice.scale_inf_iso_comap r t hS hS'
           lift8 := SplittingSublattice.iso_map_pow_le_pow
           val := val
           basePlace := hValEq14
           proj4 := hP
           scalar := fun a ha S hS => (hNonempty.J _).injective (by
             refine (SplittingSublattice.J_iso_map_eq_regMap (a • (1 : Matrix _ _ O)) S).trans ?_
             change regSmul T ω a (hNonempty.J _ S) = hNonempty.J _ (SplittingSublattice.tensorPowShift hNonempty (val a : ℝ) S)
             rw [SplittingSublattice.embed_scale_eq_tensorPow hS]
             exact regSmul_eq_scale_val_of_supportedOn hT hε 𝔓 val hValEq14 hP hkAux4 hε0 B hu hS.1 (hNonempty.isScalarInvariant_J S) hS.2 a ha) }, rfl⟩

theorem exists_restricted_groupAction {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.isPadicScaling P)
    {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : IsIdempotentFamily2 T ω ε u) {f : ℕ} (placeData : ScalarStableDescent T ω P 𝔓 u f) {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) :
    ∃ a' : placeData.T'.GroupAction2 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ placeData.T'.C κ, placeData.J κ (a'.app g S) = a.app g (placeData.J κ S) :=
  exists_restricted_group_action hT hε hu ⟨placeData.T', placeData.J, placeData.transfer6, placeData.mapInter, placeData.embed_eq, placeData.mem_iff7, placeData.map_pow3, placeData.actOn2, placeData.mapAct⟩ a

end ZeroEstimates.Field
