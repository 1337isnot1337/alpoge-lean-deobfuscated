/- Reading edition
Defines an order embedding of a closed tower onto the ring-invariant subobjects of
another, proves it preserves lattice operations, and descends group actions along the
embedding under p-adic scaling and idempotent approximation hypotheses.
-/

module
public import P.ZeroEstimates.I.IdempotentFamilySplittingProperties
public import P.Auxiliary.S.ShiftedBaseLatticeProperties

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure FactorEmbedding (T : Closed2) (ω : Module.Basis D ℤ O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : Closed2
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

namespace FactorEmbedding
variable {T : Closed2} {ω : Module.Basis D ℤ O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ}
  (hRep17 : FactorEmbedding T ω u f)

open Classical in
def inv2 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : hRep17.T'.Sub κ :=
  if h : ∃ A, hRep17.J κ A = S then h.choose else ⊥

theorem j_preimage_eq_of_mem_range {κ : Type} [Fintype κ] {S : T.Sub (κ × D)} (h : ∃ A, hRep17.J κ A = S) : hRep17.J κ (hRep17.inv2 S) = S := by
  simp only [inv2, h, ↓reduceDIte]
  exact h.choose_spec

theorem ring_invariant_J {κ : Type} [Fintype κ] [DecidableEq κ] (A : hRep17.T'.Sub κ) : IsScalarInvariant T ω (hRep17.J κ A) :=
  (hRep17.transfer6 _).1 ⟨A, rfl⟩

theorem ring_invariant_sup {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : IsScalarInvariant T ω S)
    (h' : IsScalarInvariant T ω S') : IsScalarInvariant T ω (S ⊔ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [regSmul, regMap] at h1 h2 ⊢
  rw [SubmoduleModel.Sub.map_sup2]
  exact sup_le_sup h1 h2

theorem ring_invariant_inf {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : IsScalarInvariant T ω S)
    (h' : IsScalarInvariant T ω S') : IsScalarInvariant T ω (S ⊓ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [regSmul, regMap] at h1 h2 ⊢
  exact le_inf ((SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans h1) ((SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans h2)

theorem J_sup {κ : Type} [Fintype κ] (A B : hRep17.T'.Sub κ) : hRep17.J κ (A ⊔ B) = hRep17.J κ A ⊔ hRep17.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (hRep17.transfer6 (hRep17.J κ A ⊔ hRep17.J κ B)).2 (ring_invariant_sup (hRep17.ring_invariant_J A) (hRep17.ring_invariant_J B))
  have hA : A ≤ W := (hRep17.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_left)
  have hB : B ≤ W := (hRep17.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_right)
  refine le_antisymm ?_ (sup_le ((hRep17.J κ).monotone le_sup_left) ((hRep17.J κ).monotone le_sup_right))
  rw [← hW]
  exact (hRep17.J κ).monotone (sup_le hA hB)

theorem J_inf {κ : Type} [Fintype κ] (A B : hRep17.T'.Sub κ) : hRep17.J κ (A ⊓ B) = hRep17.J κ A ⊓ hRep17.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (hRep17.transfer6 (hRep17.J κ A ⊓ hRep17.J κ B)).2 (ring_invariant_inf (hRep17.ring_invariant_J A) (hRep17.ring_invariant_J B))
  have hA : W ≤ A := (hRep17.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_left)
  have hB : W ≤ B := (hRep17.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_right)
  refine le_antisymm (le_inf ((hRep17.J κ).monotone inf_le_left) ((hRep17.J κ).monotone inf_le_right)) ?_
  rw [← hW]
  exact (hRep17.J κ).monotone (le_inf hA hB)

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

theorem inv_action_spec (hT : T.isPadicScaling P) (hε : IsApproxIdempotentSeq P ε) (hu : IsIdempotentFamily2 T ω ε u) (a : T.GroupAction2 Γ) (g : Γ)
    {κ : Type} [Fintype κ] {S : hRep17.T'.Sub κ} (hS : S ∈ hRep17.T'.C κ) :
    hRep17.J κ (hRep17.inv2 (a.app g (hRep17.J κ S))) = a.app g (hRep17.J κ S) ∧ hRep17.inv2 (a.app g (hRep17.J κ S)) ∈ hRep17.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := (hRep17.mem_iff7 S).1 hS
  have hst : IsScalarInvariant T ω (a.app g (hRep17.J κ S)) := fun c => by
    have h1 := hRep17.ring_invariant_J S c
    simp only [regSmul, regMap] at h1 ⊢
    have hm : (hRep17.J κ S).map (reg2 ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.mapMem _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.app_le_app_iff g hm hC).2 h1
  have hJRecoverApp : hRep17.J κ (hRep17.inv2 (a.app g (hRep17.J κ S))) = a.app g (hRep17.J κ S) := hRep17.j_preimage_eq_of_mem_range ((hRep17.transfer6 _).2 hst)
  refine ⟨hJRecoverApp, (hRep17.mem_iff7 _).2 ⟨?_, ?_⟩⟩
  · rw [hJRecoverApp]
    exact a.mem g _ hC
  · rw [hJRecoverApp]
    have hUMemC : u κ ∈ T.C (κ × D) := (hu κ).1
    have hRelFunEq : (fun φ : ℝ => T.rel (a.app g (hRep17.J κ S)) (T.scale2 (-φ) (u κ))) =
        fun φ : ℝ => T.rel (hRep17.J κ S) (T.scale2 (-φ) (u κ)) := by
      funext φ
      have h1 : a.app g (T.scale2 (-φ) (u κ)) = T.scale2 (-φ) (u κ) := by
        rw [a.scale2 g (-φ) _ hUMemC, groupAction_idempotentFamily_eq T ω hT hε hu a g]
      calc T.rel (a.app g (hRep17.J κ S)) (T.scale2 (-φ) (u κ))
          = T.rel (a.app g (hRep17.J κ S)) (a.app g (T.scale2 (-φ) (u κ))) := by rw [h1]
        _ = T.rel (hRep17.J κ S) (T.scale2 (-φ) (u κ)) := a.rel g _ hC _ (T.tensorPow_mem (-φ) _ hUMemC)
    rw [hRelFunEq]
    exact hlim

open Classical in
def restrictApp (a : T.GroupAction2 Γ) (g : Γ) {κ : Type} [Fintype κ] (S : hRep17.T'.Sub κ) : hRep17.T'.Sub κ :=
  if S ∈ hRep17.T'.C κ then hRep17.inv2 (a.app g (hRep17.J κ S)) else S

theorem restrict_app_of_mem (a : T.GroupAction2 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : hRep17.T'.Sub κ} (hS : S ∈ hRep17.T'.C κ) :
    hRep17.restrictApp a g S = hRep17.inv2 (a.app g (hRep17.J κ S)) := by
  unfold restrictApp
  split_ifs
  rfl

theorem restrict_app_of_not_mem (a : T.GroupAction2 Γ) (g : Γ) {κ : Type} [Fintype κ] {S : hRep17.T'.Sub κ}
    (hS : S ∉ hRep17.T'.C κ) : hRep17.restrictApp a g S = S := by
  unfold restrictApp
  split_ifs
  rfl

variable (hT : T.isPadicScaling P) (hε : IsApproxIdempotentSeq P ε) (hu : IsIdempotentFamily2 T ω ε u) (a : T.GroupAction2 Γ)
include hT hε hu

theorem J_restrict_app (g : Γ) {κ : Type} [Fintype κ] {S : hRep17.T'.Sub κ} (hS : S ∈ hRep17.T'.C κ) :
    hRep17.J κ (hRep17.restrictApp a g S) = a.app g (hRep17.J κ S) := by
  rw [hRep17.restrict_app_of_mem a g hS]
  exact (hRep17.inv_action_spec hT hε hu a g hS).1

theorem restrict_app_mem (g : Γ) {κ : Type} [Fintype κ] {S : hRep17.T'.Sub κ} (hS : S ∈ hRep17.T'.C κ) :
    hRep17.restrictApp a g S ∈ hRep17.T'.C κ := by
  rw [hRep17.restrict_app_of_mem a g hS]
  exact (hRep17.inv_action_spec hT hε hu a g hS).2

theorem restrict_app_sup (g : Γ) {κ : Type} [Fintype κ] {S S' : hRep17.T'.Sub κ} (hS : S ∈ hRep17.T'.C κ)
    (hS' : S' ∈ hRep17.T'.C κ) : hRep17.restrictApp a g (S ⊔ S') = hRep17.restrictApp a g S ⊔ hRep17.restrictApp a g S' := by
  apply (hRep17.J κ).injective
  rw [hRep17.J_restrict_app hT hε hu a g (Sublattice.sup_mem hS hS'), hRep17.J_sup, hRep17.J_sup,
    hRep17.J_restrict_app hT hε hu a g hS, hRep17.J_restrict_app hT hε hu a g hS']
  exact a.sup g _ ((hRep17.mem_iff7 S).1 hS).1 _ ((hRep17.mem_iff7 S').1 hS').1

theorem restrict_app_map (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : hRep17.T'.Sub ι}
    (hS : S ∈ hRep17.T'.C ι) : hRep17.restrictApp a g (S.map t) = (hRep17.restrictApp a g S).map t := by
  apply (hRep17.J κ).injective
  rw [hRep17.J_restrict_app hT hε hu a g (hRep17.T'.mapMem t S hS), hRep17.actOn2, hRep17.actOn2, hRep17.J_restrict_app hT hε hu a g hS]
  simp only [regMap]
  exact a.map g _ _ ((hRep17.mem_iff7 S).1 hS).1

theorem restrict_app_inf_comap (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : hRep17.T'.Sub ι}
    (hS : S ∈ hRep17.T'.C ι) {B : hRep17.T'.Sub κ} (hB : B ∈ hRep17.T'.C κ) :
    hRep17.restrictApp a g (S ⊓ B.comap2 t) = hRep17.restrictApp a g S ⊓ (hRep17.restrictApp a g B).comap2 t := by
  apply (hRep17.J ι).injective
  rw [hRep17.J_restrict_app hT hε hu a g (hRep17.T'.inf_comap t S hS B hB), hRep17.J_inf, hRep17.J_inf, hRep17.mapAct, hRep17.mapAct,
    hRep17.J_restrict_app hT hε hu a g hS, hRep17.J_restrict_app hT hε hu a g hB]
  simp only [regComap]
  exact a.inf_comap g _ _ ((hRep17.mem_iff7 S).1 hS).1 _ ((hRep17.mem_iff7 B).1 hB).1

theorem restrict_app_shift (g : Γ) (r : ℝ) {κ : Type} [Fintype κ] {S : hRep17.T'.Sub κ} (hS : S ∈ hRep17.T'.C κ) :
    hRep17.restrictApp a g (hRep17.T'.scale2 r S) = hRep17.T'.scale2 r (hRep17.restrictApp a g S) := by
  apply (hRep17.J κ).injective
  rw [hRep17.J_restrict_app hT hε hu a g (hRep17.T'.tensorPow_mem r S hS), hRep17.map_pow3 r S hS,
    hRep17.map_pow3 r _ (hRep17.restrict_app_mem hT hε hu a g hS), hRep17.J_restrict_app hT hε hu a g hS]
  exact a.scale2 g r _ ((hRep17.mem_iff7 S).1 hS).1

theorem rel_restrict_app (g : Γ) {κ : Type} [Fintype κ] {S S' : hRep17.T'.Sub κ} (hS : S ∈ hRep17.T'.C κ)
    (hS' : S' ∈ hRep17.T'.C κ) : hRep17.T'.rel (hRep17.restrictApp a g S) (hRep17.restrictApp a g S') = hRep17.T'.rel S S' := by
  have key : (f : ℝ≥0∞) * hRep17.T'.rel (hRep17.restrictApp a g S) (hRep17.restrictApp a g S') = (f : ℝ≥0∞) * hRep17.T'.rel S S' := by
    rw [← hRep17.mapInter, ← hRep17.mapInter, hRep17.J_restrict_app hT hε hu a g hS, hRep17.J_restrict_app hT hε hu a g hS']
    exact a.rel g _ ((hRep17.mem_iff7 S).1 hS).1 _ ((hRep17.mem_iff7 S').1 hS').1
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hsub : ∀ A B : hRep17.T'.Sub κ, A = B := fun A B => by
      apply (hRep17.J κ).injective
      apply le_antisymm
      · exact T.strict (by rw [hRep17.mapInter]; simp)
      · exact T.strict (by rw [hRep17.mapInter]; simp)
    rw [hsub (hRep17.restrictApp a g S) S, hsub (hRep17.restrictApp a g S') S']
  · have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    have htop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
    have := congrArg (fun z => (f : ℝ≥0∞)⁻¹ * z) key
    simpa [← mul_assoc, ENNReal.inv_mul_cancel h0 htop] using this

def act2 : hRep17.T'.GroupAction2 Γ where
  app g := hRep17.restrictApp a g
  mem := by
    intro g ι _ S hS
    exact hRep17.restrict_app_mem hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (hRep17.J ι).injective
    rw [hRep17.J_restrict_app hT hε hu a 1 hS]
    exact a.one _ ((hRep17.mem_iff7 S).1 hS).1
  mul := by
    intro g h ι _ S hS
    apply (hRep17.J ι).injective
    rw [hRep17.J_restrict_app hT hε hu a (g * h) hS, hRep17.J_restrict_app hT hε hu a g (hRep17.restrict_app_mem hT hε hu a h hS),
      hRep17.J_restrict_app hT hε hu a h hS]
    exact a.mul g h _ ((hRep17.mem_iff7 S).1 hS).1
  rel := by
    intro g ι _ S hS S' hS'
    exact hRep17.rel_restrict_app hT hε hu a g hS hS'
  o := by
    intro g ι _
    by_cases h : hRep17.T'.o.pow ι ∈ hRep17.T'.C ι
    · apply (hRep17.J ι).injective
      rw [hRep17.J_restrict_app hT hε hu a g h, hRep17.embed_eq]
      classical
      exact groupAction_idempotentFamily_eq T ω hT hε hu a g
    · exact hRep17.restrict_app_of_not_mem a g h
  sup := by
    intro g ι _ S hS S' hS'
    exact hRep17.restrict_app_sup hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact hRep17.restrict_app_map hT hε hu a g t hS
  inf_comap := by
    intro g ι κ _ _ t S hS B hB
    exact hRep17.restrict_app_inf_comap hT hε hu a g t hS hB
  blockSum := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ hRep17.T'.C (ι ⊕ κ) :=
      hRep17.T'.mapMem _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ hRep17.T'.C (ι ⊕ κ) :=
      hRep17.T'.mapMem _ B hB
    rw [SubmoduleTheory.blockSum_eq_sup_map, SubmoduleTheory.blockSum_eq_sup_map, hRep17.restrict_app_sup hT hε hu a g h1 h2, hRep17.restrict_app_map hT hε hu a g _ hS,
      hRep17.restrict_app_map hT hε hu a g _ hB]
  scale2 := by
    intro g r ι _ S hS
    exact hRep17.restrict_app_shift hT hε hu a g r hS

end FactorEmbedding

theorem exists_restricted_group_action {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.isPadicScaling P)
    {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : IsIdempotentFamily2 T ω ε u) {f : ℕ} (hRep17 : FactorEmbedding T ω u f) {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) :
    ∃ a' : hRep17.T'.GroupAction2 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ hRep17.T'.C κ, hRep17.J κ (a'.app g S) = a.app g (hRep17.J κ S) :=
  ⟨hRep17.act2 hT hε hu a, fun g _ _ _ hS => hRep17.J_restrict_app hT hε hu a g hS⟩

end ZeroEstimates.Field
