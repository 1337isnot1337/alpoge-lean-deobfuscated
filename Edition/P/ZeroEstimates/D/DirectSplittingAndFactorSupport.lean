/- Reading edition
Defines a pure ring-invariant direct splitting of a closed tower into complementary
factors and proves closure, shift disjointness, complement invariance of relative volume,
and stability of factor support under joins, shifts, and matrix maps.
-/

module
public import P.ZeroEstimates.S.ScalarTransferLatticeProperties

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure DirectSplitting (T : Closed2) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.isIntegralSaturated (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.isIntegralSaturated (u' κ)
  bounded_images_form_sublattice : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], IsScalarInvariant T ω (u κ)
  uniformSpec : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], IsScalarInvariant T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), regMap T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.growthRate (u κ) = f * Fintype.card κ

namespace DirectSplitting
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (B : DirectSplitting T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def Support2 (S : T.Sub (κ × D)) : Prop := Tendsto (fun φ : ℝ => T.rel S (T.scale2 (-φ) (B.u κ))) atTop (𝓝 0)

theorem u_mem_class : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem u_prime_mem_C : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem shift_u_inf_shift_u_prime (a b : ℝ) : T.scale2 a (B.u κ) ⊓ T.scale2 b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.scale2 a (B.u κ) ⊓ T.scale2 b (B.u' κ) ≤ T.scale2 (min a b) (B.u κ) ⊓ T.scale2 (min a b) (B.u' κ) :=
        inf_le_inf (Closed2.shift_antitone (min_le_left a b) B.u_mem_class) (Closed2.shift_antitone (min_le_right a b) B.u_prime_mem_C)
    _ = ⊥ := by rw [← Closed2.shift_inf _ B.u_mem_class B.u_prime_mem_C, B.inf, Closed2.shift_bot]

theorem Support2.mono {S S' : T.Sub (κ × D)} (h : B.Support2 S) (le : S' ≤ S) : B.Support2 S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => rel_mono_left2 le _)

theorem Support2.sup2 {S S' : T.Sub (κ × D)} (h : B.Support2 S) (h' : B.Support2 S') : B.Support2 (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    (fun _ => rel_sup_left_le3 _ _ _)

theorem supported_on_u : B.Support2 (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.rel_eq_zero_of_le ?_).symm
  calc B.u κ = T.scale2 0 (B.u κ) := (Closed2.shift_zero B.u_mem_class).symm
    _ ≤ T.scale2 (-φ) (B.u κ) := Closed2.shift_antitone (by linarith) B.u_mem_class

theorem supported_on_bot : B.Support2 (⊥ : T.Sub (κ × D)) := Support2.mono B (supported_on_u B) bot_le

theorem Support2.scale2 {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.Support2 S) (r : ℝ) : B.Support2 (T.scale2 r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.scale2 (-(φ + r)) (B.u κ)) = T.rel (T.scale2 r S) (T.scale2 (-φ) (B.u κ))
  rw [← Closed2.rel_tensor_self r hS (T.tensorPow_mem _ _ B.u_mem_class), ← Closed2.shift_add5 r _ B.u_mem_class, show r + -(φ + r) = -φ by ring]

theorem inf_shift_u_prime_eq_bot {S : T.Sub (κ × D)} (h : B.Support2 S) (ψ : ℝ) : S ⊓ T.scale2 ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.scale2 ψ (B.u' κ)
  have key : ∀ φ : ℝ, T.rel Z ⊥ ≤ T.rel S (T.scale2 (-φ) (B.u κ)) := fun φ => by
    have hInfTensorEqBot : Z ⊓ T.scale2 (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.scale2 (-φ) (B.u κ) ≤ T.scale2 (-φ) (B.u κ) ⊓ T.scale2 ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.shift_u_inf_shift_u_prime _ _
    calc T.rel Z ⊥ = T.rel Z (T.scale2 (-φ) (B.u κ)) := by rw [← hInfTensorEqBot, T.rel_refl]
      _ ≤ _ := rel_mono_left2 inf_le_left _
  have h0 : T.rel Z ⊥ ≤ 0 := ge_of_tendsto' h key
  exact le_antisymm (T.strict (le_antisymm h0 bot_le)) bot_le

theorem rel_sup_shift_u_prime {S S' : T.Sub (κ × D)} (h : B.Support2 S) (h' : B.Support2 S') (ψ : ℝ) :
    T.rel (S ⊔ T.scale2 ψ (B.u' κ)) (S' ⊔ T.scale2 ψ (B.u' κ)) = T.rel S S' := by
  set V := T.scale2 ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := sub_sup_inf_assoc_of_le V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      rw [e]
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := inf_shift_u_prime_eq_bot B (Support2.sup2 B h h') ψ
      rw [this, sup_bot_eq]
    exact le_inf inf_le_left (le_sup_left.trans h1.le)
  rw [rel_sup_eq_of_le S (le_sup_right : V ≤ S' ⊔ V), ← T.rel_refl S (S' ⊔ V), hW, T.rel_refl]

theorem Support2.map25 {S : T.Sub (κ × D)} (h : B.Support2 S) (t : Matrix κ' κ O) : B.Support2 (regMap T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
  have hle : regMap T ω t (T.scale2 (-φ) (B.u κ)) ≤ T.scale2 (-φ) (B.u κ') := by
    unfold regMap
    rw [← Closed2.shift_map _ _ B.u_mem_class]
    exact (Closed2.shift_le_shift_iff _ (T.mapMem _ _ B.u_mem_class) B.u_mem_class).2 (B.op t)
  calc T.rel (regMap T ω t S) (T.scale2 (-φ) (B.u κ')) ≤ T.rel (regMap T ω t S) (regMap T ω t (T.scale2 (-φ) (B.u κ))) :=
        rel_anti_right2 _ hle
    _ ≤ T.rel S (T.scale2 (-φ) (B.u κ)) := MeasuredSystem.rel_map_le _ _ _ _

theorem app_tensorPow_base (r : ℝ) : T.scale2 r (T.o.pow (κ × D)) = T.scale2 r (B.u κ) ⊔ T.scale2 r (B.u' κ) := by
  rw [← Closed2.shift_sup _ B.u_mem_class B.u_prime_mem_C, B.sup]

end DirectSplitting

theorem ring_invariant_shift {T : Closed2} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : IsScalarInvariant T ω S) (r : ℝ) : IsScalarInvariant T ω (T.scale2 r S) := fun a => by
  unfold regSmul regMap at *
  rw [← Closed2.shift_map _ _ hS]
  exact (Closed2.shift_le_shift_iff _ (T.mapMem _ _ hS) hS).2 (h a)

end ZeroEstimates.Field
