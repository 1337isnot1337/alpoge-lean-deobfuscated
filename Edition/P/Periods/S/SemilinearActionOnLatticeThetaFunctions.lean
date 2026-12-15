/- Reading edition
Constructs a semilinear action on lattice theta functions admitting conjugates and
combines torsion bounds with splitting assumptions to produce a bounded invariant
homogeneous system.
-/

import P.Periods.G.GaloisTransportOfLatticeThetaValues
import P.Periods.O.OrbitSeparatorsAndInvariantSums
import P.Periods.B.BoundedHeightAlgebraicComplexNumbers

namespace PeriodLatticeRealization

open Transcendence.K

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : ThetaCoverData g k C Γ}
  {F F' F'' G G' : V (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

namespace ThetaCoverData

private theorem IsThetaForm2.add (h : X.IsThetaForm2 F) (h' : X.IsThetaForm2 G) : X.IsThetaForm2 (F + G) :=
  ⟨h.1.add h'.1, fun l hl => funext fun a => by
    have e := congrFun (h.2 l hl) a
    have e' := congrFun (h'.2 l hl) a
    simp only [Transcendence.K.translateWitt, Pi.add_apply] at e e' ⊢
    rw [mul_add, e, e']⟩

private theorem IntertwinesGalois.add (h : X.IntertwinesGalois σ F F') (h' : X.IntertwinesGalois σ G G') :
    X.IntertwinesGalois σ (F + G) (F' + G') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.add_apply, Pi.add_apply, map_add, h n a a' h₀ h₁ h₂, h' n a a' h₀ h₁ h₂]

private theorem IntertwinesGalois.smul (h : X.IntertwinesGalois σ F F') (c : ℂ) :
    X.IntertwinesGalois σ (c • F) (σ.1 c • F') := fun n a a' h₀ h₁ h₂ => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h n a a' h₀ h₁ h₂]

private theorem IntertwinesGalois.symm (h : X.IntertwinesGalois σ F F') : X.IntertwinesGalois σ⁻¹ F' F :=
  fun n a' a h₀ h₁ h₂ => by
    have e₁ : X.map (n ^ 2 • a) = 0 := by rw [map_nsmul, ← h₂, ← map_nsmul, ← map_nsmul, h₁, map_zero]
    have e₂ : X.action σ (X.map a) = X.map a' := by
      rw [← h₂, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [← h n a a' h₀ e₁ e₂]
    exact σ.1.symm_apply_apply _

private theorem IsThetaForm2.ext (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.IsThetaForm2 F) (h' : X.IsThetaForm2 G)
    (e : ∀ x, X.map (M • x) = 0 → F x = G x) : F = G := by
  have z := section_eq_zero_of_torsion_vanishing (h.add (h'.smul (-1))).isSection2 M₀ (by rwa [mul_one]) fun x hx => by
    simp [e x hx]
  rwa [neg_one_smul, add_neg_eq_zero] at z

private theorem IntertwinesGalois.galois_unique (h : X.IntertwinesGalois σ F F') (h' : X.IntertwinesGalois σ F F'')
    (t : X.IsThetaForm2 F') (t' : X.IsThetaForm2 F'') : F' = F'' := by
  have M₀ : 16 * k * k ≠ 0 := by simp [X.ne_zero]
  refine t.ext M₀ dvd_rfl t' fun x hx => ?_
  obtain ⟨y, -, e⟩ := exists_preimage_galois_value σ M₀ hx
  rw [e _ _ h, e _ _ h']

variable (X) in
def galoisStableThetas : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | X.IsThetaForm2 F ∧ ∀ σ : Γ, ∃ F', X.IsThetaForm2 F' ∧ X.IntertwinesGalois σ F F'}
  add_mem' := fun ⟨t, h⟩ ⟨t', h'⟩ => ⟨t.add t', fun σ =>
    let ⟨_, u, v⟩ := h σ
    let ⟨_, u', v'⟩ := h' σ
    ⟨_, u.add u', v.add v'⟩⟩
  zero_mem' := by
    have t : X.IsThetaForm2 0 := ⟨by simpa using X.siegelProof.holomorphic.smul 0, fun l _ => funext fun a => by simp [translateWitt]⟩
    exact ⟨t, fun σ => ⟨0, t, fun _ _ _ _ _ _ => by simp⟩⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨t.smul c, fun σ =>
    let ⟨_, u, v⟩ := h σ
    ⟨_, u.smul _, v.smul c⟩⟩

theorem exists_galois_image (σ : Γ) (w : X.galoisStableThetas) :
    ∃ w' : X.galoisStableThetas, X.IntertwinesGalois σ w.1 w'.1 := by
  obtain ⟨F, t, h⟩ := w.2.2 σ
  refine ⟨⟨F, t, fun τ => ?_⟩, h⟩
  obtain ⟨G, u, v⟩ := w.2.2 (τ * σ)
  exact ⟨G, u, by simpa using h.symm.trans v⟩

theorem exists_galois_action : ∃ a : Γ → X.galoisStableThetas →+ X.galoisStableThetas, (∀ σ w, X.IntertwinesGalois σ w.1 (a σ w).1) ∧
    (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) ∧ ∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w := by
  choose a ha using exists_galois_image (X := X)
  have u : ∀ σ (w w' : X.galoisStableThetas), X.IntertwinesGalois σ w.1 w'.1 → a σ w = w' := fun σ w w' h =>
    Subtype.ext ((ha σ w).galois_unique h (a σ w).2.1 w'.2.1)
  exact ⟨fun σ => AddMonoidHom.mk' (a σ) fun w w' => u _ _ _ ((ha σ w).add (ha σ w')), ha,
    fun σ τ w => u _ _ _ ((ha τ w).trans (ha σ _)), fun σ c w => u _ _ _ ((ha σ w).smul c)⟩

private theorem AlgebraicBounded.map_galois (M₀ : M ≠ 0) (h : X.AlgebraicBounded M B F) (e : X.IntertwinesGalois σ F F') :
    X.AlgebraicBounded M B F' where
  hTorsionAlg n x n₀ hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_galois_value σ n₀ hx
    rw [e' _ _ e]
    exact (h.hTorsionAlg n y n₀ hy).algHom σ.1.toRingHom.toRatAlgHom
  low x hx := by
    obtain ⟨y, hy, e'⟩ := exists_preimage_galois_value σ M₀ hx
    rw [e' _ _ e]
    exact (h.low y hy).map _

end ThetaCoverData

theorem ThetaCoverData.exists_bounded_invariant_system (M₀ : M ≠ 0) (hM : 16 * k * k ∣ M) (h : X.IsAdmissible15 M B ω) {c : ℂ} (c₀ : c ≠ 0)
    (low : ∀ b, X.AlgebraicBounded M B (c • X.val_translate b))
    (fixed : ∀ b (σ : Γ), σ.1 ω = ω → ∀ x, X.map (M • x) = 0 → σ.1 (c * X.val_translate b x) = c * X.val_translate b x) :
    ∃ m ≤ (16 * k) ^ (2 * g) * B, ∃ ψ : Fin m → V (Fin g) → ℂ, X.IsAdapted5 ψ ∧
      ∀ i, X.AlgebraicBounded M (nestedBound3 B B) (ψ i) := by
  obtain ⟨r, hr, s, hs⟩ := exists_invariant_orbit_sums_spanning h.orbit
  obtain ⟨a, ha, mul, lin⟩ := exists_galois_action (X := X)
  let w : LayeredIndex (Fin g) (16 * k) → X.galoisStableThetas := fun b =>
    c • ⟨X.val_translate b, is_lattice_theta_translate_value b, fun σ => exists_galois_theta_translate σ b⟩
  have hw : ∀ b (σ : Γ), σ.1 ω = ω → a σ (w b) = w b := fun b σ e =>
    Subtype.ext ((a σ (w b)).2.1.ext M₀ hM (w b).2.1 fun x hx =>
      ((ha σ (w b)).eval_eq_of_fixed_torsion M₀ (h.fixed σ e) hx).trans (fixed b σ e x hx))
  let φ : LayeredIndex (Fin g) (16 * k) × Fin r → X.galoisStableThetas := fun p =>
    ∑ j, (s j).1 ω ^ (p.2 : ℕ) • a (s j) (w p.1)
  let e := (Fintype.equivFin (LayeredIndex (Fin g) (16 * k) × Fin r)).symm
  have lw : ∀ b j, X.AlgebraicBounded M B (a (s j) (w b)).1 := fun b j => (low b).map_galois M₀ (ha (s j) (w b))
  have val : ∀ p x, (φ p).1 x = ∑ j, (s j).1 ω ^ (p.2 : ℕ) * (a (s j) (w p.1)).1 x := fun p x => by
    simp [φ]
  refine ⟨_, ?_, fun i => (φ (e i)).1, ⟨fun i => (φ (e i)).2.1, fun σ i => ?_, fun b => ?_⟩,
    fun i => ⟨fun n x n₀ hx => ?_, fun x hx => ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_add, ← two_mul]
    exact Nat.mul_le_mul_left _ hr
  · have k₁ := ha σ (φ (e i))
    rwa [show a σ (φ (e i)) = φ (e i) from (hs _ a mul lin _ (hw _)).1 _ σ] at k₁
  · have k₁ := Submodule.mem_map_of_mem (f := X.galoisStableThetas.subtype) (hs _ a mul lin _ (hw b)).2
    rw [Submodule.map_span] at k₁
    have k₂ : X.val_translate b = c⁻¹ • X.galoisStableThetas.subtype (w b) := (inv_smul_smul₀ c₀ _).symm
    rw [k₂]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ k₁)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨e.symm (b, i), by simp only [Equiv.apply_symm_apply]; rfl⟩
  · beta_reduce
    rw [val]
    exact Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((h.low.map _).isAlgebraic2.pow _).mul ((lw _ j).hTorsionAlg n x n₀ hx)
  · beta_reduce
    rw [val]
    exact LowHeight.trace hr ((e i).2.2.le.trans hr) (fun j => h.low.map _) fun j => (lw _ j).low x hx

end PeriodLatticeRealization
