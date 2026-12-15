import RationalAbc.LocalEstimate.JetDenominator
import RationalAbc.LocalEstimate.GapFibre

/-!
# Coordinate covariance passes to the limit

Over an infinite perfect field of characteristic p, apply each inverse
Frobenius iterate to the matrix γ as well as the points. At each
precision the finite jet after the coordinate change equals the
original one, even if the query is a node. Uniqueness gives equality
at the limit.

We prove the law in P.M12300 lines 102–107 assuming the limit formula
at lines 30–32. Here ⊥ adds no background subspace to constraints or
outputs. The node map is id in jets of inverse Frobenius images.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology Matrix RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] [DecidableEq K] [DecidableEq (OnePoint K)]
  {M : ValuedSpace.{0} K}

namespace JetSteps

private theorem reindex_output (γ : GL (Fin 2) K) (σ : OnePoint K → OnePoint K)
    (N : Finset (OnePoint K)) (R : ℕ) (z : OnePoint K → ℝ → M.Sub Unit)
    (s : OnePoint K) (a : ℝ) :
    output (N.image (γ • ·)) σ R ⊥ (fun v => z (γ⁻¹ • v)) (γ • s) a =
      output N (fun v => σ (γ • v)) R ⊥ z s a := by
  have inj : Set.InjOn (γ • ·) (N : Set (OnePoint K)) :=
    (MulAction.toPerm γ : Equiv.Perm (OnePoint K)).injective.injOn
  have den : denominator (N.image (γ • ·)) σ R = denominator N (fun v => σ (γ • v)) R :=
    Finset.prod_image inj
  have nodes (e : ℕ) : constraints (N.image (γ • ·)) σ R ⊥ (fun v => z (γ⁻¹ • v)) e =
      constraints N (fun v => σ (γ • v)) R ⊥ z e := by
    unfold constraints
    refine le_antisymm (le_iInf fun v => ?_) (le_iInf fun v => ?_)
    · refine iInf_le_of_le (⟨γ • v.val, Finset.mem_image_of_mem _ v.property⟩ :
        ↥(N.image (γ • ·))) ?_
      simp only [inv_smul_smul, le_refl]
    obtain ⟨v, hv⟩ := v
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    refine iInf_le_of_le (⟨x, hx⟩ : ↥N) ?_
    simp only [inv_smul_smul, le_refl]
  have card : (N.image (γ • ·)).card = N.card := Finset.card_image_of_injOn inj
  simp only [output, coefficients, span, nodes, den]
  rw [card]

variable [Infinite K]

private theorem output_move_le (γ : GL (Fin 2) K) (φ : K →+* K)
    (N : Finset (OnePoint K)) (R : ℕ) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (s : OnePoint K) (a : ℝ) :
    output (N.image (γ • ·)) (OnePoint.map φ) R ⊥ (fun v => (z (γ⁻¹ • v)).step) (γ • s) a ≤
      output N (OnePoint.map φ) R ⊥ (fun v => (z v).step) s a := by
  rw [reindex_output γ _ _ _ (fun v => (z v).step)]
  exact (moves_map γ φ).pull_output N R z s a

theorem output_move (γ : GL (Fin 2) K) (φ : K →+* K)
    (N : Finset (OnePoint K)) (R : ℕ) (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (s : OnePoint K) (a : ℝ) :
    output (N.image (γ • ·)) (OnePoint.map φ) R ⊥ (fun v => (z (γ⁻¹ • v)).step) (γ • s) a =
      output N (OnePoint.map φ) R ⊥ (fun v => (z v).step) s a := by
  apply le_antisymm (output_move_le γ φ N R z s a)
  have back : (N.image (γ • ·)).image (γ⁻¹ • ·) = N := by
    rw [Finset.image_image]
    have comp : ((fun x : OnePoint K => γ⁻¹ • x) ∘ (fun x => γ • x)) = id :=
      funext fun x => inv_smul_smul γ x
    rw [comp, Finset.image_id]
  simpa only [back, inv_inv, inv_smul_smul] using
    output_move_le γ⁻¹ φ (N.image (γ • ·)) R (fun v => z (γ⁻¹ • v)) (γ • s) a

end JetSteps

variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

private theorem inverse_as_map (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] (f : ℕ) :
    ∃ φ : K →+* K, inverseFrobenius K p f = OnePoint.map φ := by
  suffices h : ∃ φ : K →+* K, ((frobeniusEquiv K p).symm : K → K)^[f] = φ by
    obtain ⟨φ, eq⟩ := h
    exact ⟨φ, by rw [inverseFrobenius, eq]⟩
  induction f with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ f ih =>
    obtain ⟨φ, h⟩ := ih
    refine ⟨φ.comp (frobeniusEquiv K p).symm.toRingHom, ?_⟩
    rw [Function.iterate_succ, h]
    rfl

-- Project 11 · P.M12300 · lines 102–107, assuming HasJetLimits
theorem HasJetLimits.projectiveCovariance [Infinite K] {Y : Type} [MetricSpace Y] [MetricCone Y]
    {J : ProjectiveInterpolation K (LatticeFiltration (M.Sub Unit)) Y}
    (limits : J.HasJetLimits (M := M) ⊥ id p (inverseFrobenius K p)) :
    J.ProjectiveCovariance := by
  intro N z s γ
  obtain ⟨x, hx, xstep⟩ := limits (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s)
  obtain ⟨y, hy, ystep⟩ := limits N z s
  have same : x = y := by
    funext f
    obtain ⟨φ, eq⟩ := inverse_as_map K p f
    apply LatticeFiltration.ext
    funext a
    have h := xstep f a
    have k := ystep f a
    simp only [id_eq, eq] at h k
    rw [h, k]
    exact JetSteps.output_move γ φ N _ (fun v => integerInput p f (z v)) s _
  rw [same] at hx
  exact tendsto_nhds_unique hx hy

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
