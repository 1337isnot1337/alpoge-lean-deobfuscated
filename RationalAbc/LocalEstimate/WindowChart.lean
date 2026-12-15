import RationalAbc.LocalEstimate.JetCovariance

/-!
# A finite chart with the origin free

Over an infinite field choose distinct finite points a and c outside
the nodes. Sending t to (t − a)/(t − c) makes every node finite and
nonzero. The moved constraint space injects into the original one.
In integral_chart in ChartEnergy the query is chosen to move to zero.
JetSteps.output_move identifies the output in this chart and
J.eval_norm allows this choice of query for the norm estimate.

These auxiliary lemmas combine P.M86677 lines 55–69 and the projective
change of coordinates used at P.M12300 lines 102–107. They allow the
reading edition to take the dimension count of P.M07097 lines 46–50
in one affine chart.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Matrix RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open JetSteps

variable {K : Type} [Field K] [DecidableEq K] [DecidableEq (OnePoint K)]
  {M : ValuedSpace.{0} K}

theorem chart_avoiding_zero [Infinite K] {k : ℕ} {N : Finset (OnePoint K)} (size : N.card = k) :
    ∃ (γ : GL (Fin 2) K) (b : Fin k → K), Function.Injective b ∧
      (∀ v, v ∈ N.image (γ • ·) ↔ ∃ i, (b i : OnePoint K) = v) ∧ ∀ i, (0 : K) ≠ b i := by
  have finite : Set.Finite {x : K | (x : OnePoint K) ∈ N} :=
    N.finite_toSet.preimage OnePoint.coe_injective.injOn
  obtain ⟨a, ha⟩ := finite.exists_notMem
  obtain ⟨c, hc⟩ := (finite.insert a).exists_notMem
  simp only [Set.mem_insert_iff, not_or] at hc
  have det : (!![1, -a; 1, -c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [det_fin_two]
    change 1 * (-c) - (-a) * 1 ≠ 0
    rw [one_mul, mul_one]
    exact sub_ne_zero.mpr (fun h => hc.1 (neg_injective h))
  let γ := GeneralLinearGroup.mkOfDetNeZero _ det
  have moves : ∀ v ∈ N, ∃ y : K, (0 : K) ≠ y ∧ γ • v = (y : OnePoint K) := by
    intro v hv
    cases v with
    | infty => exact ⟨1, zero_ne_one, by rw [OnePoint.smul_infty_eq_ite]; simp [γ]⟩
    | coe x =>
      have xa : x - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hv))
      have xc : x - c ≠ 0 := sub_ne_zero.mpr (fun h => hc.2 (h ▸ hv))
      refine ⟨_, (div_ne_zero xa xc).symm, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [γ, ← sub_eq_add_neg, xc]
  let f : Fin k ≃ ↥N := (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card ↥N = k)).symm
  choose b nz eq using fun i => moves (f i) (f i).property
  refine ⟨γ, b, ?_, ?_, nz⟩
  · intro i j hij
    apply f.injective
    apply Subtype.ext
    exact (MulAction.toPerm γ : Equiv.Perm (OnePoint K)).injective
      ((eq i).trans ((congrArg (fun x : K => (x : OnePoint K)) hij).trans (eq j).symm))
  intro v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i, hi⟩ := f.surjective ⟨w, hw⟩
    exact ⟨i, (eq i).symm.trans (congrArg (fun x : ↥N => γ • x.val) hi)⟩
  · rintro ⟨i, rfl⟩
    exact Finset.mem_image.2 ⟨_, (f i).property, eq i⟩

theorem chart_length_le (γ : GL (Fin 2) K) (N : Finset (OnePoint K))
    (z : OnePoint K → M.UnitFiltration) (R e : ℕ) :
    subspaceLength (constraints (N.image (γ • ·)) id R ⊥ (fun v => (z (γ⁻¹ • v)).step) e) ≤
      subspaceLength (constraints N id R ⊥ (fun v => (z v).step) e) := by
  let A := constraints (N.image (γ • ·)) id R ⊥ (fun v => (z (γ⁻¹ • v)).step) e
  have reindex : A ≤ constraints N (γ • ·) R ⊥ (fun v => (z v).step) e := by
    unfold A constraints
    refine le_iInf fun v => iInf_le_of_le (⟨γ • v.val, Finset.mem_image_of_mem _ v.property⟩ :
      ↥(N.image (γ • ·))) ?_
    simp only [id_eq, inv_smul_smul, le_refl]
  have move : Moves γ.1 id (γ • ·) := ⟨γ.det_ne_zero, move_representative γ⟩
  have sub := (Sub.map_mono2 _ reindex).trans (move.pull_constraints N R z e)
  have back := length_map_le (changeMatrix γ.1⁻¹ e) (A.map (changeMatrix γ.1 e))
  rw [Sub.map_map, ← changeMatrix_mul, Matrix.mul_nonsing_inv _ γ.det_ne_zero.isUnit,
    changeMatrix_one, Sub.map_one2] at back
  exact back.trans (length_mono sub)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
