/- Reading edition
For a dense model and bounded window data, adding the tail ray to the tower cone gives a flat
cone of centered Gaussian points at admissible scales. Each split-cone point eventually belongs.
-/

module
public import P.CoordinateModels.C.CofiniteExtensionOfGradingRep
public import P.CoordinateModels.W.WeightedGeneratorCombinationLaws
public import P.Auxiliary.F.FlatSubconeRayExtension

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates

theorem Cone.isBoxCone {L : Type} [CompleteValuedLattice L] (gen : Set (Filtration2 L)) : IsBoxCone {y | Cone gen y} :=
  ⟨.zero, fun c _ hy => .smul c hy, fun _ hy _ hy' => .box hy hy'⟩

theorem Cone.mem_of_isBoxCone {L : Type} [CompleteValuedLattice L] {gen 𝒦 : Set (Filtration2 L)} (h : IsBoxCone 𝒦) (sub : gen ⊆ 𝒦) {y : Filtration2 L}
    (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : WindowWeightScheme D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {g : LinearGroup p m} {d : ℕ}

def AdmissibleScale (g : LinearGroup p m) (d : ℕ) : Prop := tailCoordinateSpan g d = tailCoordinateSpan 1 d ∧ (diagonal2 g fun _ : Fin d => m + 1) = low p m d

theorem eventually_admissible_scale (g : LinearGroup p m) : ∀ᶠ d in atTop, AdmissibleScale g d := (eventually_act_low g).mono fun _ h => h.2

theorem AdmissibleScale.line_point_le_low (hScale : AdmissibleScale g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) : cyclicSubmodule (PrimeCoordinates.basisImage g l) j ≤ low p m d :=
  hScale.2 ▸ (linePoint_mono _ hj).trans (le_iSup (fun l : Fin d => cyclicSubmodule (PrimeCoordinates.basisImage g l) (m + 1)) l)

omit [Fact p.Prime] in
theorem AdmissibleScale.basis_vector_mem_tail (hScale : AdmissibleScale g d) {l : ℕ} (hl : d ≤ l) : basisVector l ∈ tailCoordinateSpan g d :=
  hScale.1 ▸ Submodule.subset_span ⟨l, hl, rfl⟩

namespace WindowWeightScheme

def towerCone (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧ y = S.G γ (m + 1) j (coordForm ι (PrimeCoordinates.basisImage g l))} x}

def towerTailCone (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.towerCone γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.tailPart γ lam ι m d}

variable [W.IsDense] (ok : withinBounds p γ lam)
include ok

theorem diagonal_mem_tower_cone {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) : S.finiteBlockFiltration γ ι (diagonal2 g j) ∈ S.towerCone γ ι g d := by
  rw [S.finiteBlockFiltration_diagonal ok.pf hj]
  exact (Cone.isBoxCone _).coneSum fun l _ => .gen ⟨l, j l, hj l, rfl⟩

theorem tower_cone_flat : FlatSubcone (S.towerCone γ ι g d) := by
  obtain ⟨ℒ, flat, mem, -⟩ := S.exists_common_flat_orthogonal_cone (coord_forms_nondegenerate (ι := ι) g d)
  refine flat.of_subset2 (Cone.isBoxCone _) fun x hx => Cone.mem_of_isBoxCone flat.toIsBoxCone ?_ hx
  rintro _ ⟨l, j, hj, rfl⟩
  exact mem l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩))

theorem gaussian_of_mem_tower_cone {z : W.M.F} (hz : z ∈ S.towerCone γ ι g d) : IsCenteredGaussian z := by
  obtain ⟨a, rfl⟩ := S.exists_comb_of_mem_generator_cone ok.pf (coord_forms_nondegenerate (ι := ι) g d) hz
  exact S.comb_matchedGenerated ok.pf (coord_forms_nondegenerate g d) a

theorem tower_cone_cancels_on_steps (hScale : AdmissibleScale g d) {z : W.M.F} (hz : z ∈ S.towerCone γ ι g d) :
    Filtration2.CancelsOnSteps (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) z := by
  have o := (S.tail_props (ι := ι) ok m d).1
  refine Cone.mem_of_isBoxCone (𝒦 := {z | Filtration2.CancelsOnSteps (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) z})
    ⟨o.cancelsOnSteps_iff_innerCancels.2 (compatible_zero _ _), fun c _ hx => o.compatible_smul hx c, fun _ hx _ hy => o.compatible_box hx hy⟩ ?_ hz
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.finiteBlockFiltration_linePoint ok.pf (basis_isPrimitive g l) hj]
  exact S.cancels_of_le_low ok (hScale.line_point_le_low l hj)

theorem forms_flat (hScale : AdmissibleScale g d) : FlatSubcone (S.towerTailCone γ lam ι g d) :=
  have o := (S.tail_props (ι := ι) ok m d).1.symm
  (S.tower_cone_flat ok).shift o fun _ hz => o.cancelsOnSteps_iff_innerCancels.1 (S.tower_cone_cancels_on_steps ok hScale hz).symm

theorem gaussian_of_mem_forms (hScale : AdmissibleScale g d) {y : W.M.F} (hy : y ∈ S.towerTailCone γ lam ι g d) : IsCenteredGaussian y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.finiteBlockFiltration γ ι (low p m d) ∈ S.towerCone γ ι g d := hScale.2 ▸ S.diagonal_mem_tower_cone ok fun _ => le_rfl
  exact isCenteredGaussian_of_cancel (S.tail_props ok m d).1 (S.tower_cone_cancels_on_steps ok hScale hz)
    (fun a c => S.gaussian_of_mem_tower_cone (ι := ι) (g := g) (d := d) ok (.box (.smul a hz) (.smul c top))) b

theorem eventually_mem_forms_of_split {N : Condition p m} (h : Split2 g N) : ∀ᶠ d in atTop, S.extendedRep γ lam ι N ∈ S.towerTailCone γ lam ι g d := by
  obtain ⟨d₀, j, hj, e⟩ := h
  filter_upwards [eventually_admissible_scale g, eventually_ge_atTop d₀] with d hScale hd
  have bound : ∀ c ≤ m + 1, ∀ l : Fin d, (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := fun c hc l => by
    split_ifs
    exacts [hj _, hc]
  rcases e with rfl | rfl
  · refine ⟨_, S.diagonal_mem_tower_cone ok (bound 0 (Nat.zero_le _)), 0, ?_⟩
    rw [S.extendedRep_of_fg (diagonal_fg g j), ← diagonal_pad_zero hd, MetricCone.zero_smul2, box_zero]
  · refine ⟨_, S.diagonal_mem_tower_cone ok (bound _ le_rfl), 1, ?_⟩
    rw [diagonal_tail_pad hd, S.extendedRep_eq ok fun l hl => Submodule.mem_sup_right (hScale.basis_vector_mem_tail hl), ← hScale.2,
      diagonal_tail_inf (bound _ le_rfl), one_smul]

theorem eventually_mem_forms_of_split_cone {y : W.M.F} (h : Cone (S.extendedRep γ lam ι '' {N | Split2 g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.towerTailCone γ lam ι g d := by
  have flat := (eventually_admissible_scale g).mono fun d hScale => S.forms_flat (ι := ι) ok hScale
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_mem_forms_of_split ok hN
  | zero => exact flat.mono fun _ h => h.zero
  | box _ _ ih ih' => filter_upwards [flat, ih, ih'] with d h hy hy' using h.box _ hy _ hy'
  | smul c _ ih => filter_upwards [flat, ih] with d h hy using h.smul c _ hy

end WindowWeightScheme
end AuxiliaryTheory.CoordinateModels
