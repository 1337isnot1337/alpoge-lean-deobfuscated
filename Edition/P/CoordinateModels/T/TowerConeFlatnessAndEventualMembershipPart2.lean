/- Reading edition
Defines eventually admissible scales and tower cones from scheme generators, proves these
cones are flat and Gaussian, and shows representatives of split submodules eventually lie
in shifted tower forms.
-/

module
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocksPart2
public import P.CoordinateModels.T.TrivialPrimePowerCombinationPart2
public import P.Auxiliary.O.OrthogonalScalarShiftsOfFlatCones

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates

theorem Cone.toClosedCone {L : Type} [CompleteValuedLattice L] (gen : Set (Filtration2 L)) : IsBoxCone {y | Cone gen y} :=
  ⟨.zero, fun c _ h => .smul c h, fun _ h _ h' => .box h h'⟩

theorem Cone.mem_hom_iff_intertwines {L : Type} [CompleteValuedLattice L] {gen 𝒦 : Set (Filtration2 L)} (h : IsBoxCone 𝒦) (sub : gen ⊆ 𝒦)
    {y : Filtration2 L} (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : Scheme2 D) {γ : ℝ → ℝ≥0}
  {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {g : LinearGroup p m} {d : ℕ}

def AdmissibleScale (g : LinearGroup p m) (d : ℕ) : Prop :=
  eventually_low_gap_top g d = eventually_low_gap_top 1 d ∧ (diagonal2 g fun _ : Fin d => m + 1) = low p m d

theorem eventually_admissible_scale (g : LinearGroup p m) : ∀ᶠ d in atTop, AdmissibleScale g d :=
  (eventually_act_low g).mono fun _ h => h.2

theorem AdmissibleScale.line_point_le_low (eventually_sizeParams_of_large_radius : AdmissibleScale g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) :
    linearCombo (PrimeCoordinates.survives g l) j ≤ low p m d := by
  rw [← eventually_sizeParams_of_large_radius.2]
  exact (linePoint_mono _ hj).trans (le_iSup (fun k : Fin d => linearCombo (PrimeCoordinates.survives g k) (m + 1)) l)

omit [Fact p.Prime] in
theorem AdmissibleScale.basis_vector_mem_tail (eventually_sizeParams_of_large_radius : AdmissibleScale g d) {l : ℕ} (hl : d ≤ l) : basisVector l ∈ eventually_low_gap_top g d := by
  rw [eventually_sizeParams_of_large_radius.1]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

namespace Scheme2

def spanningFamily (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧
    y = S.G γ (m + 1) j (coordForm ι (PrimeCoordinates.survives g l))} x}

def forms2 (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : LinearGroup p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.spanningFamily γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.tailPart γ lam ι m d}

variable [W.IsDense] (ok : withinBounds p γ lam)
include ok

theorem diagonal_mem_tower_cone {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) :
    S.finiteBlockFiltration γ ι (diagonal2 g j) ∈ S.spanningFamily γ ι g d := by
  rw [S.finiteBlockFiltration_diagonal ok.pf hj, diagonalGeneratorSum]
  exact (Cone.toClosedCone _).coneSum fun l _ => Cone.gen ⟨l, j l, hj l, rfl⟩

theorem tower_cone_flat : FlatSubcone (S.spanningFamily γ ι g d) := by
  obtain ⟨ℒ, flat, sub, -⟩ :=
    S.exists_common_flat_orthogonal_cone (n := m + 1) (E := fun l : Fin d => coordForm ι (PrimeCoordinates.survives g l)) (coord_forms_nondegenerate g d)
  have le : S.spanningFamily γ ι g d ⊆ ℒ := fun x => Cone.mem_hom_iff_intertwines ⟨flat.zero, flat.smul, flat.box⟩
    (by rintro _ ⟨l, j, hj, rfl⟩; exact sub l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩)))
  exact ⟨Cone.zero, fun c _ h => Cone.smul c h, fun _ h _ h' => Cone.box h h',
    fun x hx y hy z hz => flat.add x (le hx) y (le hy) z (le hz)⟩

theorem gaussian_of_mem_tower_cone {z : W.M.F} (hz : z ∈ S.spanningFamily γ ι g d) : MatchedGenerated z := by
  obtain ⟨a, rfl⟩ :=
    S.exists_comb_of_mem_generator_cone (E := fun l : Fin d => coordForm ι (PrimeCoordinates.survives g l)) ok.pf (coord_forms_nondegenerate g d) hz
  exact S.comb_matchedGenerated ok.pf (coord_forms_nondegenerate g d) a

theorem tower_cone_cancels_on_steps (eventually_sizeParams_of_large_radius : AdmissibleScale g d) {z : W.M.F} (hz : z ∈ S.spanningFamily γ ι g d) :
    Filtration2.CancelsOnSteps (S.finiteBlockFiltration γ ι (low p m d)) (S.tailPart γ lam ι m d) z := by
  have o := (S.tail_props (ι := ι) ok m d).1
  refine o.compatible_iff_params_ok.2 (Cone.mem_hom_iff_intertwines (𝒦 := {z | MetricCone.Orthogonal2 _ _ z})
    ⟨by simp [MetricCone.Orthogonal2], fun c _ h => h.smul c, fun _ h _ h' => Orthogonal2.box o h h'⟩ ?_ hz)
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.finiteBlockFiltration_linePoint ok.pf (basis_isPrimitive g l) hj]
  exact o.compatible_iff_params_ok.1 (S.cancels_of_le_low ok (eventually_sizeParams_of_large_radius.line_point_le_low l hj))

theorem forms_flat (eventually_sizeParams_of_large_radius : AdmissibleScale g d) : FlatSubcone (S.forms2 γ lam ι g d) := by
  have hShift := (S.tail_props (ι := ι) ok m d).1
  exact (S.tower_cone_flat ok).shift hShift.symm fun x hx =>
    (add_comm _ _).trans (hShift.compatible_iff_params_ok.1 (S.tower_cone_cancels_on_steps ok eventually_sizeParams_of_large_radius hx))

theorem gaussian_of_mem_forms (eventually_sizeParams_of_large_radius : AdmissibleScale g d) {y : W.M.F} (hy : y ∈ S.forms2 γ lam ι g d) : MatchedGenerated y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.finiteBlockFiltration γ ι (low p m d) ∈ S.spanningFamily γ ι g d := eventually_sizeParams_of_large_radius.2 ▸ S.diagonal_mem_tower_cone ok fun _ => le_rfl
  refine matched_of_cancel (S.tail_props ok m d).1 (S.tower_cone_cancels_on_steps ok eventually_sizeParams_of_large_radius hz) (fun a a' => ?_) b
  exact S.gaussian_of_mem_tower_cone ok (Cone.box (Cone.smul a hz) (Cone.smul a' top))

theorem eventually_mem_forms_of_split {N : Condition p m} (h : Split2 g N) :
    ∀ᶠ d in atTop, S.extendedRep γ lam ι N ∈ S.forms2 γ lam ι g d := by
  obtain ⟨d₀, j, hj, h⟩ := h
  have hj' {c d} (hc : c ≤ m + 1) (l : Fin d) :
      (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := by
    split_ifs; exacts [hj _, hc]
  rcases h with rfl | rfl
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [S.extendedRep_of_fg (diagonal_fg g j), diagonal_pad_zero hd]
    exact ⟨_, S.diagonal_mem_tower_cone ok (hj' (Nat.zero_le _)), 0, by simp⟩
  · filter_upwards [eventually_admissible_scale g, eventually_ge_atTop d₀] with d eventually_sizeParams_of_large_radius hd
    rw [diagonal_tail_pad hd, S.extendedRep_eq ok fun l hl => le_sup_right (a := diagonal2 g _) (eventually_sizeParams_of_large_radius.basis_vector_mem_tail hl),
      ← eventually_sizeParams_of_large_radius.2, diagonal_tail_inf (hj' le_rfl)]
    exact ⟨_, S.diagonal_mem_tower_cone ok (hj' le_rfl), 1, by rw [one_smul]⟩

theorem eventually_mem_forms_of_split_cone {y : W.M.F} (h : Cone (S.extendedRep γ lam ι '' {N | Split2 g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.forms2 γ lam ι g d := by
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.eventually_mem_forms_of_split ok hN
  | zero => exact (eventually_admissible_scale g).mono fun d eventually_sizeParams_of_large_radius => (S.forms_flat ok eventually_sizeParams_of_large_radius).zero
  | box _ _ ih ih' =>
    filter_upwards [ih, ih', eventually_admissible_scale g] with d a b eventually_sizeParams_of_large_radius
    exact (S.forms_flat ok eventually_sizeParams_of_large_radius).box _ a _ b
  | smul c _ ih =>
    filter_upwards [ih, eventually_admissible_scale g] with d a eventually_sizeParams_of_large_radius
    exact (S.forms_flat ok eventually_sizeParams_of_large_radius).smul c _ a

end Scheme2
end AuxiliaryTheory.CoordinateModels
