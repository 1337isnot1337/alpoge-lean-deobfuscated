/- Reading edition
Shows that every finitely generated submodule below a low-level bound equals a diagonal
span of transformed basis vectors with bounded levels. Derives a splitting and an
induction principle along covering steps.
-/

module
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndicesPart2
import P.CoordinateModels.C.CoveringStepsInDiagonalLatticesPart2

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open Filter PrimeCoordinates PrimeCoordinates.MixedLift
variable {p m : ℕ}

private theorem update_sub_one_le_bound {d : ℕ} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d) :
    ∀ l, Function.update j l₀ (j l₀ - 1) l ≤ m + 1 := fun l => by
  have := hj l; have := hj l₀; rw [Function.update_apply]; split_ifs <;> omega

private theorem low_eq_diagonal_one (d : ℕ) :
    low p m d = diagonal2 (1 : LinearGroup p m) fun _ : Fin d => m + 1 := by
  simp only [diagonal2, linearCombo, tsub_self, pow_zero, one_smul, ← Submodule.span_iUnion, low,
    Finsupp.supported_eq_span_single]
  congr 1; ext; simp [survives, Fin.exists_iff, eq_comm]

variable [Fact p.Prime] {N N₀ : Condition p m}

private theorem cover_chain_of_le_fg (hN : N.FG) (le : N₀ ≤ N) :
    Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have : Finite N := fg_iff_finite.1 hN
  refine DiagonalCover.reflTransGen_covBy_of_finite_Icc (Set.Finite.of_finite_image (f := fun K : Condition p m =>
    {x : N | (x : LevelVector p m) ∈ K}) (Set.toFinite _) fun K hK K' hK' e => SetLike.ext fun x =>
      ⟨fun hx => (Set.ext_iff.1 e ⟨x, hK.2 hx⟩).1 hx,
        fun hx => (Set.ext_iff.1 e ⟨x, hK'.2 hx⟩).2 hx⟩) le

theorem exists_nat_cutoff_of_le_atTop {d : ℕ} (h : N ≤ low p m d) : ∃ (g : LinearGroup p m) (j : Fin d → ℕ),
    finitaryLinearGroup.Support2 g d ∧ finitaryLinearGroup.Support2 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = diagonal2 g j := by
  refine (cover_chain_of_le_fg (low_fg d) h).head_induction_on ⟨1, fun _ => m + 1, one_supported_in_range d,
    supportedOn_inv (one_supported_in_range d), fun _ => le_rfl, low_eq_diagonal_one d⟩ ?_
  rintro K _ cast_val_of_dvd - ⟨g, j, hg, -, hj, rfl⟩
  obtain ⟨k, l₀, hk, -, -, rfl⟩ := DiagonalCover.covBy_diagonal_change_basis hj cast_val_of_dvd
  exact ⟨g * k, _, supportedOn_mul hg hk, supportedOn_inv (supportedOn_mul hg hk), update_sub_one_le_bound hj l₀, rfl⟩

theorem isTame.exists_splitting_of_ker_le_range (h : isTame N) : ∃ g, Split2 g N := by
  rcases h with fg | cof
  · obtain ⟨d, le⟩ := fg_iff_le_low.1 fg
    obtain ⟨g, j, -, -, hj, rfl⟩ := exists_nat_cutoff_of_le_atTop le
    exact ⟨g, d, j, hj, .inl rfl⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, e⟩ := exists_nat_cutoff_of_le_atTop (inf_le_right : N ⊓ low p m d ≤ _)
    refine ⟨g, d, j, hj, .inr ?_⟩
    rw [← e, show eventually_low_gap_top g d = eventually_low_gap_top 1 d by
      simp only [eventually_low_gap_top]; congr 1; exact Set.image_congr fun l (hl : d ≤ l) => hg.1 l hl]
    exact eq_low_sup_tail hd

theorem fg_diagonal_increment_induction (hN : N.FG) (le : N₀ ≤ N) {P : Condition p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : LinearGroup p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) →
      j l ≤ m → N₀ ≤ diagonal2 g j → P (diagonal2 g j) →
      P (diagonal2 g (Function.update j l (j l + 1)))) : P N := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
  refine ((cover_chain_of_le_fg hN le).rec (motive := fun K _ => K ≤ N → N₀ ≤ K ∧ P K)
    (fun _ => ⟨le_rfl, h₀⟩) (fun _ cast_val_of_dvd ih hK' => ?_) le_rfl).2
  obtain ⟨inductionWitness, hP⟩ := ih (cast_val_of_dvd.le.trans hK')
  obtain ⟨g, j, -, -, hj, rfl⟩ := exists_nat_cutoff_of_le_atTop (hK'.trans hd)
  obtain ⟨k, l₀, -, pos, e, rfl⟩ := DiagonalCover.covBy_diagonal_change_basis hj cast_val_of_dvd
  have := step (g * k) d _ l₀ (update_sub_one_le_bound hj l₀) (by have := hj l₀; simp; omega) inductionWitness hP
  exact ⟨inductionWitness.trans cast_val_of_dvd.le, e ▸ by simpa [Nat.sub_add_cancel pos] using this⟩

end AuxiliaryTheory.CoordinateModels
